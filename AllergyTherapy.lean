/-
  License: Apache 2.0
  Allergy Therapy Verification Module (`BioBitAllergy`)

  Builds directly on the user's Lean 4 core-only suite:
    - `BioBitCore` (AA5, Codon6, codon6ListToBitStream, bitStreamToCodon6List)
    - `BioBitMRNA` (manufactureMRNAVaccine, translateMRNACodons, designGo)

  Models (in-silico / formal state machine only, not medical advice):
    - Bit-encoded immune markers (IgE, MastCell, IgG4, Treg, IL-10, Anaphylaxis risk, Epi ready)
    - Allergen-specific immunotherapy (AIT) / desensitization phase transitions
    - Safety gates: dose cap, anaphylaxis-risk blocking, mast-cell risk clearance
    - Tolerogenic hypoallergenic mRNA construct verification via `BioBitMRNA`

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Place after Layers 1–4 in the same file (or import that module).
-/

namespace BioBitAllergy

open BioBitCore
open BioBitMRNA

/-! ## Immune Marker Bitmasks & Therapy Phases -/

abbrev ImmuneBits8 := BitVec 8

def bitAllergenEpitope : ImmuneBits8 := 0b00000001#8  -- Allergen peptide presentation
def bitIgE             : ImmuneBits8 := 0b00000010#8  -- Allergy-driving IgE
def bitMastCellDegran  : ImmuneBits8 := 0b00000100#8  -- Mast cell degranulation / histamine risk
def bitIgG4            : ImmuneBits8 := 0b00001000#8  -- Blocking IgG4 (protective)
def bitTreg            : ImmuneBits8 := 0b00010000#8  -- Regulatory T cell (tolerance)
def bitIL10            : ImmuneBits8 := 0b00100000#8  -- Anti-inflammatory IL-10 / TGF-β
def bitAnaphylaxisRisk : ImmuneBits8 := 0b01000000#8  -- Severe anaphylaxis risk flag
def bitEpiReady        : ImmuneBits8 := 0b10000000#8  -- Rescue epinephrine readiness

/-- Core protective tolerance signature: IgG4 + Treg + IL-10. -/
def toleranceMask : ImmuneBits8 :=
  bitIgG4 ||| bitTreg ||| bitIL10

/-- Active risk signature: mast-cell degranulation or anaphylaxis flag. -/
def riskMask : ImmuneBits8 :=
  bitMastCellDegran ||| bitAnaphylaxisRisk

abbrev AllergyPhase2 := BitVec 2

def phaseSensitized    : AllergyPhase2 := 0b00#2
def phaseDesensitizing : AllergyPhase2 := 0b01#2
def phaseTolerant      : AllergyPhase2 := 0b10#2

structure AllergyState where
  markers     : ImmuneBits8
  phase       : AllergyPhase2
  doseStep    : Nat
  maxSafeDose : Nat
  deriving Repr, DecidableEq, Inhabited

/-! ## Bit Helpers & Safety Operations -/

def hasAllBits8 (markers mask : ImmuneBits8) : Bool :=
  (markers &&& mask) == mask

def hasAnyRisk (markers : ImmuneBits8) : Bool :=
  (markers &&& riskMask) != 0b00000000#8

def hasAnaphylaxisRisk (markers : ImmuneBits8) : Bool :=
  (markers &&& bitAnaphylaxisRisk) != 0b00000000#8

def hasMastCellRisk (markers : ImmuneBits8) : Bool :=
  (markers &&& bitMastCellDegran) != 0b00000000#8

def clearMastCellRisk (markers : ImmuneBits8) : ImmuneBits8 :=
  markers &&& (~~~bitMastCellDegran)

def clearAnaphylaxisRisk (markers : ImmuneBits8) : ImmuneBits8 :=
  markers &&& (~~~bitAnaphylaxisRisk)

def clearAllRisks (markers : ImmuneBits8) : ImmuneBits8 :=
  markers &&& (~~~riskMask)

def suppressIgE (markers : ImmuneBits8) : ImmuneBits8 :=
  markers &&& (~~~bitIgE)

/-- Induce regulatory/blocking tolerance markers while suppressing mast-cell degranulation. -/
def induceTregAndIgG4 (markers : ImmuneBits8) : ImmuneBits8 :=
  clearMastCellRisk (markers ||| toleranceMask)

/-- Safe graded dose escalation:
    advances only when below `maxSafeDose`, no anaphylaxis risk bit is active,
    and rescue epinephrine readiness (`bitEpiReady`) is confirmed. -/
def administerToleranceDose (st : AllergyState) : AllergyState :=
  if st.doseStep < st.maxSafeDose &&
     !hasAnaphylaxisRisk st.markers &&
     hasAllBits8 st.markers bitEpiReady then
    { st with
      markers  := st.markers ||| bitAllergenEpitope
      doseStep := st.doseStep + 1 }
  else
    st

/-- Enter desensitization phase when sensitized, epitope is presented, and no anaphylaxis risk. -/
def stepToDesensitizing (st : AllergyState) : AllergyState :=
  if st.phase == phaseSensitized &&
     hasAllBits8 st.markers bitAllergenEpitope &&
     !hasAnaphylaxisRisk st.markers then
    { st with
      markers := induceTregAndIgG4 st.markers
      phase   := phaseDesensitizing }
  else
    st

/-- Transition to immune tolerance when desensitizing, full `toleranceMask` is active,
    no active risk bits remain, and IgE is suppressed. -/
def stepToTolerant (st : AllergyState) : AllergyState :=
  if st.phase == phaseDesensitizing &&
     hasAllBits8 st.markers toleranceMask &&
     !hasAnyRisk st.markers &&
     (st.markers &&& bitIgE) == 0b00000000#8 then
    { st with phase := phaseTolerant }
  else
    st

/-- Combined immunotherapy cycle:
    deliver dose → desensitize → suppress IgE & clear residual risks → attempt tolerance. -/
def runImmunotherapyCycle (st : AllergyState) : AllergyState :=
  let s1 := administerToleranceDose st
  let s2 := stepToDesensitizing s1
  let s3 := { s2 with markers := suppressIgE (clearAllRisks s2.markers) }
  stepToTolerant s3

/-! ## Tolerogenic Hypoallergenic mRNA Construct -/

structure AllergyMRNAPlan where
  epitopeAA   : List AA5
  construct   : VaccineConstruct
  deriving Repr, DecidableEq

/-- Build a verified GC-biased mRNA construct encoding a hypoallergenic epitope sequence. -/
def buildAllergyMRNAPlan (epitope : List AA5) : Option AllergyMRNAPlan :=
  match manufactureMRNAVaccine epitope with
  | none => none
  | some vc => some { epitopeAA := epitope, construct := vc }

/-! ## Core Safety & Correctness Theorems (Zero `sorry`) -/

theorem clearAnaphylaxisRisk_removes_risk (m : ImmuneBits8) :
    hasAnaphylaxisRisk (clearAnaphylaxisRisk m) = false := by
  unfold hasAnaphylaxisRisk clearAnaphylaxisRisk
  bv_decide

theorem clearAllRisks_removes_any_risk (m : ImmuneBits8) :
    hasAnyRisk (clearAllRisks m) = false := by
  unfold hasAnyRisk clearAllRisks
  bv_decide

theorem clearMastCellRisk_preserves_tolerance_markers (m : ImmuneBits8) :
    hasAllBits8 (clearMastCellRisk m) toleranceMask = hasAllBits8 m toleranceMask := by
  unfold hasAllBits8 clearMastCellRisk toleranceMask
    bitIgG4 bitTreg bitIL10 bitMastCellDegran
  bv_decide

theorem clearAllRisks_preserves_tolerance_markers (m : ImmuneBits8) :
    hasAllBits8 (clearAllRisks m) toleranceMask = hasAllBits8 m toleranceMask := by
  unfold hasAllBits8 clearAllRisks riskMask toleranceMask
    bitIgG4 bitTreg bitIL10 bitMastCellDegran bitAnaphylaxisRisk
  bv_decide

theorem suppressIgE_preserves_tolerance_markers (m : ImmuneBits8) :
    hasAllBits8 (suppressIgE m) toleranceMask = hasAllBits8 m toleranceMask := by
  unfold hasAllBits8 suppressIgE toleranceMask
    bitIgG4 bitTreg bitIL10 bitIgE
  bv_decide

theorem induceTregAndIgG4_clears_mast_risk (m : ImmuneBits8) :
    hasMastCellRisk (induceTregAndIgG4 m) = false := by
  unfold hasMastCellRisk induceTregAndIgG4 clearMastCellRisk toleranceMask
    bitIgG4 bitTreg bitIL10 bitMastCellDegran
  bv_decide

theorem induceTregAndIgG4_sets_tolerance_mask (m : ImmuneBits8) :
    hasAllBits8 (induceTregAndIgG4 m) toleranceMask = true := by
  unfold hasAllBits8 induceTregAndIgG4 clearMastCellRisk toleranceMask
    bitIgG4 bitTreg bitIL10 bitMastCellDegran
  bv_decide

/-- Dose escalation never exceeds `maxSafeDose` (assuming it started within bound). -/
theorem administerToleranceDose_respects_maxSafeDose (st : AllergyState)
    (hbound : st.doseStep ≤ st.maxSafeDose) :
    (administerToleranceDose st).doseStep ≤ (administerToleranceDose st).maxSafeDose := by
  unfold administerToleranceDose
  by_cases h : (st.doseStep < st.maxSafeDose &&
                !hasAnaphylaxisRisk st.markers &&
                hasAllBits8 st.markers bitEpiReady) = true
  · simp only [h, ↓reduceIte]
    have hlt : st.doseStep < st.maxSafeDose := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1
    omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact hbound

/-- Active anaphylaxis risk strictly blocks dose escalation. -/
theorem administerToleranceDose_blocked_on_risk (st : AllergyState)
    (hrisk : hasAnaphylaxisRisk st.markers = true) :
    administerToleranceDose st = st := by
  unfold administerToleranceDose
  simp [hrisk]

/-- Transition to `phaseTolerant` guarantees the full tolerance mask is present. -/
theorem tolerant_transition_requires_tolerance_mask (st : AllergyState)
    (hphase : st.phase = phaseDesensitizing)
    (htol : (stepToTolerant st).phase = phaseTolerant) :
    hasAllBits8 st.markers toleranceMask = true := by
  unfold stepToTolerant at htol
  by_cases h : (st.phase == phaseDesensitizing &&
                hasAllBits8 st.markers toleranceMask &&
                !hasAnyRisk st.markers &&
                (st.markers &&& bitIgE) == 0b00000000#8) = true
  · simp only [Bool.and_eq_true] at h
    exact h.1.1.2
  · simp only [h, ↓reduceIte, hphase] at htol
    exact absurd htol (by decide)

/-- The manufactured mRNA bit stream in `AllergyMRNAPlan` round-trips exactly to its codons. -/
theorem allergy_construct_bitstream_roundtrip (epitope : List AA5) (plan : AllergyMRNAPlan)
    (h : buildAllergyMRNAPlan epitope = some plan) :
    bitStreamToCodon6List plan.construct.mrnaBits = some plan.construct.codonSeq := by
  unfold buildAllergyMRNAPlan manufactureMRNAVaccine at h
  cases hd : designMRNACodons epitope with
  | none => simp [hd] at h
  | some cs =>
      simp only [hd, Option.some.injEq] at h
      subst h
      exact codon6List_bitStream_roundtrip cs

/-- Translating the designed mRNA codons recovers the exact target epitope and terminates. -/
theorem allergy_construct_translation_exact (epitope : List AA5) (plan : AllergyMRNAPlan)
    (h : buildAllergyMRNAPlan epitope = some plan) :
    translateMRNACodons plan.construct.codonSeq = (epitope, true) := by
  unfold buildAllergyMRNAPlan manufactureMRNAVaccine designMRNACodons at h
  cases hd : designGo epitope with
  | none => simp [hd] at h
  | some cs =>
      simp only [hd, Option.some.injEq] at h
      subst h
      exact translateMRNACodons_designGo epitope cs hd

/-! ## Concrete Verified Examples -/

/-- Sample sensitized patient with rescue epinephrine ready and no anaphylaxis flag. -/
def sampleSensitized : AllergyState :=
  { markers     := bitIgE ||| bitMastCellDegran ||| bitEpiReady
    phase       := phaseSensitized
    doseStep    := 0
    maxSafeDose := 5 }

/-- Sample patient with active anaphylaxis risk flag. -/
def sampleHighRisk : AllergyState :=
  { markers     := bitIgE ||| bitMastCellDegran ||| bitAnaphylaxisRisk ||| bitEpiReady
    phase       := phaseSensitized
    doseStep    := 0
    maxSafeDose := 5 }

/-- Hypoallergenic 5-residue peptide example (Met-Gly-Ala-Ser-Lys). -/
def sampleEpitope : List AA5 :=
  [aaMet, aaGly, aaAla, aaSer, aaLys]

theorem sample_desensitization_reaches_tolerant :
    (runImmunotherapyCycle sampleSensitized).phase = phaseTolerant := by
  decide

theorem sample_anaphylaxis_risk_blocks_escalation :
    (administerToleranceDose sampleHighRisk).doseStep = 0 := by
  decide

theorem sample_epitope_builds_construct :
    (buildAllergyMRNAPlan sampleEpitope).isSome = true := by
  decide

end BioBitAllergy
