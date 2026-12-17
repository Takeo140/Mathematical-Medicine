　/-
  License: Apache 2.0 / CC BY 4.0
  Author: Takeo Yamamoto

  Complete Unified 9-Layer Bit-Encoded Gene-to-Therapy & Polygenic Specification Suite:
    1. BioBitCore            : 2-bit Base / 6-bit Codon / 5-bit AA Synthesis & BitStream
    2. BioBitExpression      : Expression Gating (Chromatin/Promoter/Tissue/Splice) & Protein Function Bits
    3. BioBitMRNA            : GC-Biased Reverse Translation & mRNA Construct Verification
    4. BioBitDupRepair       : Antiparallel Replication & Bitwise Mismatch Repair / Parity
    5. BioBitPolygenic       : 16-Locus Polygenic Bits, Score, Risk Tier Stratification & Protocol Coupling
    6. BioBitIPS             : Factor Bitmasks, Multi-Stage Reprogramming & Risk Bit Control
    7. BioBitWholeHuman      : 16-bit Subsystems, Physiological Flags, Stress & Recovery
    8. BioBitDeliveryOutcome : Delivery Flags, Decay/Clearance & Post-Therapy Outcome Evaluation
    9. BioBitTherapyDesign   : Staged Protocol Transitions, Immune/Off-Target Guards & Outcome Loop

  Note: Formal specification and invariant verification model for protocol and state logic;
  not a clinical treatment or medical instruction.

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
-/

/-! ============================================================
  ## Layer 1: 2-bit Base / 6-bit Codon / 5-bit AminoAcid Core
  ============================================================ -/
namespace BioBitCore

abbrev Nuc2 := BitVec 2

def bA : Nuc2 := 0b00#2
def bT : Nuc2 := 0b01#2
def bU : Nuc2 := 0b01#2
def bG : Nuc2 := 0b10#2
def bC : Nuc2 := 0b11#2

abbrev Codon6 := BitVec 6

def packCodon6 (b1 b2 b3 : Nuc2) : Codon6 :=
  (b1.zeroExtend 6 <<< 4) ||| (b2.zeroExtend 6 <<< 2) ||| b3.zeroExtend 6

def unpackCodon6 (c : Codon6) : Nuc2 × Nuc2 × Nuc2 :=
  ((c >>> 4).truncate 2, (c >>> 2).truncate 2, c.truncate 2)

abbrev AA5 := BitVec 5

def aaPhe : AA5 := 0b00001#5
def aaLeu : AA5 := 0b00010#5
def aaSer : AA5 := 0b00011#5
def aaTyr : AA5 := 0b00100#5
def aaCys : AA5 := 0b00101#5
def aaTrp : AA5 := 0b00110#5
def aaPro : AA5 := 0b00111#5
def aaHis : AA5 := 0b01000#5
def aaGln : AA5 := 0b01001#5
def aaArg : AA5 := 0b01010#5
def aaIle : AA5 := 0b01011#5
def aaMet : AA5 := 0b01100#5
def aaThr : AA5 := 0b01101#5
def aaAsn : AA5 := 0b01110#5
def aaLys : AA5 := 0b01111#5
def aaVal : AA5 := 0b10000#5
def aaAla : AA5 := 0b10001#5
def aaAsp : AA5 := 0b10010#5
def aaGlu : AA5 := 0b10011#5
def aaGly : AA5 := 0b10100#5

def stopUAA6 : Codon6 := 0b010000#6
def stopUAG6 : Codon6 := 0b010010#6
def stopUGA6 : Codon6 := 0b011000#6

def isStopCodon6 (c : Codon6) : Bool :=
  c == stopUAA6 || c == stopUAG6 || c == stopUGA6

def transcribeCodon6 (dna : Codon6) : Codon6 :=
  dna &&& 0b111111#6

def codon6ToAA5 (c : Codon6) : Option AA5 :=
  match c.toNat with
  | 0b010101 | 0b010111 => some aaPhe
  | 0b010100 | 0b010110 => some aaLeu
  | 0b011101 | 0b011111 | 0b011100 | 0b011110 => some aaSer
  | 0b010001 | 0b010011 => some aaTyr
  | 0b010000 | 0b010010 => none
  | 0b011001 | 0b011011 => some aaCys
  | 0b011000 => none
  | 0b011010 => some aaTrp
  | 0b110101 | 0b110111 | 0b110100 | 0b110110 => some aaLeu
  | 0b111101 | 0b111111 | 0b111100 | 0b111110 => some aaPro
  | 0b110001 | 0b110011 => some aaHis
  | 0b110000 | 0b110010 => some aaGln
  | 0b111001 | 0b111011 | 0b111000 | 0b111010 => some aaArg
  | 0b000101 | 0b000111 | 0b000100 => some aaIle
  | 0b000110 => some aaMet
  | 0b001101 | 0b001111 | 0b001100 | 0b001110 => some aaThr
  | 0b000001 | 0b000011 => some aaAsn
  | 0b000000 | 0b000010 => some aaLys
  | 0b001001 | 0b001011 => some aaSer
  | 0b001000 | 0b001010 => some aaArg
  | 0b100101 | 0b100111 | 0b100100 | 0b100110 => some aaVal
  | 0b101101 | 0b101111 | 0b101100 | 0b101110 => some aaAla
  | 0b100001 | 0b100011 => some aaAsp
  | 0b100000 | 0b100010 => some aaGlu
  | 0b101001 | 0b101011 | 0b101000 | 0b101010 => some aaGly
  | _ => none

structure SynthesisResult5 where
  chain      : List AA5
  terminated : Bool
  deriving Repr, DecidableEq, Inhabited

def synthesizeAA5FromDNA : List Codon6 → SynthesisResult5
  | [] => { chain := [], terminated := false }
  | dnaC :: rest =>
      match codon6ToAA5 (transcribeCodon6 dnaC) with
      | none => { chain := [], terminated := true }
      | some aa =>
          let next := synthesizeAA5FromDNA rest
          { chain := aa :: next.chain, terminated := next.terminated }

def codon6ToBitStream (c : Codon6) : List Bool :=
  let bitAt (k : Nat) : Bool := ((c >>> k).truncate 1) == 0b1#1
  [bitAt 5, bitAt 4, bitAt 3, bitAt 2, bitAt 1, bitAt 0]

def codon6ListToBitStream : List Codon6 → List Bool
  | [] => []
  | c :: rest => codon6ToBitStream c ++ codon6ListToBitStream rest

def bitStreamToCodon6List : List Bool → Option (List Codon6)
  | [] => some []
  | b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
      let f (b : Bool) : BitVec 6 := if b then 0b000001#6 else 0b000000#6
      let c : Codon6 :=
        (f b5 <<< 5) ||| (f b4 <<< 4) ||| (f b3 <<< 3) |||
        (f b2 <<< 2) ||| (f b1 <<< 1) ||| f b0
      match bitStreamToCodon6List rest with
      | some cs => some (c :: cs)
      | none    => none
  | _ => none

theorem pack_unpack_codon6 (b1 b2 b3 : Nuc2) :
    unpackCodon6 (packCodon6 b1 b2 b3) = (b1, b2, b3) := by
  bv_decide

theorem synthesis_terminated_iff_exists_stop (cs : List Codon6) :
    (synthesizeAA5FromDNA cs).terminated = true ↔
      ∃ c ∈ cs, codon6ToAA5 (transcribeCodon6 c) = none := by
  induction cs with
  | nil => simp [synthesizeAA5FromDNA]
  | cons c rest ih =>
      simp only [synthesizeAA5FromDNA, List.mem_cons]
      cases h : codon6ToAA5 (transcribeCodon6 c) with
      | none => simp
      | some _ => simp [ih]

theorem bitStreamToCodon6List_append_exact (bits1 bits2 : List Bool) (cs1 cs2 : List Codon6)
    (h1 : bitStreamToCodon6List bits1 = some cs1)
    (h2 : bitStreamToCodon6List bits2 = some cs2) :
    bitStreamToCodon6List (bits1 ++ bits2) = some (cs1 ++ cs2) := by
  induction bits1 generalizing cs1 with
  | nil =>
      simp [bitStreamToCodon6List] at h1
      subst h1
      simpa [bitStreamToCodon6List] using h2
  | cons b0 rest0 ih =>
      cases rest0 with
      | nil => simp [bitStreamToCodon6List] at h1
      | cons b1 rest1 =>
          cases rest1 with
          | nil => simp [bitStreamToCodon6List] at h1
          | cons b2 rest2 =>
              cases rest2 with
              | nil => simp [bitStreamToCodon6List] at h1
              | cons b3 rest3 =>
                  cases rest3 with
                  | nil => simp [bitStreamToCodon6List] at h1
                  | cons b4 rest4 =>
                      cases rest4 with
                      | nil => simp [bitStreamToCodon6List] at h1
                      | cons b5 tailBits =>
                          unfold bitStreamToCodon6List at h1 ⊢
                          cases hrec : bitStreamToCodon6List tailBits with
                          | none => simp [hrec] at h1
                          | some subCs =>
                              simp only [hrec, Option.some.injEq] at h1
                              subst h1
                              have ihApplied := ih subCs hrec
                              simp [ihApplied]

theorem codon6_bitStream_roundtrip (c : Codon6) :
    bitStreamToCodon6List (codon6ToBitStream c) = some [c] := by
  revert c
  decide

theorem codon6List_bitStream_roundtrip (cs : List Codon6) :
    bitStreamToCodon6List (codon6ListToBitStream cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      unfold codon6ListToBitStream
      exact bitStreamToCodon6List_append_exact
        (codon6ToBitStream c) (codon6ListToBitStream rest) [c] rest
        (codon6_bitStream_roundtrip c) ih

end BioBitCore

/-! ============================================================
  ## Layer 2: Expression Gating & Post-Translation Function Bits
  ============================================================ -/
namespace BioBitExpression

open BioBitCore

abbrev RegBits8 := BitVec 8

def regChromatinOpen : RegBits8 := 0b00000001#8
def regPromoterOn    : RegBits8 := 0b00000010#8
def regTissueMatch   : RegBits8 := 0b00000100#8
def regSpliceReady   : RegBits8 := 0b00001000#8

def expressionPermitMask8 : RegBits8 :=
  regChromatinOpen ||| regPromoterOn ||| regTissueMatch ||| regSpliceReady

def canExpress8 (reg : RegBits8) : Bool :=
  (reg &&& expressionPermitMask8) == expressionPermitMask8

def gatedSynthesizeAA5 (reg : RegBits8) (cs : List Codon6) : SynthesisResult5 :=
  if canExpress8 reg then
    synthesizeAA5FromDNA cs
  else
    { chain := [], terminated := false }

abbrev FuncBits8 := BitVec 8

def funcFolded    : FuncBits8 := 0b00000001#8
def funcModified  : FuncBits8 := 0b00000010#8
def funcLocalized : FuncBits8 := 0b00000100#8
def funcActive    : FuncBits8 := 0b00001000#8

def fullFunctionMask8 : FuncBits8 :=
  funcFolded ||| funcModified ||| funcLocalized ||| funcActive

structure ProteinEvidence where
  folded    : Bool
  modified  : Bool
  localized : Bool
  active    : Bool
  deriving Repr, DecidableEq

def matureProteinFunction (res : SynthesisResult5)
    (baseFunc : FuncBits8) (evidence : ProteinEvidence) : FuncBits8 :=
  let withFold := if res.chain.isEmpty then
      baseFunc &&& (~~~fullFunctionMask8)
    else
      baseFunc
  let withFold := if evidence.folded then withFold ||| funcFolded
                  else withFold &&& (~~~funcFolded)
  let withMod := if evidence.modified then withFold ||| funcModified
                 else withFold &&& (~~~funcModified)
  let withLoc := if evidence.localized then withMod ||| funcLocalized
                 else withMod &&& (~~~funcLocalized)
  if evidence.active && evidence.folded && evidence.localized &&
      !res.chain.isEmpty then
    withLoc ||| funcActive
  else
    withLoc &&& (~~~funcActive)

theorem matureProtein_active_requires_evidence
    (res : SynthesisResult5) (baseFunc : FuncBits8)
    (evidence : ProteinEvidence)
    (hactive : evidence.active = false) :
    (matureProteinFunction res baseFunc evidence &&& funcActive) = 0#8 := by
  simp [matureProteinFunction, hactive, funcActive]
  bv_decide

theorem gatedTranscription_blocks_when_closed (reg : RegBits8) (cs : List Codon6)
    (hclosed : canExpress8 reg = false) :
    gatedSynthesizeAA5 reg cs = { chain := [], terminated := false } := by
  simp [gatedSynthesizeAA5, hclosed]

end BioBitExpression

/-! ============================================================
  ## Layer 3: mRNA Vaccine Sequence Design & Verification
  ============================================================ -/
namespace BioBitMRNA

open BioBitCore

def nucIsGC (n : Nuc2) : Bool :=
  (n &&& 0b10#2) == 0b10#2

def gcCountCodon6 (c : Codon6) : Nat :=
  let (b1, b2, b3) := unpackCodon6 c
  (if nucIsGC b1 then 1 else 0) +
  (if nucIsGC b2 then 1 else 0) +
  (if nucIsGC b3 then 1 else 0)

def countGC6List : List Codon6 → Nat
  | [] => 0
  | c :: rest => gcCountCodon6 c + countGC6List rest

def gcPerMille6 (cs : List Codon6) : Nat :=
  if cs.length = 0 then 0 else countGC6List cs * 1000 / (cs.length * 3)

def selectHighGCCodonForAA5 (aa : AA5) : Option Codon6 :=
  if aa == aaPhe then some (0b010111#6)
  else if aa == aaLeu then some (0b110111#6)
  else if aa == aaSer then some (0b011111#6)
  else if aa == aaTyr then some (0b010011#6)
  else if aa == aaCys then some (0b011011#6)
  else if aa == aaTrp then some (0b011010#6)
  else if aa == aaPro then some (0b111111#6)
  else if aa == aaHis then some (0b110011#6)
  else if aa == aaGln then some (0b110010#6)
  else if aa == aaArg then some (0b111011#6)
  else if aa == aaIle then some (0b000111#6)
  else if aa == aaMet then some (0b000110#6)
  else if aa == aaThr then some (0b001111#6)
  else if aa == aaAsn then some (0b000011#6)
  else if aa == aaLys then some (0b000010#6)
  else if aa == aaVal then some (0b100111#6)
  else if aa == aaAla then some (0b101111#6)
  else if aa == aaAsp then some (0b100011#6)
  else if aa == aaGlu then some (0b100010#6)
  else if aa == aaGly then some (0b101011#6)
  else none

def designGo : List AA5 → Option (List Codon6)
  | [] => some []
  | aa :: rest =>
      match selectHighGCCodonForAA5 aa, designGo rest with
      | some c, some cs => some (c :: cs)
      | _, _ => none

def designMRNACodons (antigen : List AA5) : Option (List Codon6) :=
  designGo antigen

structure VaccineConstruct where
  antigenSeq : List AA5
  codonSeq   : List Codon6
  mrnaBits   : List Bool
  gcPromille : Nat
  deriving Repr, DecidableEq, Inhabited

def manufactureMRNAVaccine (antigen : List AA5) : Option VaccineConstruct :=
  match designMRNACodons antigen with
  | none => none
  | some cs =>
      some {
        antigenSeq := antigen
        codonSeq   := cs
        mrnaBits   := codon6ListToBitStream cs
        gcPromille := gcPerMille6 cs
      }

def translateMRNACodons : List Codon6 → List AA5 × Bool
  | [] => ([], false)
  | c :: rest =>
      match codon6ToAA5 c with
      | none => ([], true)
      | some aa =>
          let (tailAA, stopped) := translateMRNACodons rest
          (aa :: tailAA, stopped)

theorem selectHighGCCodonForAA5_sound (aa : AA5) (c : Codon6)
    (h : selectHighGCCodonForAA5 aa = some c) :
    codon6ToAA5 c = some aa := by
  revert aa c
  decide

theorem designGo_length (antigen : List AA5) (cs : List Codon6)
    (h : designGo antigen = some cs) :
    cs.length = antigen.length := by
  induction antigen generalizing cs with
  | nil =>
      simp [designGo] at h
      subst cs
      rfl
  | cons aa rest ih =>
      simp only [designGo] at h
      cases hsel : selectHighGCCodonForAA5 aa with
      | none =>
          simp [hsel] at h
      | some c =>
          cases hrest : designGo rest with
          | none =>
              simp [hsel, hrest] at h
          | some tail =>
              simp only [hsel, hrest, Option.some.injEq] at h
              subst cs
              simp only [List.length_cons]
              exact congrArg Nat.succ (ih tail hrest)

theorem translateMRNACodons_designGo (antigen : List AA5) (cs : List Codon6)
    (h : designGo antigen = some cs) :
    translateMRNACodons cs = (antigen, false) := by
  induction antigen generalizing cs with
  | nil =>
      simp [designGo] at h
      subst cs
      rfl
  | cons aa rest ih =>
      simp only [designGo] at h
      cases hsel : selectHighGCCodonForAA5 aa with
      | none =>
          simp [hsel] at h
      | some c =>
          cases hrest : designGo rest with
          | none =>
              simp [hsel, hrest] at h
          | some tail =>
              simp only [hsel, hrest, Option.some.injEq] at h
              subst cs
              have hcodon : codon6ToAA5 c = some aa :=
                selectHighGCCodonForAA5_sound aa c hsel
              rw [translateMRNACodons, hcodon]
              rw [ih tail hrest]
              rfl

theorem gcPerMille6_le_1000 (cs : List Codon6) :
    gcPerMille6 cs ≤ 1000 := by
  cases cs with
  | nil => simp [gcPerMille6]
  | cons c rest =>
      simp only [gcPerMille6, List.length_cons]
      have hgc : countGC6List (c :: rest) ≤ (c :: rest).length * 3 := by
        induction (c :: rest) with
        | nil => simp [countGC6List]
        | cons x xs ih =>
            simp only [countGC6List, List.length_cons]
            have hcount : gcCountCodon6 x ≤ 3 := by
              simp [gcCountCodon6]
              split <;> split <;> split <;> omega
            omega
      exact Nat.div_le_of_le_mul (by omega)

end BioBitMRNA

/-! ============================================================
  ## Layer 4: DNA Replication & Bitwise Repair / Parity
  ============================================================ -/
namespace BioBitDupRepair

open BioBitCore

def complementNuc2 (b : Nuc2) : Nuc2 :=
  b ^^^ 0b01#2

def complementStrand2 (s : List Nuc2) : List Nuc2 :=
  s.map complementNuc2

def replicateStrand2 (template : List Nuc2) : List Nuc2 :=
  (complementStrand2 template).reverse

def replicateCodon6 (c : Codon6) : Codon6 :=
  let (b1, b2, b3) := unpackCodon6 c
  packCodon6 (complementNuc2 b3) (complementNuc2 b2) (complementNuc2 b1)

def replicateCodonStream6 (cs : List Codon6) : List Codon6 :=
  (cs.map replicateCodon6).reverse

structure Duplex2 where
  template : List Nuc2
  nascent  : List Nuc2
  deriving Repr, DecidableEq, Inhabited

def synthesizeDuplex2 (template : List Nuc2) : Duplex2 :=
  { template := template, nascent := complementStrand2 template }

def isBasePairMatch2 (b1 b2 : Nuc2) : Bool :=
  (b1 ^^^ b2) == 0b01#2

def isDuplexIntact2 : List Nuc2 → List Nuc2 → Bool
  | [], [] => true
  | t :: ts, n :: ns => isBasePairMatch2 t n && isDuplexIntact2 ts ns
  | _, _ => false

def countMismatches2 : List Nuc2 → List Nuc2 → Nat
  | [], [] => 0
  | t :: ts, n :: ns =>
      (if isBasePairMatch2 t n then 0 else 1) + countMismatches2 ts ns
  | ts, ns => ts.length + ns.length

def repairStrand2 : List Nuc2 → List Nuc2 → List Nuc2
  | [], _ => []
  | _ :: _, [] => []
  | t :: ts, n :: ns =>
      let fixed := if isBasePairMatch2 t n then n else complementNuc2 t
      fixed :: repairStrand2 ts ns

def repairDuplex2 (d : Duplex2) : Duplex2 :=
  { template := d.template, nascent := repairStrand2 d.template d.nascent }

def codonParity2 (c : Codon6) : Nuc2 :=
  let (b1, b2, b3) := unpackCodon6 c
  b1 ^^^ b2 ^^^ b3

def verifyCodonParity (c : Codon6) (expectedParity : Nuc2) : Bool :=
  codonParity2 c == expectedParity

theorem complementNuc2_involutive (b : Nuc2) :
    complementNuc2 (complementNuc2 b) = b := by
  bv_decide

theorem replicateStrand2_involutive (s : List Nuc2) :
    replicateStrand2 (replicateStrand2 s) = s := by
  unfold replicateStrand2 complementStrand2
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    complementNuc2_involutive]

theorem replicateCodonStream6_involutive (cs : List Codon6) :
    replicateCodonStream6 (replicateCodonStream6 cs) = cs := by
  unfold replicateCodonStream6
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]
  revert cs
  decide

theorem isBasePairMatch2_complement (b : Nuc2) :
    isBasePairMatch2 b (complementNuc2 b) = true := by
  bv_decide

theorem isBasePairMatch2_eq_iff (b1 b2 : Nuc2) :
    isBasePairMatch2 b1 b2 = true ↔ b2 = complementNuc2 b1 := by
  revert b1 b2
  decide

theorem synthesizeDuplex2_intact (template : List Nuc2) :
    isDuplexIntact2 (synthesizeDuplex2 template).template (synthesizeDuplex2 template).nascent = true := by
  induction template with
  | nil => rfl
  | cons b rest ih =>
      simp [synthesizeDuplex2, complementStrand2, isDuplexIntact2,
        isBasePairMatch2_complement, ih]

theorem repairStrand2_restores_complement (template nascent : List Nuc2)
    (hlen : template.length = nascent.length) :
    repairStrand2 template nascent = complementStrand2 template := by
  induction template generalizing nascent with
  | nil => cases nascent <;> simp at hlen ⊢
  | cons t ts ih =>
      cases nascent with
      | nil => simp at hlen
      | cons n ns =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [repairStrand2, complementStrand2, List.map_cons, List.cons.injEq]
          refine ⟨?_, ih ns hlen⟩
          cases hmatch : isBasePairMatch2 t n with
          | true => exact (isBasePairMatch2_eq_iff t n).mp hmatch
          | false => rfl

theorem repairDuplex2_zero_mismatches (d : Duplex2) (hlen : d.template.length = d.nascent.length) :
    countMismatches2 (repairDuplex2 d).template (repairDuplex2 d).nascent = 0 := by
  have hrep : repairStrand2 d.template d.nascent = complementStrand2 d.template :=
    repairStrand2_restores_complement d.template d.nascent hlen
  simp only [repairDuplex2, hrep]
  induction d.template with
  | nil => rfl
  | cons t ts ih =>
      simp [complementStrand2, countMismatches2, isBasePairMatch2_complement, ih]

theorem single_base_mutation_detected_by_parity
    (b1 b2 b3 b1' : Nuc2) (hmut : b1' ≠ b1) :
    verifyCodonParity (packCodon6 b1' b2 b3) (codonParity2 (packCodon6 b1 b2 b3)) = false := by
  revert b1 b2 b3 b1' hmut
  decide

end BioBitDupRepair

/-! ============================================================
  ## Layer 5: 16-Locus Polygenic Diagnosis & Stratification
  ============================================================ -/
namespace BioBitPolygenic

abbrev PolyBits16 := BitVec 16

abbrev RiskTier2 := BitVec 2

def tierLow       : RiskTier2 := 0b00#2
def tierModerate  : RiskTier2 := 0b01#2
def tierHigh      : RiskTier2 := 0b10#2
def tierEscalated : RiskTier2 := 0b11#2

def bitAt16 (x : PolyBits16) (i : Nat) : Bool :=
  ((x >>> i).truncate 1) == 0b1#1

def countBitsUpTo (x : PolyBits16) : Nat → Nat
  | 0 => 0
  | k + 1 => countBitsUpTo x k + (if bitAt16 x k then 1 else 0)

def polygenicScore16 (x : PolyBits16) : Nat :=
  countBitsUpTo x 16

def weightedPolygenicScore (x : PolyBits16) (weights : List Nat) : Nat :=
  let rec go (idx : Nat) : List Nat → Nat
    | [] => 0
    | w :: rest => (if bitAt16 x idx then w else 0) + go (idx + 1) rest
  go 0 weights

def moderateThreshold : Nat := 4
def highThreshold     : Nat := 8

def diagnosePolygenicTier (genotype : PolyBits16) (highEffectMask : PolyBits16) : RiskTier2 :=
  let score := polygenicScore16 genotype
  let hasHighEffect := (genotype &&& highEffectMask) != 0b0000000000000000#16
  if score ≥ highThreshold && hasHighEffect then
    tierEscalated
  else if score ≥ highThreshold then
    tierHigh
  else if score ≥ moderateThreshold then
    tierModerate
  else
    tierLow

theorem zero_genotype_score_zero :
    polygenicScore16 0b0000000000000000#16 = 0 := by
  decide

theorem countBitsUpTo_le (x : PolyBits16) (n : Nat) :
    countBitsUpTo x n ≤ n := by
  induction n with
  | zero => simp [countBitsUpTo]
  | succ k ih =>
      simp only [countBitsUpTo]
      cases bitAt16 x k <;> simp <;> omega

theorem polygenicScore16_le_16 (x : PolyBits16) :
    polygenicScore16 x ≤ 16 := by
  exact countBitsUpTo_le x 16

end BioBitPolygenic

/-! ============================================================
  ## Layer 6: iPS Cell Reprogramming Bit Transitions
  ============================================================ -/
namespace BioBitIPS

abbrev FactorBits8 := BitVec 8

def bitOct4          : FactorBits8 := 0b00000001#8
def bitSox2          : FactorBits8 := 0b00000010#8
def bitKlf4          : FactorBits8 := 0b00000100#8
def bitMyc           : FactorBits8 := 0b00001000#8
def bitPluripotent   : FactorBits8 := 0b00010000#8
def bitSomaticUnlock : FactorBits8 := 0b00100000#8

def coreOSKMask : FactorBits8 := bitOct4 ||| bitSox2 ||| bitKlf4
def oskmMask    : FactorBits8 := coreOSKMask ||| bitMyc

abbrev CellPhase2 := BitVec 2

def phaseSomatic       : CellPhase2 := 0b00#2
def phaseReprogramming : CellPhase2 := 0b01#2
def phaseIPS           : CellPhase2 := 0b10#2

structure BitCell where
  factors : FactorBits8
  phase   : CellPhase2
  deriving Repr, DecidableEq, Inhabited

def hasAllBits8 (factors mask : FactorBits8) : Bool :=
  (factors &&& mask) == mask

def deliverFactors8 (cell : BitCell) (deliveryMask : FactorBits8) : BitCell :=
  { cell with factors := cell.factors ||| deliveryMask }

def stepToReprogramming (cell : BitCell) : BitCell :=
  let unlocked := cell.factors ||| bitSomaticUnlock
  if cell.phase == phaseSomatic && hasAllBits8 unlocked coreOSKMask then
    { factors := unlocked, phase := phaseReprogramming }
  else
    cell

def stepToIPS (cell : BitCell) : BitCell :=
  if cell.phase == phaseReprogramming && hasAllBits8 cell.factors coreOSKMask then
    { factors := cell.factors ||| bitPluripotent, phase := phaseIPS }
  else
    cell

def induceIPSFromSomatic (cell : BitCell) (deliveryMask : FactorBits8) : BitCell :=
  stepToIPS (stepToReprogramming (deliverFactors8 cell deliveryMask))

def hasMycRiskBit (factors : FactorBits8) : Bool :=
  (factors &&& bitMyc) != 0b00000000#8

def clearMycBit (factors : FactorBits8) : FactorBits8 :=
  factors &&& (~~~bitMyc)

theorem deliverFactors8_monotone_bits (cell : BitCell) (m : FactorBits8) :
    (cell.factors &&& (deliverFactors8 cell m).factors) = cell.factors := by
  unfold deliverFactors8
  bv_decide

theorem clearMycBit_removes_risk (f : FactorBits8) :
    hasMycRiskBit (clearMycBit f) = false := by
  unfold hasMycRiskBit clearMycBit
  bv_decide

theorem clearMycBit_preserves_osk (f : FactorBits8) :
    hasAllBits8 (clearMycBit f) coreOSKMask = hasAllBits8 f coreOSKMask := by
  unfold hasAllBits8 clearMycBit coreOSKMask bitOct4 bitSox2 bitKlf4 bitMyc
  bv_decide

def initialSomatic : BitCell :=
  { factors := 0b00000000#8, phase := phaseSomatic }

theorem sample_oskm_reaches_ips :
    (induceIPSFromSomatic initialSomatic oskmMask).phase = phaseIPS := by
  decide

theorem missing_factor_blocks_ips :
    (induceIPSFromSomatic initialSomatic (bitOct4 ||| bitSox2)).phase = phaseSomatic := by
  decide

end BioBitIPS

/-! ============================================================
  ## Layer 7: Whole-Human Physiological & Homeostasis Model
  ============================================================ -/
namespace BioBitWholeHuman

abbrev SystemBits16 := BitVec 16

def sysNeuro     : SystemBits16 := 0x0001#16
def sysEndocrine : SystemBits16 := 0x0002#16
def sysImmune    : SystemBits16 := 0x0004#16
def sysCardio    : SystemBits16 := 0x0008#16
def sysRespir    : SystemBits16 := 0x0010#16
def sysMetab     : SystemBits16 := 0x0020#16
def sysDigest    : SystemBits16 := 0x0040#16
def sysMusculo   : SystemBits16 := 0x0080#16
def sysGenomeRep : SystemBits16 := 0x0100#16
def sysRenewal   : SystemBits16 := 0x0200#16
def sysThermal   : SystemBits16 := 0x0400#16
def sysCircadian : SystemBits16 := 0x0800#16

def coreLifeMask16 : SystemBits16 :=
  sysNeuro ||| sysEndocrine ||| sysImmune ||| sysCardio |||
  sysRespir ||| sysMetab ||| sysGenomeRep ||| sysThermal

def fullHealthyMask16 : SystemBits16 :=
  coreLifeMask16 ||| sysDigest ||| sysMusculo ||| sysRenewal ||| sysCircadian

abbrev PhysioBits8 := BitVec 8

def physO2OK           : PhysioBits8 := 0b00000001#8
def physEnergyOK       : PhysioBits8 := 0b00000010#8
def physImmuneBal      : PhysioBits8 := 0b00000100#8
def physParasymp       : PhysioBits8 := 0b00001000#8
def physStressSurge    : PhysioBits8 := 0b00010000#8
def physCellularStrain : PhysioBits8 := 0b00100000#8

def healthyPhysioMask8 : PhysioBits8 :=
  physO2OK ||| physEnergyOK ||| physImmuneBal ||| physParasymp

abbrev OrganismPhase2 := BitVec 2

def phaseBaseline      : OrganismPhase2 := 0b00#2
def phaseStressed      : OrganismPhase2 := 0b01#2
def phaseRecovering    : OrganismPhase2 := 0b10#2
def phaseCriticalGuard : OrganismPhase2 := 0b11#2

structure HumanBitState where
  subsystems : SystemBits16
  physio     : PhysioBits8
  phase      : OrganismPhase2
  stressLoad : Nat
  deriving Repr, DecidableEq, Inhabited

def hasAll16 (x mask : SystemBits16) : Bool :=
  (x &&& mask) == mask

def hasAll8 (x mask : PhysioBits8) : Bool :=
  (x &&& mask) == mask

def stressThreshold : Nat := 10
def recoveryStepAmount : Nat := 4

def applyLoadStep (st : HumanBitState) (deltaLoad : Nat) : HumanBitState :=
  let nextLoad := st.stressLoad + deltaLoad
  let nextPhys :=
    (st.physio ||| physStressSurge ||| physCellularStrain) &&& (~~~physParasymp)
  if decide (nextLoad ≥ stressThreshold) then
    { st with
        physio     := nextPhys
        phase      := phaseCriticalGuard
        stressLoad := nextLoad }
  else
    { st with
        physio     := nextPhys
        phase      := phaseStressed
        stressLoad := nextLoad }

structure RecoveryEvidence where
  loadReduction : Nat
  recoveredPhysio : PhysioBits8
  recoveredSubsystems : SystemBits16
  deriving Repr, DecidableEq

def recoverStep (st : HumanBitState) (evidence : RecoveryEvidence) : HumanBitState :=
  let reducedLoad := st.stressLoad - evidence.loadReduction
  let restoredPhys :=
    (st.physio ||| evidence.recoveredPhysio) &&
      (~~~physStressSurge) && (~~~physCellularStrain)
  let restoredSub := st.subsystems ||| evidence.recoveredSubsystems
  let nextPhase :=
    if decide (reducedLoad < stressThreshold) then phaseBaseline else phaseRecovering
  { subsystems := restoredSub
    physio     := restoredPhys
    phase      := nextPhase
    stressLoad := reducedLoad }

theorem recoverStep_clears_stress_flags
    (st : HumanBitState) (evidence : RecoveryEvidence) :
    ((recoverStep st evidence).physio &&
      (physStressSurge ||| physCellularStrain)) = 0#8 := by
  simp [recoverStep, physStressSurge, physCellularStrain]

theorem recoverStep_preserves_unreported_subsystems
    (st : HumanBitState) (evidence : RecoveryEvidence) :
    (st.subsystems &&& (recoverStep st evidence).subsystems) = st.subsystems := by
  simp [recoverStep]
  bv_decide

theorem applyLoadStep_enters_critical_guard (st : HumanBitState) (deltaLoad : Nat)
    (hhigh : st.stressLoad + deltaLoad ≥ stressThreshold) :
    (applyLoadStep st deltaLoad).phase = phaseCriticalGuard := by
  simp [applyLoadStep, hhigh]

end BioBitWholeHuman

/-! ============================================================
  ## Layer 8: Delivery, Decay & Post-Therapy Outcome Evaluation
  ============================================================ -/
namespace BioBitDeliveryOutcome

abbrev DeliveryBits8 := BitVec 8

def delivEncapsulated : DeliveryBits8 := 0b00000001#8
def delivTargetHit    : DeliveryBits8 := 0b00000010#8
def delivUptakeDone   : DeliveryBits8 := 0b00000100#8
def delivPayloadOn    : DeliveryBits8 := 0b00001000#8

def fullDeliveryMask8 : DeliveryBits8 :=
  delivEncapsulated ||| delivTargetHit ||| delivUptakeDone ||| delivPayloadOn

def isDelivered8 (d : DeliveryBits8) : Bool :=
  (d &&& fullDeliveryMask8) == fullDeliveryMask8

def decayStep (d : DeliveryBits8) (residualUnits decayAmount : Nat) :
    DeliveryBits8 × Nat :=
  let nextResidual := residualUnits - decayAmount
  let nextDeliv :=
    if decide (nextResidual == 0) then d &&& (~~~delivPayloadOn) else d
  (nextDeliv, nextResidual)

abbrev OutcomeBits8 := BitVec 8

def outTargetCorrected  : OutcomeBits8 := 0b00000001#8
def outFunctionRestored : OutcomeBits8 := 0b00000010#8
def outNoPathology      : OutcomeBits8 := 0b00000100#8

def desiredOutcomeMask8 : OutcomeBits8 :=
  outTargetCorrected ||| outFunctionRestored ||| outNoPathology

def outcomeSatisfied8 (o : OutcomeBits8) : Bool :=
  (o &&& desiredOutcomeMask8) == desiredOutcomeMask8

theorem decayStep_residual_le (d : DeliveryBits8) (residualUnits decayAmount : Nat) :
    (decayStep d residualUnits decayAmount).2 ≤ residualUnits := by
  simp [decayStep, Nat.sub_le]

theorem decayStep_clears_payload_when_zero (d : DeliveryBits8) (residualUnits decayAmount : Nat)
    (hzero : residualUnits - decayAmount = 0) :
    ((decayStep d residualUnits decayAmount).1 &&& delivPayloadOn) = 0b00000000#8 := by
  simp [decayStep, hzero, delivPayloadOn]
  bv_decide

end BioBitDeliveryOutcome

/-! ============================================================
  ## Layer 9: Staged Therapy Protocol & Polygenic Coupling
  ============================================================ -/
namespace BioBitTherapyDesign

open BioBitDeliveryOutcome
open BioBitPolygenic

abbrev ConditionBits8 := BitVec 8

def flagEligible       : ConditionBits8 := 0b00000001#8
def flagPreconditioned : ConditionBits8 := 0b00000010#8
def flagTargetReady    : ConditionBits8 := 0b00000100#8
def flagImmuneAlert    : ConditionBits8 := 0b00001000#8
def flagOffTargetAlert : ConditionBits8 := 0b00010000#8
def flagStabilized     : ConditionBits8 := 0b00100000#8
def flagIntenseMon     : ConditionBits8 := 0b01000000#8

def anySafetyAlertMask8    : ConditionBits8 := flagImmuneAlert ||| flagOffTargetAlert
def precondReqMask8        : ConditionBits8 := flagEligible ||| flagTargetReady
def interventionReqMask8 : ConditionBits8 :=
  flagEligible ||| flagPreconditioned ||| flagTargetReady

abbrev ProtocolStage2 := BitVec 2

def stageScreening      : ProtocolStage2 := 0b00#2
def stagePreconditioned : ProtocolStage2 := 0b01#2
def stageIntervened     : ProtocolStage2 := 0b10#2
def stageHold           : ProtocolStage2 := 0b11#2

structure TherapySpecState where
  conds     : ConditionBits8
  delivery  : DeliveryBits8
  outcome   : OutcomeBits8
  stage     : ProtocolStage2
  doseUnits : Nat
  deriving Repr, DecidableEq, Inhabited

def hasAll8 (x mask : ConditionBits8) : Bool :=
  (x &&& mask) == mask

def hasSafetyAlert (conds : ConditionBits8) : Bool :=
  (conds &&& anySafetyAlertMask8) != 0b00000000#8

def applyPolygenicTierToConds (baseConds : ConditionBits8) (tier : RiskTier2) : ConditionBits8 :=
  if tier == tierEscalated then
    baseConds ||| flagIntenseMon ||| flagImmuneAlert
  else if tier == tierHigh then
    baseConds ||| flagIntenseMon
  else if tier == tierModerate then
    baseConds &&& (~~~flagIntenseMon)
  else
    baseConds &&& (~~~flagIntenseMon)

theorem applyPolygenicTier_preserves_alerts
    (baseConds : ConditionBits8) (tier : RiskTier2) :
    (baseConds &&& anySafetyAlertMask8) =
      (applyPolygenicTierToConds baseConds tier &&& anySafetyAlertMask8) := by
  unfold applyPolygenicTierToConds anySafetyAlertMask8
    flagImmuneAlert flagOffTargetAlert
  split <;> split <;> bv_decide

def triggerSafetyHold (st : TherapySpecState) : TherapySpecState :=
  { st with
      conds := st.conds ||| flagImmuneAlert
      stage := stageHold }

def advanceToPreconditioned (st : TherapySpecState) : TherapySpecState :=
  if hasSafetyAlert st.conds then
    triggerSafetyHold st
  else if st.stage == stageScreening && hasAll8 st.conds precondReqMask8 then
    { st with
        conds := st.conds ||| flagPreconditioned
        stage := stagePreconditioned }
  else
    st

def executeInterventionStep (st : TherapySpecState) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8) : TherapySpecState :=
  let nextDeliv := st.delivery ||| delivMask
  if hasSafetyAlert st.conds then
    { (triggerSafetyHold st) with delivery := nextDeliv }
  else if st.stage == stagePreconditioned &&
      hasAll8 st.conds interventionReqMask8 && isDelivered8 nextDeliv then
    let nextOut := st.outcome ||| outMask
    let nextConds :=
      if outcomeSatisfied8 nextOut then st.conds ||| flagStabilized else st.conds
    { st with
        conds     := nextConds
        delivery  := nextDeliv
        outcome   := nextOut
        stage     := stageIntervened
        doseUnits := st.doseUnits + deltaDose }
  else
    { st with delivery := nextDeliv }

def runTherapySpec (initConds : ConditionBits8) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8) : TherapySpecState :=
  let s0 : TherapySpecState :=
    { conds     := initConds
      delivery  := 0b00000000#8
      outcome   := 0b00000000#8
      stage     := stageScreening
      doseUnits := 0 }
  let s1 := advanceToPreconditioned s0
  executeInterventionStep s1 deltaDose delivMask outMask

def runTherapyFromPolygenic (genotype highEffectMask : PolyBits16)
    (baseConds : ConditionBits8) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8) : TherapySpecState :=
  let tier := diagnosePolygenicTier genotype highEffectMask
  let conds := applyPolygenicTierToConds baseConds tier
  runTherapySpec conds deltaDose delivMask outMask

theorem triggerSafetyHold_preserves_dose (st : TherapySpecState) :
    (triggerSafetyHold st).doseUnits = st.doseUnits := by
  rfl

theorem executeInterventionStep_no_dose_on_alert (st : TherapySpecState) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8)
    (halert : hasSafetyAlert st.conds = true) :
    (executeInterventionStep st deltaDose delivMask outMask).doseUnits = st.doseUnits ∧
    (executeInterventionStep st deltaDose delivMask outMask).stage = stageHold := by
  simp [executeInterventionStep, halert, triggerSafetyHold]

theorem executeInterventionStep_no_dose_without_readiness
    (st : TherapySpecState) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8)
    (hnotready : hasSafetyAlert st.conds = false)
    (hstage : st.stage = stagePreconditioned)
    (hreq : hasAll8 st.conds interventionReqMask8 = false) :
    (executeInterventionStep st deltaDose delivMask outMask).doseUnits = st.doseUnits := by
  simp [executeInterventionStep, hnotready, hstage, hreq]

theorem advance_missing_prerequisite_does_not_create_alert
    (st : TherapySpecState)
    (hclear : hasSafetyAlert st.conds = false)
    (hstage : st.stage = stageScreening)
    (hmissing : hasAll8 st.conds precondReqMask8 = false) :
    (advanceToPreconditioned st).stage = st.stage ∧
    hasSafetyAlert (advanceToPreconditioned st).conds = false := by
  simp [advanceToPreconditioned, hclear, hstage, hmissing]

theorem runFromPolygenic_escalated_holds (genotype highEffectMask : PolyBits16)
    (baseConds : ConditionBits8) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8)
    (hesc : diagnosePolygenicTier genotype highEffectMask = tierEscalated) :
    (runTherapyFromPolygenic genotype highEffectMask baseConds deltaDose delivMask outMask).stage = stageHold ∧
    (runTherapyFromPolygenic genotype highEffectMask baseConds deltaDose delivMask outMask).doseUnits = 0 := by
  have hAlert : hasSafetyAlert (applyPolygenicTierToConds baseConds (diagnosePolygenicTier genotype highEffectMask)) = true := by
    simp [hesc, applyPolygenicTierToConds, hasSafetyAlert, anySafetyAlertMask8,
      flagImmuneAlert, flagOffTargetAlert]
    bv_decide
  have hAdv : (advanceToPreconditioned
      { conds := applyPolygenicTierToConds baseConds (diagnosePolygenicTier genotype highEffectMask)
        delivery := 0b00000000#8
        outcome := 0b00000000#8
        stage := stageScreening
        doseUnits := 0 }).stage = stageHold := by
    simp [advanceToPreconditioned, hAlert, triggerSafetyHold]
  have hAdvDose : (advanceToPreconditioned
      { conds := applyPolygenicTierToConds baseConds (diagnosePolygenicTier genotype highEffectMask)
        delivery := 0b00000000#8
        outcome := 0b00000000#8
        stage := stageScreening
        doseUnits := 0 }).doseUnits = 0 := by
    simp [advanceToPreconditioned, hAlert, triggerSafetyHold]
  have hAdvAlert : hasSafetyAlert (advanceToPreconditioned
      { conds := applyPolygenicTierToConds baseConds (diagnosePolygenicTier genotype highEffectMask)
        delivery := 0b00000000#8
        outcome := 0b00000000#8
        stage := stageScreening
        doseUnits := 0 }).conds = true := by
    simp [advanceToPreconditioned, hAlert, triggerSafetyHold, hasSafetyAlert,
      anySafetyAlertMask8, flagImmuneAlert, flagOffTargetAlert]
    bv_decide
  simp only [runTherapyFromPolygenic, runTherapySpec]
  have hExec := executeInterventionStep_no_dose_on_alert
    (advanceToPreconditioned
      { conds := applyPolygenicTierToConds baseConds (diagnosePolygenicTier genotype highEffectMask)
        delivery := 0b00000000#8
        outcome := 0b00000000#8
        stage := stageScreening
        doseUnits := 0 })
    deltaDose delivMask outMask hAdvAlert
  exact ⟨hExec.2, by rw [hExec.1, hAdvDose]⟩

theorem sample_polygenic_high_stabilized :
    (runTherapyFromPolygenic
      0b0000000011111111#16
      0b0000000000000000#16
      (flagEligible ||| flagTargetReady)
      5
      fullDeliveryMask8
      desiredOutcomeMask8).stage = stageIntervened ∧
    hasAll8 (runTherapyFromPolygenic
      0b0000000011111111#16
      0b0000000000000000#16
      (flagEligible ||| flagTargetReady)
      5
      fullDeliveryMask8
      desiredOutcomeMask8).conds
      (flagTargetReady ||| flagIntenseMon ||| flagStabilized) = true := by
  decide

end BioBitTherapyDesign
