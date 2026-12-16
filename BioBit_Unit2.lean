/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Complete Bit-Encoded Biological Recovery Specification Suite (Lean 4 Core, sorry = 0):
    1. BioBitCore            : 2-bit Base / 6-bit Codon / 5-bit AA Synthesis & BitStream
    2. BioBitExpression      : Expression Gating & Post-Translation Function Bits
    3. BioBitMRNA            : GC-Biased Reverse Translation & Construct Verification
    4. BioBitDupRepair       : Antiparallel Replication & Bitwise Mismatch Repair
    5. BioBitPolygenic       : 16-Locus Polygenic Bits, Score & Baseline Susceptibility Tier
    6. BioBitIPS             : Factor Bitmasks, Reprogramming & Regenerative Cell Prep
    7. BioBitWholeHuman      : 16-bit Subsystems, Physiological Flags, Stress & Recovery
    8. BioBitDeliveryOutcome : Resource Delivery, Decay/Clearance & Restoration Check
    9. BioBitRecovery        : Multi-Step Biological Recovery, Bounds, Iff & Baseline Stability

  Note: Formal specification and invariant verification model of biological recovery dynamics;
  not a clinical or medical instruction.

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

def matureProteinFunction (res : SynthesisResult5) (baseFunc : FuncBits8) : FuncBits8 :=
  if res.chain.length > 0 then
    baseFunc ||| fullFunctionMask8
  else
    baseFunc &&& (~~~funcActive)

theorem gatedTranscription_blocks_when_closed (reg : RegBits8) (cs : List Codon6)
    (hclosed : canExpress8 reg = false) :
    gatedSynthesizeAA5 reg cs = { chain := [], terminated := false } := by
  simp [gatedSynthesizeAA5, hclosed]

end BioBitExpression

/-! ============================================================
  ## Layer 3: Reverse Translation & Construct Verification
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
  | [] => some [stopUAA6]
  | aa :: rest =>
      match selectHighGCCodonForAA5 aa, designGo rest with
      | some c, some cs => some (c :: cs)
      | _, _ => none

def designMRNACodons (targetProtein : List AA5) : Option (List Codon6) :=
  designGo targetProtein

structure ConstructBlueprint where
  targetSeq  : List AA5
  codonSeq   : List Codon6
  bits       : List Bool
  gcPromille : Nat
  deriving Repr, DecidableEq, Inhabited

def buildConstructBlueprint (targetProtein : List AA5) : Option ConstructBlueprint :=
  match designMRNACodons targetProtein with
  | none => none
  | some cs =>
      some {
        targetSeq  := targetProtein
        codonSeq   := cs
        bits       := codon6ListToBitStream cs
        gcPromille := gcPerMille6 cs
      }

def translateCodons : List Codon6 → List AA5 × Bool
  | [] => ([], false)
  | c :: rest =>
      match codon6ToAA5 c with
      | none => ([], true)
      | some aa =>
          let (tailAA, stopped) := translateCodons rest
          (aa :: tailAA, stopped)

theorem selectHighGCCodonForAA5_sound (aa : AA5) (c : Codon6)
    (h : selectHighGCCodonForAA5 aa = some c) :
    codon6ToAA5 c = some aa := by
  revert aa c
  decide

theorem translateCodons_designGo (targetProtein : List AA5) (cs : List Codon6)
    (h : designGo targetProtein = some cs) :
    translateCodons cs = (targetProtein, true) := by
  induction targetProtein generalizing cs with
  | nil =>
      simp [designGo] at h
      subst h
      decide
  | cons a rest ih =>
      simp only [designGo] at h
      cases ha : selectHighGCCodonForAA5 a with
      | none => simp [ha] at h
      | some c =>
          cases hrest : designGo rest with
          | none => simp [ha, hrest] at h
          | some subCs =>
              simp only [ha, hrest, Option.some.injEq] at h
              subst h
              have hAA : codon6ToAA5 c = some a :=
                selectHighGCCodonForAA5_sound a c ha
              have ihApplied := ih subCs hrest
              simp [translateCodons, hAA, ihApplied]

end BioBitMRNA

/-! ============================================================
  ## Layer 4: DNA Replication & Bitwise Mismatch Repair
  ============================================================ -/
namespace BioBitDupRepair

open BioBitCore

def complementNuc2 (b : Nuc2) : Nuc2 :=
  b ^^^ 0b01#2

def complementStrand2 (s : List Nuc2) : List Nuc2 :=
  s.map complementNuc2

def isBasePairMatch2 (b1 b2 : Nuc2) : Bool :=
  (b1 ^^^ b2) == 0b01#2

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

theorem isBasePairMatch2_complement (b : Nuc2) :
    isBasePairMatch2 b (complementNuc2 b) = true := by
  bv_decide

theorem isBasePairMatch2_eq_iff (b1 b2 : Nuc2) :
    isBasePairMatch2 b1 b2 = true ↔ b2 = complementNuc2 b1 := by
  revert b1 b2
  decide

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

end BioBitDupRepair

/-! ============================================================
  ## Layer 5: 16-Locus Polygenic Bits & Susceptibility Tier
  ============================================================ -/
namespace BioBitPolygenic

abbrev PolyBits16 := BitVec 16
abbrev RiskTier2  := BitVec 2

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
  ## Layer 6: Cellular Reprogramming & Regenerative Readiness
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

def clearMycBit (factors : FactorBits8) : FactorBits8 :=
  factors &&& (~~~bitMyc)

theorem sample_oskm_reaches_ips :
    (induceIPSFromSomatic { factors := 0#8, phase := phaseSomatic } oskmMask).phase = phaseIPS := by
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
def sysGenomeRep : SystemBits16 := 0x0100#16
def sysThermal   : SystemBits16 := 0x0400#16

def coreLifeMask16 : SystemBits16 :=
  sysNeuro ||| sysEndocrine ||| sysImmune ||| sysCardio |||
  sysRespir ||| sysMetab ||| sysGenomeRep ||| sysThermal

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

def stressThreshold : Nat := 10
def recoveryStepAmount : Nat := 4

def recoverStep (st : HumanBitState) : HumanBitState :=
  let reducedLoad := st.stressLoad - recoveryStepAmount
  let restoredPhys :=
    ((st.physio ||| healthyPhysioMask8) &&& (~~~physStressSurge)) &&& (~~~physCellularStrain)
  let restoredSub := st.subsystems ||| coreLifeMask16
  let nextPhase :=
    if decide (reducedLoad < stressThreshold) then phaseBaseline else phaseRecovering
  { subsystems := restoredSub
    physio     := restoredPhys
    phase      := nextPhase
    stressLoad := reducedLoad }

theorem recoverStep_clears_stress_flags (st : HumanBitState) :
    ((recoverStep st).physio &&& (physStressSurge ||| physCellularStrain)) = 0b00000000#8 := by
  unfold recoverStep physStressSurge physCellularStrain healthyPhysioMask8
    physO2OK physEnergyOK physImmuneBal physParasymp
  bv_decide

end BioBitWholeHuman

/-! ============================================================
  ## Layer 8: Resource Delivery, Decay & Restoration Check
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

end BioBitDeliveryOutcome

/-! ============================================================
  ## Layer 9: Biological Recovery & Homeostasis Restoration Core
  ============================================================ -/
namespace BioBitRecovery

open BioBitWholeHuman
open BioBitDeliveryOutcome

abbrev RecoveryBits8 := BitVec 8

def recCellularRepair   : RecoveryBits8 := 0b00000001#8
def recGenomicRepair    : RecoveryBits8 := 0b00000010#8
def recHomeostasisSync  : RecoveryBits8 := 0b00000100#8
def recStressDownshift  : RecoveryBits8 := 0b00001000#8

def fullRecoveryMask8 : RecoveryBits8 :=
  recCellularRepair ||| recGenomicRepair ||| recHomeostasisSync ||| recStressDownshift

structure BioRecoveryState where
  human         : HumanBitState
  recoveryBits  : RecoveryBits8
  outcome       : OutcomeBits8
  recoverySteps : Nat
  deriving Repr, DecidableEq, Inhabited

def isBaselineRecovered (st : BioRecoveryState) : Bool :=
  st.human.phase == phaseBaseline &&
  st.human.stressLoad < stressThreshold &&
  ((st.human.physio &&& (physStressSurge ||| physCellularStrain)) == 0b00000000#8) &&
  ((st.human.physio &&& healthyPhysioMask8) == healthyPhysioMask8)

def stepBioRecovery (st : BioRecoveryState) (loadRelief : Nat) : BioRecoveryState :=
  let nextLoad := st.human.stressLoad - loadRelief
  let nextPhys :=
    ((st.human.physio ||| healthyPhysioMask8) &&& (~~~physStressSurge)) &&& (~~~physCellularStrain)
  let nextSub := st.human.subsystems ||| coreLifeMask16
  let nextPhase :=
    if decide (nextLoad < stressThreshold) then phaseBaseline else phaseRecovering
  let nextOutcome :=
    if decide (nextLoad < stressThreshold) then desiredOutcomeMask8 else st.outcome
  { human :=
      { subsystems := nextSub
        physio     := nextPhys
        phase      := nextPhase
        stressLoad := nextLoad }
    recoveryBits  := st.recoveryBits ||| fullRecoveryMask8
    outcome       := nextOutcome
    recoverySteps := st.recoverySteps + 1 }

def runBioRecovery : BioRecoveryState → Nat → Nat → BioRecoveryState
  | st, 0, _ => st
  | st, k + 1, loadRelief => runBioRecovery (stepBioRecovery st loadRelief) k loadRelief

theorem stepBioRecovery_stress_non_increasing (st : BioRecoveryState) (loadRelief : Nat) :
    (stepBioRecovery st loadRelief).human.stressLoad ≤ st.human.stressLoad := by
  simp [stepBioRecovery, Nat.sub_le]

theorem stepBioRecovery_clears_acute_strain (st : BioRecoveryState) (loadRelief : Nat) :
    (((stepBioRecovery st loadRelief).human.physio) &&& (physStressSurge ||| physCellularStrain)) =
      0b00000000#8 := by
  unfold stepBioRecovery physStressSurge physCellularStrain healthyPhysioMask8
    physO2OK physEnergyOK physImmuneBal physParasymp
  bv_decide

theorem stepBioRecovery_sets_healthy_physio (st : BioRecoveryState) (loadRelief : Nat) :
    (((stepBioRecovery st loadRelief).human.physio) &&& healthyPhysioMask8) =
      healthyPhysioMask8 := by
  unfold stepBioRecovery physStressSurge physCellularStrain healthyPhysioMask8
    physO2OK physEnergyOK physImmuneBal physParasymp
  bv_decide

theorem runBioRecovery_stress_non_increasing (st : BioRecoveryState) (steps loadRelief : Nat) :
    (runBioRecovery st steps loadRelief).human.stressLoad ≤ st.human.stressLoad := by
  induction steps generalizing st with
  | zero => simp [runBioRecovery]
  | succ k ih =>
      simp only [runBioRecovery]
      exact Nat.le_trans (ih (stepBioRecovery st loadRelief))
        (stepBioRecovery_stress_non_increasing st loadRelief)

theorem runBioRecovery_stress_ge_zero (st : BioRecoveryState) (steps loadRelief : Nat) :
    0 ≤ (runBioRecovery st steps loadRelief).human.stressLoad := by
  exact Nat.zero_le _

theorem runBioRecovery_stress_eq (st : BioRecoveryState) (steps loadRelief : Nat) :
    (runBioRecovery st steps loadRelief).human.stressLoad =
      st.human.stressLoad - steps * loadRelief := by
  induction steps generalizing st with
  | zero =>
      simp [runBioRecovery]
  | succ k ih =>
      simp only [runBioRecovery, ih, stepBioRecovery, Nat.sub_sub]
      congr 1
      omega

theorem runBioRecovery_zero_at_bound (st : BioRecoveryState) (steps loadRelief : Nat)
    (hcover : st.human.stressLoad ≤ steps * loadRelief) :
    (runBioRecovery st steps loadRelief).human.stressLoad = 0 := by
  rw [runBioRecovery_stress_eq]
  omega

theorem runBioRecovery_steps_eq (st : BioRecoveryState) (steps loadRelief : Nat) :
    (runBioRecovery st steps loadRelief).recoverySteps = st.recoverySteps + steps := by
  induction steps generalizing st with
  | zero => simp [runBioRecovery]
  | succ k ih =>
      simp only [runBioRecovery, ih, stepBioRecovery]
      omega

theorem runBioRecovery_physio_invariants (st : BioRecoveryState) (steps loadRelief : Nat)
    (hpos : 1 ≤ steps) :
    (((runBioRecovery st steps loadRelief).human.physio) &&& (physStressSurge ||| physCellularStrain)) =
      0b00000000#8 ∧
    (((runBioRecovery st steps loadRelief).human.physio) &&& healthyPhysioMask8) =
      healthyPhysioMask8 := by
  cases steps with
  | zero => omega
  | succ k =>
      induction k generalizing st with
      | zero =>
          simp only [runBioRecovery]
          exact ⟨stepBioRecovery_clears_acute_strain st loadRelief,
                 stepBioRecovery_sets_healthy_physio st loadRelief⟩
      | succ m ih =>
          simp only [runBioRecovery]
          exact ih (stepBioRecovery st loadRelief)

theorem runBioRecovery_phaseBaseline_iff (st : BioRecoveryState) (steps loadRelief : Nat)
    (hpos : 1 ≤ steps) :
    (runBioRecovery st steps loadRelief).human.phase = phaseBaseline ↔
      st.human.stressLoad - steps * loadRelief < stressThreshold := by
  cases steps with
  | zero => omega
  | succ k =>
      induction k generalizing st with
      | zero =>
          simp only [runBioRecovery, stepBioRecovery, Nat.one_mul]
          by_cases hlt : st.human.stressLoad - loadRelief < stressThreshold
          · simp [hlt]
          · simp [hlt, phaseRecovering, phaseBaseline]
      | succ m ih =>
          have hStepEq :
              (stepBioRecovery st loadRelief).human.stressLoad - (m + 1) * loadRelief =
                st.human.stressLoad - (m + 2) * loadRelief := by
            simp only [stepBioRecovery, Nat.sub_sub]
            congr 1
            omega
          simp only [runBioRecovery]
          rw [ih (stepBioRecovery st loadRelief), hStepEq]

theorem runBioRecovery_isBaselineRecovered_iff (st : BioRecoveryState) (steps loadRelief : Nat)
    (hpos : 1 ≤ steps) :
    isBaselineRecovered (runBioRecovery st steps loadRelief) = true ↔
      st.human.stressLoad - steps * loadRelief < stressThreshold := by
  have ⟨hClear, hHealthy⟩ := runBioRecovery_physio_invariants st steps loadRelief hpos
  have hLoad := runBioRecovery_stress_eq st steps loadRelief
  have hPhase := runBioRecovery_phaseBaseline_iff st steps loadRelief hpos
  unfold isBaselineRecovered
  rw [hClear, hHealthy, hLoad]
  simp only [beq_self_eq_true, Bool.and_true, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · intro ⟨_, hlt⟩
    exact hlt
  · intro hlt
    exact ⟨beq_iff_eq.mpr (hPhase.mpr hlt), hlt⟩

theorem runBioRecovery_preserves_baseline (st : BioRecoveryState) (steps loadRelief : Nat)
    (hbase : isBaselineRecovered st = true) :
    isBaselineRecovered (runBioRecovery st steps loadRelief) = true := by
  cases steps with
  | zero =>
      simp [runBioRecovery, hbase]
  | succ k =>
      have hpos : 1 ≤ k + 1 := by omega
      rw [runBioRecovery_isBaselineRecovered_iff st (k + 1) loadRelief hpos]
      unfold isBaselineRecovered at hbase
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
      have hInitLt : st.human.stressLoad < stressThreshold := hbase.1.1.2
      omega

def sampleStressedOrganism : BioRecoveryState :=
  { human :=
      { subsystems := 0#16
        physio     := physStressSurge ||| physCellularStrain
        phase      := phaseStressed
        stressLoad := 18 }
    recoveryBits  := 0#8
    outcome       := 0#8
    recoverySteps := 0 }

theorem sample_organism_recovers_to_baseline :
    let final := runBioRecovery sampleStressedOrganism 3 4
    final.human.phase = phaseBaseline ∧
    final.human.stressLoad = 6 ∧
    isBaselineRecovered final = true := by
  decide

end BioBitRecovery
