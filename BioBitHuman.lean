/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Whole-Human Bit-Encoded Physiological & Homeostasis Model
  (16-bit Subsystem Flags, Physiological Status Bits, Stress Load & Recovery Transitions,
   Safety Guard & Homeostasis Invariants, sorry = 0).

  Lean 4 core only (no Mathlib dependency).
-/

namespace BioBitWholeHuman

/-! ============================================================
  ## 1. Whole-Body Subsystem Bitmasks (16-bit)
  ============================================================ -/

/-- 16-bit human physiological subsystem register:
    bit 0  (0x0001): Neuro-autonomic regulation
    bit 1  (0x0002): Endocrine / hormonal signaling
    bit 2  (0x0004): Innate & adaptive immunity
    bit 3  (0x0008): Cardiovascular circulation
    bit 4  (0x0010): Respiratory gas exchange
    bit 5  (0x0020): Cellular energy / ATP metabolism
    bit 6  (0x0040): Nutrient absorption / digestion
    bit 7  (0x0080): Musculoskeletal / locomotor support
    bit 8  (0x0100): Genomic replication & DNA repair
    bit 9  (0x0200): Tissue maintenance / stem-cell renewal
    bit 10 (0x0400): Thermal & fluid homeostasis
    bit 11 (0x0800): Sensory / circadian rhythm synchronization -/
abbrev SystemBits16 := BitVec 16

def sysNeuro      : SystemBits16 := 0x0001#16
def sysEndocrine  : SystemBits16 := 0x0002#16
def sysImmune     : SystemBits16 := 0x0004#16
def sysCardio     : SystemBits16 := 0x0008#16
def sysRespir     : SystemBits16 := 0x0010#16
def sysMetab      : SystemBits16 := 0x0020#16
def sysDigest     : SystemBits16 := 0x0040#16
def sysMusculo    : SystemBits16 := 0x0080#16
def sysGenomeRep  : SystemBits16 := 0x0100#16
def sysRenewal    : SystemBits16 := 0x0200#16
def sysThermal    : SystemBits16 := 0x0400#16
def sysCircadian  : SystemBits16 := 0x0800#16

/-- Core life-support & maintenance mask. -/
def coreLifeMask16 : SystemBits16 :=
  sysNeuro ||| sysEndocrine ||| sysImmune ||| sysCardio |||
  sysRespir ||| sysMetab ||| sysGenomeRep ||| sysThermal

/-- Full baseline physiological mask. -/
def fullHealthyMask16 : SystemBits16 :=
  coreLifeMask16 ||| sysDigest ||| sysMusculo ||| sysRenewal ||| sysCircadian

/-! ============================================================
  ## 2. Physiological State Bits & Organism Phase
  ============================================================ -/

/-- 8-bit physiological balance/flag register:
    bit 0 (0x01): Oxygenation adequate
    bit 1 (0x02): Energy reserve adequate
    bit 2 (0x04): Inflammatory/immune balance normal
    bit 3 (0x08): Parasympathetic recovery active
    bit 4 (0x10): Acute stress / sympathetic surge flag
    bit 5 (0x20): Oxidative / cellular strain flag -/
abbrev PhysioBits8 := BitVec 8

def physO2OK          : PhysioBits8 := 0b00000001#8
def physEnergyOK      : PhysioBits8 := 0b00000010#8
def physImmuneBal     : PhysioBits8 := 0b00000100#8
def physParasymp      : PhysioBits8 := 0b00001000#8
def physStressSurge   : PhysioBits8 := 0b00010000#8
def physCellularStrain: PhysioBits8 := 0b00100000#8

def healthyPhysioMask8 : PhysioBits8 :=
  physO2OK ||| physEnergyOK ||| physImmuneBal ||| physParasymp

/-- 2-bit systemic phase:
    0b00 = Baseline
    0b01 = Stressed
    0b10 = Recovering
    0b11 = CriticalGuard -/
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

/-- Applies an external or internal load (`deltaLoad`) and updates systemic phase.
    If load reaches or exceeds `stressThreshold`, enters `phaseCriticalGuard` and
    suppresses `physParasymp` while raising `physStressSurge` and `physCellularStrain`. -/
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

/-- Executes a rest/homeostasis recovery step: reduces `stressLoad`, restores
    parasympathetic & healthy physiological flags, and returns to `phaseBaseline`
    once load drops below `stressThreshold`. -/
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

/-! ============================================================
  ## 3. Core Verification Theorems (sorry = 0)
  ============================================================ -/

theorem recoverStep_clears_stress_flags (st : HumanBitState) :
    ((recoverStep st).physio &&& (physStressSurge ||| physCellularStrain)) = 0b00000000#8 := by
  unfold recoverStep physStressSurge physCellularStrain healthyPhysioMask8
    physO2OK physEnergyOK physImmuneBal physParasymp
  bv_decide

theorem recoverStep_sets_parasymp (st : HumanBitState) :
    hasAll8 (recoverStep st).physio physParasymp = true := by
  unfold recoverStep hasAll8 healthyPhysioMask8 physParasymp
    physO2OK physEnergyOK physImmuneBal physStressSurge physCellularStrain
  bv_decide

theorem recoverStep_restores_core_subsystems (st : HumanBitState) :
    hasAll16 (recoverStep st).subsystems coreLifeMask16 = true := by
  unfold recoverStep hasAll16 coreLifeMask16 sysNeuro sysEndocrine sysImmune
    sysCardio sysRespir sysMetab sysGenomeRep sysThermal
  bv_decide

theorem recoverStep_load_le (st : HumanBitState) :
    (recoverStep st).stressLoad ≤ st.stressLoad := by
  simp [recoverStep, Nat.sub_le]

theorem applyLoadStep_enters_critical_guard (st : HumanBitState) (deltaLoad : Nat)
    (hhigh : st.stressLoad + deltaLoad ≥ stressThreshold) :
    (applyLoadStep st deltaLoad).phase = phaseCriticalGuard := by
  simp [applyLoadStep, hhigh]

def baselineHuman : HumanBitState :=
  { subsystems := fullHealthyMask16
    physio     := healthyPhysioMask8
    phase      := phaseBaseline
    stressLoad := 2 }

theorem sample_overload_then_recover :
    (recoverStep (recoverStep (applyLoadStep baselineHuman 10))).phase = phaseBaseline := by
  decide

end BioBitWholeHuman
