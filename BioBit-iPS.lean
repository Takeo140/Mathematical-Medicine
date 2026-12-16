/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Bit-Encoded iPS Cell Reprogramming Model
  (Factor Bitmasks, Multi-Stage Bit Transitions, Risk/Invariant Checks, sorry = 0).

  Lean 4 core only (no Mathlib dependency).
-/

namespace BioBitIPSReprogramming

/-- 8-bit factor/state register:
    bit 0 (0x01): Oct4-like factor
    bit 1 (0x02): Sox2-like factor
    bit 2 (0x04): Klf4-like factor
    bit 3 (0x08): Myc-like factor (proliferation / risk bit)
    bit 4 (0x10): Endogenous pluripotency network active
    bit 5 (0x20): Somatic differentiation lock cleared -/
abbrev FactorBits8 := BitVec 8

def bitOct4          : FactorBits8 := 0b00000001#8
def bitSox2          : FactorBits8 := 0b00000010#8
def bitKlf4          : FactorBits8 := 0b00000100#8
def bitMyc           : FactorBits8 := 0b00001000#8
def bitPluripotent   : FactorBits8 := 0b00010000#8
def bitSomaticUnlock : FactorBits8 := 0b00100000#8

/-- Core OSKM factor mask (`Oct4 ||| Sox2 ||| Klf4 ||| Myc`). -/
def oskmMask : FactorBits8 :=
  bitOct4 ||| bitSox2 ||| bitKlf4 ||| bitMyc

/-- Minimal reprogramming requirement (`Oct4 ||| Sox2 ||| Klf4`). -/
def coreOSKMask : FactorBits8 :=
  bitOct4 ||| bitSox2 ||| bitKlf4

/-- Cell differentiation state encoded in 2 bits:
    0b00 = Somatic
    0b01 = Reprogramming (Intermediate)
    0b10 = IPS -/
abbrev CellPhase2 := BitVec 2

def phaseSomatic       : CellPhase2 := 0b00#2
def phaseReprogramming : CellPhase2 := 0b01#2
def phaseIPS           : CellPhase2 := 0b10#2

structure BitCell where
  factors : FactorBits8
  phase   : CellPhase2
  deriving Repr, DecidableEq, Inhabited

/-- Checks whether all bits set in `mask` are also set (1) in `factors`. -/
def hasAllBits8 (factors mask : FactorBits8) : Bool :=
  (factors &&& mask) == mask

/-- Delivers external factor bits (`deliveryMask`) into a cell via bitwise OR (`|||`). -/
def deliverFactors8 (cell : BitCell) (deliveryMask : FactorBits8) : BitCell :=
  { cell with factors := cell.factors ||| deliveryMask }

/-- Stage 1 transition: somatic cell enters reprogramming phase if `coreOSKMask` is present
    and somatic lock bit is cleared. -/
def stepToReprogramming (cell : BitCell) : BitCell :=
  let unlocked := cell.factors ||| bitSomaticUnlock
  if cell.phase == phaseSomatic && hasAllBits8 unlocked coreOSKMask then
    { factors := unlocked, phase := phaseReprogramming }
  else
    cell

/-- Stage 2 transition: reprogramming cell matures into iPS phase once pluripotency bit
    can be activated under `coreOSKMask`. -/
def stepToIPS (cell : BitCell) : BitCell :=
  if cell.phase == phaseReprogramming && hasAllBits8 cell.factors coreOSKMask then
    { factors := cell.factors ||| bitPluripotent, phase := phaseIPS }
  else
    cell

/-- Two-stage iPS induction pipeline starting from factor delivery. -/
def induceIPSFromSomatic (cell : BitCell) (deliveryMask : FactorBits8) : BitCell :=
  stepToIPS (stepToReprogramming (deliverFactors8 cell deliveryMask))

/-- Safety flag: true when Myc-like bit is active (`(factors &&& bitMyc) != 0`). -/
def hasMycRiskBit (factors : FactorBits8) : Bool :=
  (factors &&& bitMyc) != 0b00000000#8

/-- Clears Myc-like bit via bitwise AND with bitwise NOT (`~~~`). -/
def clearMycBit (factors : FactorBits8) : FactorBits8 :=
  factors &&& (~~~bitMyc)

/-! ============================================================
  ## Theorems (sorry = 0)
  ============================================================ -/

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

def oskmDelivery : FactorBits8 :=
  oskmMask

theorem sample_oskm_reaches_ips :
    (induceIPSFromSomatic initialSomatic oskmDelivery).phase = phaseIPS := by
  decide

theorem sample_oskm_sets_pluripotency :
    hasAllBits8 (induceIPSFromSomatic initialSomatic oskmDelivery).factors bitPluripotent = true := by
  decide

theorem missing_factor_blocks_ips :
    -- Only Oct4 + Sox2 delivered (Klf4 missing)
    (induceIPSFromSomatic initialSomatic (bitOct4 ||| bitSox2)).phase = phaseSomatic := by
  decide

end BioBitIPSReprogramming
