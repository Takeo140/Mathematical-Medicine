/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Polygenic Bit-Encoded Model Integrated with DNA-to-Therapy Pipeline
  (16-Locus Genotype/Risk BitVec, Additive & Weighted Polygenic Scores,
   DNA Risk Stratification & Therapy Guard Coupling, sorry = 0).

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
-/

namespace BioBitPolygenic

/-! ============================================================
  ## 1. Multi-Locus Bit Encoding & Polygenic Score
  ============================================================ -/

/-- 16-locus genotype/risk bitvector:
    each bit `i` (0..15) represents a risk/effect allele presence (`1` = present, `0` = absent). -/
abbrev PolyBits16 := BitVec 16

/-- 2-bit diagnostic risk tier:
    0b00 = Low risk
    0b01 = Intermediate risk
    0b10 = High polygenic risk
    0b11 = Guarded / High-burden escalation -/
abbrev RiskTier2 := BitVec 2

def tierLow        : RiskTier2 := 0b00#2
def tierModerate   : RiskTier2 := 0b01#2
def tierHigh       : RiskTier2 := 0b10#2
def tierEscalated  : RiskTier2 := 0b11#2

def bitAt16 (x : PolyBits16) (i : Nat) : Bool :=
  ((x >>> i).truncate 1) == 0b1#1

/-- Counts set risk bits across indices `0 .. n - 1`. -/
def countBitsUpTo (x : PolyBits16) : Nat → Nat
  | 0 => 0
  | k + 1 => countBitsUpTo x k + (if bitAt16 x k then 1 else 0)

/-- Unweighted polygenic score across all 16 loci (`0..16`). -/
def polygenicScore16 (x : PolyBits16) : Nat :=
  countBitsUpTo x 16

/-- Weighted polygenic score using per-locus weights (`List Nat`). -/
def weightedPolygenicScore (x : PolyBits16) (weights : List Nat) : Nat :=
  let rec go (idx : Nat) : List Nat → Nat
    | [] => 0
    | w :: rest => (if bitAt16 x idx then w else 0) + go (idx + 1) rest
  go 0 weights

def moderateThreshold : Nat := 4
def highThreshold     : Nat := 8

/-- DNA diagnostic stratification from 16-locus risk bits and an optional high-effect locus mask. -/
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

/-! ============================================================
  ## 2. Coupling Polygenic Diagnosis to Therapy Protocol Flags
  ============================================================ -/

/-- Therapy condition bits aligned with staged intervention guards:
    bit 0 (0x01): Eligible
    bit 1 (0x02): Preconditioned
    bit 2 (0x04): Target pathway / polygenic stratified target active
    bit 3 (0x08): Risk/escalation alert flag (1 = alert)
    bit 4 (0x10): Intensified monitoring required -/
abbrev ProtocolFlags8 := BitVec 8

def pfEligible       : ProtocolFlags8 := 0b00000001#8
def pfPreconditioned : ProtocolFlags8 := 0b00000010#8
def pfTargetStrat    : ProtocolFlags8 := 0b00000100#8
def pfRiskAlert      : ProtocolFlags8 := 0b00001000#8
def pfIntenseMonitor : ProtocolFlags8 := 0b00010000#8

/-- Maps diagnostic risk tier into initial protocol flags for therapy design. -/
def stratifyProtocolFlags (baseFlags : ProtocolFlags8) (tier : RiskTier2) : ProtocolFlags8 :=
  if tier == tierEscalated then
    (baseFlags ||| pfTargetStrat ||| pfIntenseMonitor ||| pfRiskAlert)
  else if tier == tierHigh then
    ((baseFlags ||| pfTargetStrat ||| pfIntenseMonitor) &&& (~~~pfRiskAlert))
  else if tier == tierModerate then
    ((baseFlags ||| pfTargetStrat) &&& (~~~pfRiskAlert) &&& (~~~pfIntenseMonitor))
  else
    (baseFlags &&& (~~~pfRiskAlert) &&& (~~~pfIntenseMonitor))

def hasFlag8 (flags mask : ProtocolFlags8) : Bool :=
  (flags &&& mask) == mask

/-! ============================================================
  ## 3. Verification Theorems (sorry = 0)
  ============================================================ -/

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

theorem high_tier_sets_target_and_monitoring (baseFlags : ProtocolFlags8) :
    hasFlag8 (stratifyProtocolFlags baseFlags tierHigh) (pfTargetStrat ||| pfIntenseMonitor) = true := by
  unfold stratifyProtocolFlags hasFlag8 tierHigh pfTargetStrat pfIntenseMonitor pfRiskAlert
  bv_decide

theorem escalated_tier_raises_risk_alert (baseFlags : ProtocolFlags8) :
    hasFlag8 (stratifyProtocolFlags baseFlags tierEscalated) pfRiskAlert = true := by
  unfold stratifyProtocolFlags hasFlag8 tierEscalated pfRiskAlert pfTargetStrat pfIntenseMonitor
  bv_decide

theorem moderate_or_low_clears_alert (baseFlags : ProtocolFlags8) :
    hasFlag8 (stratifyProtocolFlags baseFlags tierModerate) pfRiskAlert = false ∧
    hasFlag8 (stratifyProtocolFlags baseFlags tierLow) pfRiskAlert = false := by
  unfold stratifyProtocolFlags hasFlag8 tierModerate tierLow pfRiskAlert pfTargetStrat pfIntenseMonitor
  bv_decide

def sampleHighGenotype : PolyBits16 := 0b0000000011111111#16 -- 8 risk bits set
def sampleHighEffectMask : PolyBits16 := 0b0000000000000001#16

theorem sample_high_genotype_diagnosed :
    diagnosePolygenicTier sampleHighGenotype sampleHighEffectMask = tierEscalated := by
  decide

end BioBitPolygenic
