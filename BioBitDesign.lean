/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Bit-Encoded Therapy Protocol Design & Guard Verification Model
  (Preconditions, Contraindication / Risk Guards, Staged Intervention Transitions,
   Safety Invariants, sorry = 0).

  Note: This is a formal specification model for checking protocol logic and
  state transitions, not a clinical treatment or medical instruction.

  Lean 4 core only (no Mathlib dependency).
-/

namespace BioBitTherapyDesign

/-! ============================================================
  ## 1. State Bitmasks & Protocol Stages
  ============================================================ -/

/-- 8-bit clinical/system condition flags for protocol logic checking:
    bit 0 (0x01): Baseline eligibility criteria met
    bit 1 (0x02): Preconditioning / preparation completed
    bit 2 (0x04): Target pathway / biomarker bit active
    bit 3 (0x08): Contraindication / adverse risk flag (1 = risk present)
    bit 4 (0x10): Post-intervention stabilization verified -/
abbrev ConditionBits8 := BitVec 8

def flagEligible      : ConditionBits8 := 0b00000001#8
def flagPreconditioned: ConditionBits8 := 0b00000010#8
def flagTargetReady   : ConditionBits8 := 0b00000100#8
def flagRiskAlert     : ConditionBits8 := 0b00001000#8
def flagStabilized    : ConditionBits8 := 0b00010000#8

def precondReqMask : ConditionBits8 := flagEligible ||| flagTargetReady
def interventionReqMask : ConditionBits8 :=
  flagEligible ||| flagPreconditioned ||| flagTargetReady

/-- 2-bit protocol stage:
    0b00 = Screening
    0b01 = Preconditioned
    0b10 = Intervened
    0b11 = Hold / Guarded -/
abbrev ProtocolStage2 := BitVec 2

def stageScreening     : ProtocolStage2 := 0b00#2
def stagePreconditioned: ProtocolStage2 := 0b01#2
def stageIntervened    : ProtocolStage2 := 0b10#2
def stageHold          : ProtocolStage2 := 0b11#2

structure TherapySpecState where
  conds : ConditionBits8
  stage : ProtocolStage2
  doseUnits : Nat
  deriving Repr, DecidableEq, Inhabited

def hasAll8 (x mask : ConditionBits8) : Bool :=
  (x &&& mask) == mask

def hasRisk (conds : ConditionBits8) : Bool :=
  (conds &&& flagRiskAlert) != 0b00000000#8

/-- Raises a risk alert bit and forces protocol state into `stageHold` without
    increasing `doseUnits`. -/
def triggerSafetyHold (st : TherapySpecState) : TherapySpecState :=
  { st with
      conds := st.conds ||| flagRiskAlert
      stage := stageHold }

/-- Clears risk alert bit via bitwise AND with bitwise NOT (`~~~`). -/
def clearRiskAlert (conds : ConditionBits8) : ConditionBits8 :=
  conds &&& (~~~flagRiskAlert)

/-- Stage 1 transition: moves from `stageScreening` to `stagePreconditioned`
    only when `precondReqMask` holds and no risk alert is active. -/
def advanceToPreconditioned (st : TherapySpecState) : TherapySpecState :=
  if st.stage == stageScreening && (!hasRisk st.conds) && hasAll8 st.conds precondReqMask then
    { st with
        conds := st.conds ||| flagPreconditioned
        stage := stagePreconditioned }
  else
    triggerSafetyHold st

/-- Stage 2 transition: applies a planned `deltaDose` and enters `stageIntervened`
    only when `stagePreconditioned`, `interventionReqMask`, and `!hasRisk` all hold. -/
def executeInterventionStep (st : TherapySpecState) (deltaDose : Nat) : TherapySpecState :=
  if st.stage == stagePreconditioned && (!hasRisk st.conds) &&
      hasAll8 st.conds interventionReqMask then
    { st with
        conds     := st.conds ||| flagStabilized
        stage     := stageIntervened
        doseUnits := st.doseUnits + deltaDose }
  else
    triggerSafetyHold st

/-- Full two-step protocol design runner. -/
def runTherapySpec (initConds : ConditionBits8) (deltaDose : Nat) : TherapySpecState :=
  let s0 : TherapySpecState := { conds := initConds, stage := stageScreening, doseUnits := 0 }
  let s1 := advanceToPreconditioned s0
  executeInterventionStep s1 deltaDose

/-! ============================================================
  ## 2. Formal Guard & Consistency Theorems (sorry = 0)
  ============================================================ -/

theorem triggerSafetyHold_sets_risk (st : TherapySpecState) :
    hasRisk (triggerSafetyHold st).conds = true := by
  unfold triggerSafetyHold hasRisk flagRiskAlert
  bv_decide

theorem triggerSafetyHold_preserves_dose (st : TherapySpecState) :
    (triggerSafetyHold st).doseUnits = st.doseUnits := by
  rfl

theorem clearRiskAlert_removes_risk (c : ConditionBits8) :
    hasRisk (clearRiskAlert c) = false := by
  unfold hasRisk clearRiskAlert flagRiskAlert
  bv_decide

theorem executeInterventionStep_no_dose_on_risk (st : TherapySpecState) (deltaDose : Nat)
    (hrisk : hasRisk st.conds = true) :
    (executeInterventionStep st deltaDose).doseUnits = st.doseUnits ∧
    (executeInterventionStep st deltaDose).stage = stageHold := by
  simp [executeInterventionStep, hrisk, triggerSafetyHold]

def validInputConds : ConditionBits8 :=
  flagEligible ||| flagTargetReady

theorem sample_valid_protocol_reaches_intervened :
    (runTherapySpec validInputConds 5).stage = stageIntervened ∧
    (runTherapySpec validInputConds 5).doseUnits = 5 := by
  decide

theorem sample_risk_blocks_intervention :
    (runTherapySpec (validInputConds ||| flagRiskAlert) 5).stage = stageHold ∧
    (runTherapySpec (validInputConds ||| flagRiskAlert) 5).doseUnits = 0 := by
  decide

end BioBitTherapyDesign
