License Apache 2.0  Takeo Yamamoto
/-!
# 癌治療における単剤耐性と併用療法の寛解到達性をモデル化した Lean 4 コード

外部ライブラリ（Mathlib）に依存しない **純粋な Lean 4** で記述されています。

## モデル概要
実際の腫瘍生物学・臨床治療は極めて複雑であり、このコードは医学的助言や
実際の治療法ではなく、**単剤療法による耐性細胞の残存**と**併用療法による完全寛解への到達**
を簡略化した状態遷移モデルとして形式化したものです。

- **状態 (`TumorState`)**:
  - `sensitive`: 治療感受性のある腫瘍細胞数
  - `resistant`: 単剤耐性を持つ腫瘍細胞数
  - `healthy`: 正常細胞数（安全性制約用）
- **治療法 (`Therapy`)**:
  - `monotherapy`（単剤療法）: 感受性細胞は減らせるが、耐性細胞は減らせない
  - `combination`（併用療法）: 感受性細胞・耐性細胞の両方を同時に減らす

## 主な定理
1. `monotherapy_cannot_clear_resistant`:
   耐性細胞が 1 個以上存在する場合、単剤療法を何回繰り返しても完全寛解 (`inRemission`) には至らない。
2. `combination_achieves_remission`:
   十分なステップ数 `n` の併用療法を適用すれば、任意の初期状態から必ず完全寛解に到達する。
3. `combination_safe_under_budget`:
   正常細胞の初期数が十分大きければ、寛解到達に必要なステップ数全体を通じて安全下限を保てる。
-/

namespace CancerTherapy

/-- 簡略化した腫瘍・正常細胞の状態 -/
structure TumorState where
  sensitive : Nat  -- 感受性腫瘍細胞数
  resistant : Nat  -- 単剤耐性腫瘍細胞数
  healthy   : Nat  -- 正常細胞数
deriving Repr, DecidableEq

/-- 腫瘍細胞の総数 -/
def totalTumor (s : TumorState) : Nat :=
  s.sensitive + s.resistant

/-- 完全寛解（残存腫瘍細胞が 0） -/
def inRemission (s : TumorState) : Prop :=
  s.sensitive = 0 ∧ s.resistant = 0

/-- 安全性条件（正常細胞数が下限 `minHealthy` 以上） -/
def isSafe (minHealthy : Nat) (s : TumorState) : Prop :=
  minHealthy ≤ s.healthy

/-- 治療パラメータ -/
structure TherapyParams where
  killSens : Nat      -- 1 ステップあたりの感受性細胞減少量
  killRes  : Nat      -- 1 ステップあたりの耐性細胞減少量（併用療法時）
  toxicity : Nat      -- 1 ステップあたりの正常細胞へのダメージ
  hSensPos : 0 < killSens
  hResPos  : 0 < killRes

/-- 治療タイプ -/
inductive Therapy where
  | monotherapy  -- 単剤療法（耐性細胞に効かない）
  | combination  -- 併用療法（耐性細胞にも効く）
deriving Repr, DecidableEq

/-- 1 ステップの状態遷移 -/
def step (p : TherapyParams) (t : Therapy) (s : TumorState) : TumorState :=
  match t with
  | .monotherapy =>
      { sensitive := s.sensitive - p.killSens
        resistant := s.resistant
        healthy   := s.healthy - p.toxicity }
  | .combination =>
      { sensitive := s.sensitive - p.killSens
        resistant := s.resistant - p.killRes
        healthy   := s.healthy - p.toxicity }

/-- 指定した治療を `n` 回連続適用した後の状態 -/
def runTherapy (p : TherapyParams) (t : Therapy) : Nat → TumorState → TumorState
  | 0,     s => s
  | n + 1, s => runTherapy p t n (step p t s)

/-! ## 1. 単剤療法の限界 -/

/-- 単剤療法は `n` 回適用しても耐性細胞数を減らせない -/
theorem monotherapy_resistant_eq (p : TherapyParams) (n : Nat) (s : TumorState) :
    (runTherapy p .monotherapy n s).resistant = s.resistant := by
  induction n generalizing s with
  | zero => simp [runTherapy]
  | succ n ih => simp [runTherapy, step, ih]

/--
**定理 1（単剤療法の限界）**:
耐性細胞が 1 個以上あるとき、単剤療法を何回繰り返しても完全寛解には到達しない。
-/
theorem monotherapy_cannot_clear_resistant (p : TherapyParams) (n : Nat) (s : TumorState)
    (hres : 0 < s.resistant) :
    ¬ inRemission (runTherapy p .monotherapy n s) := by
  unfold inRemission
  rw [monotherapy_resistant_eq]
  omega

/-! ## 2. 併用療法の閉形式と寛解到達性 -/

/-- 併用療法 `n` 回後の `sensitive` -/
theorem combination_sensitive_eq (p : TherapyParams) (n : Nat) (s : TumorState) :
    (runTherapy p .combination n s).sensitive = s.sensitive - n * p.killSens := by
  induction n generalizing s with
  | zero => simp [runTherapy]
  | succ n ih =>
    simp [runTherapy, step, ih, Nat.succ_mul]
    omega

/-- 併用療法 `n` 回後の `resistant` -/
theorem combination_resistant_eq (p : TherapyParams) (n : Nat) (s : TumorState) :
    (runTherapy p .combination n s).resistant = s.resistant - n * p.killRes := by
  induction n generalizing s with
  | zero => simp [runTherapy]
  | succ n ih =>
    simp [runTherapy, step, ih, Nat.succ_mul]
    omega

/-- 併用療法 `n` 回後の `healthy` -/
theorem combination_healthy_eq (p : TherapyParams) (n : Nat) (s : TumorState) :
    (runTherapy p .combination n s).healthy = s.healthy - n * p.toxicity := by
  induction n generalizing s with
  | zero => simp [runTherapy]
  | succ n ih =>
    simp [runTherapy, step, ih, Nat.succ_mul]
    omega

/-- 併用療法 1 ステップで腫瘍総数は単調非増加 -/
theorem combination_reduces_tumor (p : TherapyParams) (s : TumorState) :
    totalTumor (step p .combination s) ≤ totalTumor s := by
  dsimp [totalTumor, step]
  omega

/--
**定理 2（併用療法による完全寛解の到達可能性）**:
十分なステップ数 `n`（ここでは `max s.sensitive s.resistant` を上界として使用）の
併用療法を適用すると、任意の初期状態から必ず完全寛解 (`inRemission`) に到達する。
-/
theorem combination_achieves_remission (p : TherapyParams) (s : TumorState) :
    ∃ n : Nat, inRemission (runTherapy p .combination n s) := by
  refine ⟨Nat.max s.sensitive s.resistant, ?_⟩
  unfold inRemission
  rw [combination_sensitive_eq, combination_resistant_eq]
  have hs_le : s.sensitive ≤ Nat.max s.sensitive s.resistant := Nat.le_max_left _ _
  have hr_le : s.resistant ≤ Nat.max s.sensitive s.resistant := Nat.le_max_right _ _
  have hs_mul : s.sensitive ≤ Nat.max s.sensitive s.resistant * p.killSens :=
    Nat.le_trans hs_le (Nat.le_mul_of_pos_right _ p.hSensPos)
  have hr_mul : s.resistant ≤ Nat.max s.sensitive s.resistant * p.killRes :=
    Nat.le_trans hr_le (Nat.le_mul_of_pos_right _ p.hResPos)
  omega

/--
**定理 3（安全性条件の維持）**:
初期正常細胞数が `minHealthy + n * p.toxicity` 以上であれば、
`n` ステップの併用療法後も正常細胞は安全下限 `minHealthy` 以上を保つ。
-/
theorem combination_safe_under_budget (p : TherapyParams) (n minHealthy : Nat) (s : TumorState)
    (hbudget : minHealthy + n * p.toxicity ≤ s.healthy) :
    isSafe minHealthy (runTherapy p .combination n s) := by
  unfold isSafe
  rw [combination_healthy_eq]
  omega

/-! ## 3. 実行例（`#eval`） -/

/-- 併用療法で完全寛解に到達する最小ステップ数を探索する -/
def stepsToRemission (p : TherapyParams) (s : TumorState) (limit : Nat := 100) : Option Nat :=
  let rec go (k : Nat) (cur : TumorState) : Option Nat :=
    if cur.sensitive == 0 && cur.resistant == 0 then some k
    else if k ≥ limit then none
    else go (k + 1) (step p .combination cur)
  go 0 s

def sampleParams : TherapyParams where
  killSens := 25
  killRes  := 10
  toxicity := 3
  hSensPos := by decide
  hResPos  := by decide

def initialState : TumorState :=
  { sensitive := 80, resistant := 30, healthy := 100 }

#eval stepsToRemission sampleParams initialState             -- 完全寛解までの最小ステップ数 (4)
#eval runTherapy sampleParams .combination 4 initialState    -- 併用療法 4 回後（寛解）
#eval runTherapy sampleParams .monotherapy 4 initialState    -- 単剤療法 4 回後（耐性細胞が残存）

end CancerTherapy
