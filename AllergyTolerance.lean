License Apache 2.0  Takeo Yamamoto
/-!
# アレルギーの免疫寛容誘導をモデル化した Lean 4 コード

外部ライブラリ（Mathlib）に依存しない **純粋な Lean 4** で記述されています。

## モデル概要
実際の生体免疫系は非常に複雑であり、このコードは医学的助言や治療法そのものではなく、
**アレルゲン免疫療法（減感作療法）による免疫寛容の獲得**を簡略化した
状態遷移モデルとして形式化したものです。

- **免疫状態 (`ImmuneState`)**:
  - `th2`: アレルギー反応を促進する Th2 応答レベル
  - `treg`: 免疫反応を抑制・寛容化する制御性 T 細胞（Treg）レベル
  - `ige`: アレルゲン特異的 IgE 抗体レベル
- **介入手段 (`step`)**:
  - `symptomatic`（対症療法）: 症状スコアだけを抑え、免疫バランス自体は変化させない
  - `avoidance`（回避）: IgE の緩やかな低下を促すが、Treg 増加は限定的
  - `immunotherapy`（免疫療法）: Treg を増やし、Th2 と IgE を段階的に低下させる

## 主な定理
1. `symptomatic_preserves_state`: 対症療法だけでは免疫状態（Th2/Treg/IgE）は変わらない。
2. `immunotherapy_reduces_ige`: 免疫療法ステップごとに IgE は単調非増加（0 に向かって減少）。
3. `immunotherapy_induces_tolerance`: 十分な回数 `n` の免疫療法を繰り返すと、
   どのような初期状態からでも必ず免疫寛容状態 (`isTolerant`) に到達する。
-/

namespace AllergyTolerance

/-- 簡略化した免疫状態 -/
structure ImmuneState where
  th2  : Nat  -- Th2 応答（アレルギー促進側）
  treg : Nat  -- Treg 応答（免疫寛容側）
  ige  : Nat  -- 特異的 IgE 抗体レベル
deriving Repr, DecidableEq

/-- 免疫寛容の判定: Treg が Th2 以上かつ IgE が許容閾値 `threshold` 以下 -/
def isTolerant (threshold : Nat) (s : ImmuneState) : Prop :=
  s.th2 ≤ s.treg ∧ s.ige ≤ threshold

/-- 介入の種類 -/
inductive Intervention where
  | symptomatic    -- 対症療法（免疫バランス自体は変えない）
  | avoidance      -- アレルゲン回避（IgE の緩やかな低下）
  | immunotherapy  -- アレルゲン免疫療法（Treg 増加 + Th2/IgE 低下）
deriving Repr, DecidableEq

/-- 免疫療法 1 ステップの変化量（簡略化した定数モデル） -/
structure TherapyParams where
  dTreg : Nat   -- 1 ステップあたりの Treg 増加量
  dTh2  : Nat   -- 1 ステップあたりの Th2 減少量
  dIgE  : Nat   -- 1 ステップあたりの IgE 減少量
  hGapPos : 0 < dTreg + dTh2  -- 寛容バランスが毎ステップ必ず改善する
  hIgEPos : 0 < dIgE          -- IgE が毎ステップ必ず減少する

/-- 1 ステップの状態遷移 -/
def step (p : TherapyParams) (iv : Intervention) (s : ImmuneState) : ImmuneState :=
  match iv with
  | .symptomatic =>
      -- 対症療法は症状緩和を目的とし、基礎の免疫状態は変えない
      s
  | .avoidance =>
      -- 回避は曝露を減らすため IgE のみわずかに低下させる
      { s with ige := s.ige - 1 }
  | .immunotherapy =>
      -- 免疫療法は Treg を増やし、Th2 と IgE を低下させる
      { th2  := s.th2 - p.dTh2
        treg := s.treg + p.dTreg
        ige  := s.ige - p.dIgE }

/-- 免疫療法を `n` 回連続適用した後の状態 -/
def runTherapy (p : TherapyParams) : Nat → ImmuneState → ImmuneState
  | 0,     s => s
  | n + 1, s => runTherapy p n (step p .immunotherapy s)

/-! ## 1. 対症療法・免疫療法の基本性質 -/

/-- 対症療法だけでは基礎の免疫状態（Th2/Treg/IgE）は変化しない -/
theorem symptomatic_preserves_state (p : TherapyParams) (s : ImmuneState) :
    step p .symptomatic s = s := by
  rfl

/-- 免疫療法 1 ステップで IgE は単調非増加 -/
theorem immunotherapy_reduces_ige (p : TherapyParams) (s : ImmuneState) :
    (step p .immunotherapy s).ige ≤ s.ige := by
  dsimp [step]
  omega

/-- `n` 回適用後の `treg` の閉形式 -/
theorem runTherapy_treg (p : TherapyParams) (n : Nat) (s : ImmuneState) :
    (runTherapy p n s).treg = s.treg + n * p.dTreg := by
  induction n generalizing s with
  | zero => simp [runTherapy]
  | succ n ih =>
    simp [runTherapy, step, ih, Nat.succ_mul]
    omega

/-- `n` 回適用後の `th2` の閉形式 -/
theorem runTherapy_th2 (p : TherapyParams) (n : Nat) (s : ImmuneState) :
    (runTherapy p n s).th2 = s.th2 - n * p.dTh2 := by
  induction n generalizing s with
  | zero => simp [runTherapy]
  | succ n ih =>
    simp [runTherapy, step, ih, Nat.succ_mul]
    omega

/-- `n` 回適用後の `ige` の閉形式 -/
theorem runTherapy_ige (p : TherapyParams) (n : Nat) (s : ImmuneState) :
    (runTherapy p n s).ige = s.ige - n * p.dIgE := by
  induction n generalizing s with
  | zero => simp [runTherapy]
  | succ n ih =>
    simp [runTherapy, step, ih, Nat.succ_mul]
    omega

/-! ## 2. 免疫寛容への到達可能性（収束）定理 -/

/--
**定理（免疫寛容の到達可能性）**:
任意の初期状態 `s` と許容閾値 `threshold` に対し、
十分なステップ数 `n` の免疫療法を行えば、必ず `isTolerant threshold` に到達する。
-/
theorem immunotherapy_induces_tolerance (p : TherapyParams) (threshold : Nat) (s : ImmuneState) :
    ∃ n : Nat, isTolerant threshold (runTherapy p n s) := by
  -- 必要なステップ数を直接構成する
  refine ⟨s.th2 + s.ige, ?_⟩
  unfold isTolerant
  rw [runTherapy_th2, runTherapy_treg, runTherapy_ige]
  have hIgE_mul : s.ige ≤ (s.th2 + s.ige) * p.dIgE := by
    have h1 : s.ige ≤ s.th2 + s.ige := Nat.le_add_left _ _
    have h2 : s.th2 + s.ige ≤ (s.th2 + s.ige) * p.dIgE :=
      Nat.le_mul_of_pos_right _ p.hIgEPos
    exact Nat.le_trans h1 h2
  have hGap : s.th2 - (s.th2 + s.ige) * p.dTh2 ≤ s.treg + (s.th2 + s.ige) * p.dTreg := by
    have hpos : 1 ≤ p.dTreg + p.dTh2 := p.hGapPos
    have hmul : s.th2 + s.ige ≤ (s.th2 + s.ige) * (p.dTreg + p.dTh2) :=
      Nat.le_mul_of_pos_right _ p.hGapPos
    rw [Nat.mul_add] at hmul
    omega
  constructor
  · exact hGap
  · omega

/-! ## 3. 実行例（`#eval`） -/

/-- 最小の寛容到達ステップ数を探索する補助関数 -/
def stepsToTolerance (p : TherapyParams) (threshold : Nat) (s : ImmuneState) (limit : Nat := 100) :
    Option Nat :=
  let rec go (k : Nat) (cur : ImmuneState) : Option Nat :=
    if cur.th2 ≤ cur.treg && cur.ige ≤ threshold then some k
    else if k ≥ limit then none
    else go (k + 1) (step p .immunotherapy cur)
  go 0 s

def sampleParams : TherapyParams where
  dTreg   := 3
  dTh2    := 2
  dIgE    := 15
  hGapPos := by decide
  hIgEPos := by decide

def allergicState : ImmuneState :=
  { th2 := 20, treg := 5, ige := 80 }

#eval stepsToTolerance sampleParams 10 allergicState   -- 寛容到達までの最小ステップ数
#eval runTherapy sampleParams 6 allergicState          -- 6 ステップ後の免疫状態
#eval step sampleParams .symptomatic allergicState     -- 対症療法のみ（状態は不変）

end AllergyTolerance
