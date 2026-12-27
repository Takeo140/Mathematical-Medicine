License Apache-2.0  Takeo Yamamoto
namespace HematopoieticModel

inductive Lineage : Type
  | hsc        -- 造血幹細胞
  | mpp        -- 多能性前駆細胞
  | cmp        -- 共通骨髄系前駆細胞
  | clp        -- 共通リンパ系前駆細胞
  | erythroid  -- 赤血球系
  | myeloid    -- 骨髄球系
  | lymphoid   -- リンパ球系
  deriving DecidableEq, Repr

structure HematopoieticCell where
  lineage        : Lineage
  mutationBurden : Nat      -- 蓄積変異スコア（離散指標）
  generation     : Nat      -- 分裂世代数
  alive          : Bool := true
  deriving DecidableEq, Repr

inductive StemAction
  | selfRenew
  | differentiate (target : Lineage)
  | mutate (delta : Nat)
  | apoptose
  deriving DecidableEq, Repr

/-- 許可される分化遷移（DAG の辺） -/
def validDifferentiation : Lineage → Lineage → Bool
  | .hsc, .mpp       => true
  | .mpp, .cmp       => true
  | .mpp, .clp       => true
  | .cmp, .erythroid => true
  | .cmp, .myeloid   => true
  | .clp, .lymphoid  => true
  | _, _             => false

/-- 造血細胞の 1 ステップ遷移 -/
def stepCell (c : HematopoieticCell) (maxBurden : Nat) : StemAction → HematopoieticCell
  | .apoptose =>
    { c with alive := false }
  | .mutate delta =>
    if !c.alive then c
    else
      let nextBurden := c.mutationBurden + delta
      if nextBurden > maxBurden then
        { c with mutationBurden := nextBurden, alive := false }
      else
        { c with mutationBurden := nextBurden }
  | .selfRenew =>
    if !c.alive then c
    else if c.lineage == .hsc || c.lineage == .mpp then
      { c with generation := c.generation + 1 }
    else
      c -- 前駆・成熟系統は自己複製しない（仕様上のガード）
  | .differentiate target =>
    if !c.alive then c
    else if validDifferentiation c.lineage target then
      { c with lineage := target, generation := c.generation + 1 }
    else
      c

/-- 成熟血球系（赤血球・骨髄球・リンパ球）は自己複製で世代を進めない -/
theorem mature_no_self_renew (c : HematopoieticCell) (maxBurden : Nat)
    (h_alive : c.alive = true)
    (h_mat : c.lineage = .erythroid ∨ c.lineage = .myeloid ∨ c.lineage = .lymphoid) :
    (stepCell c maxBurden .selfRenew).generation = c.generation := by
  cases h_mat with
  | inl h => simp [stepCell, h_alive, h]
  | inr h =>
    cases h with
    | inl h2 => simp [stepCell, h_alive, h2]
    | inr h3 => simp [stepCell, h_alive, h3]

/-- 不正な分化エッジは状態を変化させない -/
theorem invalid_diff_noop (c : HematopoieticCell) (maxBurden : Nat) (target : Lineage)
    (h_alive : c.alive = true)
    (h_invalid : validDifferentiation c.lineage target = false) :
    stepCell c maxBurden (.differentiate target) = c := by
  simp [stepCell, h_alive, h_invalid]

/-- 変異負荷が上限を超えるとアポトーシス状態（alive = false）へ遷移する -/
theorem burden_exceeded_apoptosis (c : HematopoieticCell) (maxBurden delta : Nat)
    (h_alive : c.alive = true)
    (h_over : c.mutationBurden + delta > maxBurden) :
    (stepCell c maxBurden (.mutate delta)).alive = false := by
  simp [stepCell, h_alive, h_over]

end HematopoieticModel
