Apache-2.0　Takeo Yamamoto
namespace MutantCellNormalization

abbrev StrandBits (n : Nat) := BitVec (2 * n)

/-- 二倍体細胞の状態 -/
structure CellState (n : Nat) where
  maternal : StrandBits n
  paternal : StrandBits n
  alive    : Bool := true
  deriving DecidableEq, Repr

/-- 正常参照配列（Wild-type） -/
structure ReferenceGenome (n : Nat) where
  maternalWild : StrandBits n
  paternalWild : StrandBits n
  deriving DecidableEq, Repr

/-- 修復ポリシーのマスク定義 -/
structure RepairMask (n : Nat) where
  /-- 正常化対象とする重要領域（ドライバー変異など） -/
  maternalTarget : StrandBits n
  paternalTarget : StrandBits n
  /-- 介入してはならない保護領域（中立多型や必須保存領域） -/
  maternalProtect : StrandBits n
  paternalProtect : StrandBits n
  /-- 対象マスクと保護マスクが重複しない不変条件 -/
  maternal_disjoint : (maternalTarget &&& maternalProtect) = 0# (2 * n)
  paternal_disjoint : (paternalTarget &&& paternalProtect) = 0# (2 * n)

/-- 対象マスク内のみ参照配列で上書きするビット演算 -/
def normalizeMasked {n : Nat} (current wild target : StrandBits n) : StrandBits n :=
  (current &&& (~~~target)) ||| (wild &&& target)

/-- 変異細胞の正常化遷移 -/
def normalizeMutantCell {n : Nat}
    (cell : CellState n) (ref : ReferenceGenome n) (mask : RepairMask n) : CellState n :=
  if cell.alive then
    { cell with
      maternal := normalizeMasked cell.maternal ref.maternalWild mask.maternalTarget
      paternal := normalizeMasked cell.paternal ref.paternalWild mask.paternalTarget }
  else
    cell

/-- 1. 正常化後、対象領域は参照配列（Wild-type）と完全に一致する -/
theorem target_matches_wild {n : Nat}
    (cell : CellState n) (ref : ReferenceGenome n) (mask : RepairMask n)
    (h_alive : cell.alive = true) :
    ((normalizeMutantCell cell ref mask).maternal &&& mask.maternalTarget) =
      (ref.maternalWild &&& mask.maternalTarget) := by
  unfold normalizeMutantCell normalizeMasked
  simp [h_alive]
  bv_decide

/-- 2. 保護領域（protectMask）は正常化処理によって1ビットも変化しない -/
theorem protect_region_invariant {n : Nat}
    (cell : CellState n) (ref : ReferenceGenome n) (mask : RepairMask n)
    (h_alive : cell.alive = true) :
    ((normalizeMutantCell cell ref mask).maternal &&& mask.maternalProtect) =
      (cell.maternal &&& mask.maternalProtect) := by
  unfold normalizeMutantCell normalizeMasked
  simp [h_alive]
  have h_disj := mask.maternal_disjoint
  bv_decide

/-- 3. 冪等性：一度正常化した細胞に同じ処理をもう一度かけても状態は変わらない -/
theorem normalize_idempotent {n : Nat}
    (cell : CellState n) (ref : ReferenceGenome n) (mask : RepairMask n) :
    normalizeMutantCell (normalizeMutantCell cell ref mask) ref mask =
      normalizeMutantCell cell ref mask := by
  cases h : cell.alive
  · simp [normalizeMutantCell, h]
  · simp [normalizeMutantCell, normalizeMasked, h]
    constructor <;> bv_decide

end MutantCellNormalization
