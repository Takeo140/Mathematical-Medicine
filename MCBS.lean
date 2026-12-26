Apache-2.0  Takeo Yamamoto
namespace MutantCellBitSpec

abbrev Bits (w : Nat) := BitVec w

/-- 1. 排他チェック（対象bitと保護bitの重なりが 0 か） -/
def isDisjoint {w : Nat} (target protect : Bits w) : Bool :=
  (target &&& protect) == 0#w

/-- 2. デジタルbit正常化：対象bitのみ参照bitへ置換し、それ以外は保持 -/
def normalizeBits {w : Nat} (current wild target : Bits w) : Bits w :=
  (current &&& (~~~target)) ||| (wild &&& target)

/-- 3. 保護bitを壊さないガード付き正常化（重なりがあれば不変） -/
def normalizeGuarded {w : Nat} (current wild target protect : Bits w) : Bits w :=
  if isDisjoint target protect then
    normalizeBits current wild target
  else
    current

/-- 4. 残余不一致bit数（XOR の立っているbit数） -/
def mismatchBits {w : Nat} (a b : Bits w) : Nat :=
  (List.range w).foldl (fun acc i => if (a ^^^ b).getLsbD i then acc + 1 else acc) 0

/-- 5. 閾値超えで全bitクリア（＝不活性化/除去を表すセンチネル 0#w へ遷移） -/
def normalizeOrZero {w : Nat}
    (current wild target protect : Bits w) (maxMismatch : Nat) : Bits w :=
  let next := normalizeGuarded current wild target protect
  if mismatchBits next wild <= maxMismatch then next else 0#w

/-- 対象bitは参照bitと一致する（ガード通過時） -/
theorem target_eq_wild {w : Nat} (current wild target : Bits w) :
    ((normalizeBits current wild target) &&& target) = (wild &&& target) := by
  unfold normalizeBits
  bv_decide

/-- 保護bitは変化しない -/
theorem protect_unchanged {w : Nat} (current wild target protect : Bits w)
    (h_disj : (target &&& protect) = 0#w) :
    ((normalizeBits current wild target) &&& protect) = (current &&& protect) := by
  unfold normalizeBits
  bv_decide

/-- 冪等性 -/
theorem normalizeBits_idempotent {w : Nat} (current wild target : Bits w) :
    normalizeBits (normalizeBits current wild target) wild target =
      normalizeBits current wild target := by
  unfold normalizeBits
  bv_decide

end MutantCellBitSpec
