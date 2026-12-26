Apache-2.0 Takeo Yamamoto
namespace SomaticFallbackSpec

abbrev StrandBits (n : Nat) := BitVec (2 * n)

structure CellState (n : Nat) where
  maternal : StrandBits n
  paternal : StrandBits n
  alive    : Bool := true
  deriving DecidableEq, Repr

structure ReferenceGenome (n : Nat) where
  maternalWild : StrandBits n
  paternalWild : StrandBits n
  deriving DecidableEq, Repr

/-- ビット列中の 1 の個数（popcount） -/
def popcount {w : Nat} (bv : BitVec w) : Nat :=
  (List.range w).foldl (fun acc i => if bv.getLsbD i then acc + 1 else acc) 0

/-- 2本の鎖のハミング距離（不一致ビット数） -/
def hammingDistance {n : Nat} (a b : StrandBits n) : Nat :=
  popcount (a ^^^ b)

/-- 細胞全体の参照配列に対する総不一致ビット数 -/
def totalMismatch {n : Nat} (cell : CellState n) (ref : ReferenceGenome n) : Nat :=
  hammingDistance cell.maternal ref.maternalWild +
  hammingDistance cell.paternal ref.paternalWild

/-- マスク内のみ参照配列で上書きする -/
def normalizeMasked {n : Nat} (current wild mask : StrandBits n) : StrandBits n :=
  (current &&& (~~~mask)) ||| (wild &&& mask)

/-- 正常化＋残余不一致ビット数によるアポトーシス・フォールバック -/
def normalizeWithFallback {n : Nat}
    (cell : CellState n) (ref : ReferenceGenome n)
    (mMask pMask : StrandBits n) (maxResidual : Nat) : CellState n :=
  if !cell.alive then
    cell
  else
    let candidate : CellState n := {
      cell with
      maternal := normalizeMasked cell.maternal ref.maternalWild mMask
      paternal := normalizeMasked cell.paternal ref.paternalWild pMask
    }
    if totalMismatch candidate ref <= maxResidual then
      candidate
    else
      { candidate with alive := false }

/-- 安全性不変条件：遷移後に生存している細胞は、必ず残余不一致が閾値以下である -/
theorem alive_implies_low_residual {n : Nat}
    (cell : CellState n) (ref : ReferenceGenome n)
    (mMask pMask : StrandBits n) (maxResidual : Nat)
    (h_was_alive : cell.alive = true)
    (h_still_alive :
      (normalizeWithFallback cell ref mMask pMask maxResidual).alive = true) :
    totalMismatch (normalizeWithFallback cell ref mMask pMask maxResidual) ref <= maxResidual := by
  unfold normalizeWithFallback at h_still_alive ⊢
  simp [h_was_alive] at h_still_alive ⊢
  split at h_still_alive
  · rename_i h_le
    simp [h_le]
  · contradiction

/-- 閾値を超えた場合は確実にアポトーシス状態（alive = false）になる -/
theorem high_residual_triggers_apoptosis {n : Nat}
    (cell : CellState n) (ref : ReferenceGenome n)
    (mMask pMask : StrandBits n) (maxResidual : Nat)
    (h_alive : cell.alive = true)
    (h_high :
      let candidate : CellState n := {
        cell with
        maternal := normalizeMasked cell.maternal ref.maternalWild mMask
        paternal := normalizeMasked cell.paternal ref.paternalWild pMask
      }
      totalMismatch candidate ref > maxResidual) :
    (normalizeWithFallback cell ref mMask pMask maxResidual).alive = false := by
  unfold normalizeWithFallback
  simp [h_alive]
  split
  · rename_i h_le
    omega
  · rfl

end SomaticFallbackSpec
