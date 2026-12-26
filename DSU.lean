Apache-2.0  Takeo Yamamoto
namespace DigitalSomaticUnified

abbrev Bits (w : Nat) := BitVec w
abbrev Base2 := BitVec 2

/-- 2-bit 塩基定数 -/
def baseA : Base2 := 0b00#2
def baseC : Base2 := 0b01#2
def baseG : Base2 := 0b10#2
def baseT : Base2 := 0b11#2

/-- 相補塩基（2-bit 反転） -/
def complementBase (b : Base2) : Base2 := ~~~b

/-- 固定幅 BitVec 版：対象ビットのみ参照へ置換 -/
def normalizeBits {w : Nat} (current wild target : Bits w) : Bits w :=
  (current &&& (~~~target)) ||| (wild &&& target)

/-- 固定幅 BitVec 版：排他ガード＋残余不一致閾値フォールバック -/
def stepBits {w : Nat}
    (current wild target protect : Bits w)
    (mismatchFn : Bits w → Bits w → Nat)
    (maxMismatch : Nat) : Bits w :=
  if (target &&& protect) == 0#w then
    let candidate := normalizeBits current wild target
    if mismatchFn candidate wild <= maxMismatch then candidate else 0#w
  else
    current

/-- 64-bit チャンク配列による二倍体デジタル表現 -/
structure DiploidChunks where
  maternal : Array UInt64
  paternal : Array UInt64
  deriving DecidableEq, Repr

/-- チャンク配列の要素ごとマスク置換（長さ不一致時は安全に短い方へ合わせる） -/
def normalizeChunkArray (current wild target : Array UInt64) : Array UInt64 :=
  let len := min current.size (min wild.size target.size)
  Array.ofFn fun i : Fin len =>
    let cur := current[i.val]!
    let wld := wild[i.val]!
    let tgt := target[i.val]!
    (cur &&& (~~~tgt)) ||| (wld &&& tgt)

/-- 2配列の排他チェック -/
def chunksDisjoint (a b : Array UInt64) : Bool :=
  let len := min a.size b.size
  (List.range len).all fun i =>
    ((a[i]! &&& b[i]!) == (0 : UInt64))

/-- 2配列の XOR 一致ビット数（簡易カウント・検証用） -/
def xorMismatchChunks (a b : Array UInt64) : Nat :=
  let len := min a.size b.size
  let diffCount := (List.range len).foldl (fun acc i =>
    let x := a[i]! ^^^ b[i]!
    let ones := (List.range 64).foldl (fun c bit =>
      if ((x >>> bit.toUInt64) &&& 1) == 1 then c + 1 else c) 0
    acc + ones) 0
  let sizePenalty := (max a.size b.size - len) * 64
  diffCount + sizePenalty

/-- 二倍体チャンク統合ステップ（母方・父方それぞれに排他ガード＋残余閾値判定） -/
def stepDiploidChunks
    (cell wild target protect : DiploidChunks)
    (maxMismatchTotal : Nat) : DiploidChunks :=
  let mOk := chunksDisjoint target.maternal protect.maternal
  let pOk := chunksDisjoint target.paternal protect.paternal
  if mOk && pOk then
    let mCand := normalizeChunkArray cell.maternal wild.maternal target.maternal
    let pCand := normalizeChunkArray cell.paternal wild.paternal target.paternal
    let totalMismatch :=
      xorMismatchChunks mCand wild.maternal +
      xorMismatchChunks pCand wild.paternal
    if totalMismatch <= maxMismatchTotal then
      { maternal := mCand, paternal := pCand }
    else
      { maternal := Array.replicate mCand.size 0,
        paternal := Array.replicate pCand.size 0 }
  else
    cell

/-- 固定幅 BitVec 側の基本補題：対象領域は参照と一致 -/
theorem normalizeBits_target_eq {w : Nat} (current wild target : Bits w) :
    ((normalizeBits current wild target) &&& target) = (wild &&& target) := by
  unfold normalizeBits
  bv_decide

/-- 固定幅 BitVec 側の基本補題：排他条件のもとで保護領域は不変 -/
theorem normalizeBits_protect_inv {w : Nat} (current wild target protect : Bits w)
    (h_disj : (target &&& protect) = 0#w) :
    ((normalizeBits current wild target) &&& protect) = (current &&& protect) := by
  unfold normalizeBits
  bv_decide

/-- 固定幅 BitVec 側の基本補題：冪等性 -/
theorem normalizeBits_idem {w : Nat} (current wild target : Bits w) :
    normalizeBits (normalizeBits current wild target) wild target =
      normalizeBits current wild target := by
  unfold normalizeBits
  bv_decide

end DigitalSomaticUnified
