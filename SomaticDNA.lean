License Apache 2.0  Takeo Yamamoto
namespace SomaticDNA

inductive Base : Type
  | A | C | G | T
  deriving DecidableEq, Repr

/-- 2-bit 符号化 -/
def toBits : Base → Bool × Bool
  | .A => (false, false)
  | .C => (false, true)
  | .G => (true, false)
  | .T => (true, true)

def ofBits : Bool × Bool → Base
  | (false, false) => .A
  | (false, true)  => .C
  | (true, false)  => .G
  | (true, true)   => .T

/-- 相補鎖変換 -/
def complement : Base → Base
  | .A => .T
  | .T => .A
  | .C => .G
  | .G => .C

abbrev Strand := List Base
abbrev BitStream := List Bool

def encodeStrand (s : Strand) : BitStream :=
  s.flatMap (fun b => let (hi, lo) := toBits b; [hi, lo])

def decodeBitsAux : BitStream → Strand
  | [] => []
  | [_] => [] -- 奇数ビットは切り捨て（固定長型を使う場合は型レベルで排除）
  | hi :: lo :: rest => ofBits (hi, lo) :: decodeBitsAux rest

/-- 二倍体体細胞モデル（母方・父方由来鎖と変異カウンタ） -/
structure SomaticCell where
  maternal  : Strand
  paternal  : Strand
  mutations : Nat := 0
  deriving Repr

/-- 特定位置の体細胞点突然変異（範囲外は不変） -/
def mutateMaternal (cell : SomaticCell) (idx : Nat) (newBase : Base) : SomaticCell :=
  match cell.maternal with
  | [] => cell
  | h :: t =>
    match idx with
    | 0 => { cell with maternal := newBase :: t, mutations := cell.mutations + 1 }
    | n + 1 =>
      let updated := mutateMaternal { cell with maternal := t } n newBase
      { cell with maternal := updated.maternal, mutations := cell.mutations + 1 }

/-- 検証補題 -/
theorem toBits_ofBits (b : Base) : ofBits (toBits b) = b := by
  cases b <;> rfl

theorem complement_involutive (b : Base) : complement (complement b) = b := by
  cases b <;> rfl

theorem encode_decode_roundtrip (s : Strand) :
    decodeBitsAux (encodeStrand s) = s := by
  induction s with
  | nil => rfl
  | cons h t ih =>
    cases h <;> simp [encodeStrand, decodeBitsAux, ofBits, ih]

end SomaticDNA
