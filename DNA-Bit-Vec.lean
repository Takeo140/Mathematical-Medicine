License Apache-2.0  Takeo Yamamoto
namespace SomaticDNABitVec

abbrev BaseBits := BitVec 2
abbrev StrandBits (n : Nat) := BitVec (2 * n)

def baseA : BaseBits := 0b00#2
def baseC : BaseBits := 0b01#2
def baseG : BaseBits := 0b10#2
def baseT : BaseBits := 0b11#2

/-- 相補塩基（2-bit 反転） -/
def complementBase (b : BaseBits) : BaseBits :=
  ~~~b

/-- i 番目の塩基（0 <= i < n）を 2-bit ワードとして抽出 -/
def getBase {n : Nat} (s : StrandBits n) (i : Fin n) : BaseBits :=
  BitVec.extractLsb 2 (2 * i.val) s

/-- i 番目の塩基を 2-bit マスク演算で置換 -/
def setBase {n : Nat} (s : StrandBits n) (i : Fin n) (b : BaseBits) : StrandBits n :=
  let shift := 2 * i.val
  let mask : StrandBits n := (BitVec.allOnes 2).zeroExtend (2 * n) <<< shift
  let cleared := s &&& (~~~mask)
  cleared ||| (b.zeroExtend (2 * n) <<< shift)

/-- 鎖全体の相補鎖（全ビット反転） -/
def complementStrand {n : Nat} (s : StrandBits n) : StrandBits n :=
  ~~~s

/-- 二倍体体細胞（長さ n 塩基 = 2*n bit × 2 鎖） -/
structure SomaticCellBits (n : Nat) where
  maternal  : StrandBits n
  paternal  : StrandBits n
  mutations : Nat := 0
  deriving DecidableEq, Repr

/-- 母方鎖の i 番目を変異させる -/
def mutateMaternal {n : Nat} (cell : SomaticCellBits n) (i : Fin n) (newBase : BaseBits) :
    SomaticCellBits n :=
  { cell with
    maternal  := setBase cell.maternal i newBase
    mutations := cell.mutations + 1 }

/-- 2-bit 補完の対合性 -/
theorem complementBase_involutive (b : BaseBits) :
    complementBase (complementBase b) = b := by
  bv_decide

/-- 鎖の相補変換の対合性 -/
theorem complementStrand_involutive {n : Nat} (s : StrandBits n) :
    complementStrand (complementStrand s) = s := by
  bv_decide

/-- 変異によるカウンタ単調増加 -/
theorem mutateMaternal_inc {n : Nat} (cell : SomaticCellBits n) (i : Fin n) (b : BaseBits) :
    (mutateMaternal cell i b).mutations = cell.mutations + 1 := by
  rfl

end SomaticDNABitVec
