License Apache-2.0  Takeo Yamamoto
namespace HematopoieticBitSpec

abbrev LineageBits := BitVec 3
abbrev CellWord    := BitVec 64
abbrev StrandBits (n : Nat) := BitVec (2 * n)

def linHSC       : LineageBits := 0b000#3
def linMPP       : LineageBits := 0b001#3
def linCMP       : LineageBits := 0b010#3
def linCLP       : LineageBits := 0b011#3
def linErythroid : LineageBits := 0b100#3
def linMyeloid   : LineageBits := 0b101#3
def linLymphoid  : LineageBits := 0b110#3

/-- フィールド抽出 -/
def getLineage (w : CellWord) : LineageBits :=
  (w &&& 0x7#64).truncate 3

def isAliveBit (w : CellWord) : BitVec 1 :=
  (w >>> 3) &&& 0x1#64

def getBurden (w : CellWord) : BitVec 16 :=
  ((w >>> 4) &&& 0xFFFF#64).truncate 16

def getGen (w : CellWord) : BitVec 16 :=
  ((w >>> 20) &&& 0xFFFF#64).truncate 16

/-- フィールド書込（マスク置換） -/
def setLineage (w : CellWord) (l : LineageBits) : CellWord :=
  (w &&& (~~~0x7#64)) ||| l.zeroExtend 64

def setAlive (w : CellWord) (alive : Bool) : CellWord :=
  let bit : CellWord := if alive then (1#64 <<< 3) else 0#64
  (w &&& (~~~(1#64 <<< 3))) ||| bit

def setBurden (w : CellWord) (b : BitVec 16) : CellWord :=
  (w &&& (~~~(0xFFFF#64 <<< 4))) ||| (b.zeroExtend 64 <<< 4)

def setGen (w : CellWord) (g : BitVec 16) : CellWord :=
  (w &&& (~~~(0xFFFF#64 <<< 20))) ||| (g.zeroExtend 64 <<< 20)

/-- 許可される分化エッジ（ビット判定） -/
def validDiffBits (src dst : LineageBits) : Bool :=
  (src == linHSC       && dst == linMPP)       ||
  (src == linMPP       && (dst == linCMP || dst == linCLP)) ||
  (src == linCMP       && (dst == linErythroid || dst == linMyeloid)) ||
  (src == linCLP       && dst == linLymphoid)

/-- 自己複製可否（HSC / MPP のみ） -/
def canSelfRenewBits (l : LineageBits) : Bool :=
  l == linHSC || l == linMPP

/-- 1ステップ遷移（opcode: 0=自己複製, 1=分化, 2=変異加算, 3=除去） -/
def stepHematopoieticWord (w : CellWord) (op : BitVec 2) (arg : BitVec 16) (maxBurden : BitVec 16) :
    CellWord :=
  if isAliveBit w == 0#1 then
    w
  else if op == 0b11#2 then
    setAlive w false
  else if op == 0b00#2 then
    let l := getLineage w
    if canSelfRenewBits l then
      setGen w (getGen w + 1#16)
    else
      w
  else if op == 0b01#2 then
    let src := getLineage w
    let dst := arg.truncate 3
    if validDiffBits src dst then
      setGen (setLineage w dst) (getGen w + 1#16)
    else
      w
  else
    let nextB := getBurden w + arg
    let w' := setBurden w nextB
    if nextB > maxBurden then setAlive w' false else w'

/-- ゲノム鎖＋制御ワードを束ねたデジタル造血細胞 -/
structure HematopoieticBitCell (n : Nat) where
  metaWord : CellWord
  maternal : StrandBits n
  paternal : StrandBits n
  deriving DecidableEq, Repr

/-- 除去（alive=0）は吸収状態 -/
theorem alive_bit_zero_absorbing (w : CellWord) (op : BitVec 2) (arg maxB : BitVec 16)
    (h_dead : isAliveBit w = 0#1) :
    stepHematopoieticWord w op arg maxB = w := by
  simp [stepHematopoieticWord, h_dead]

/-- 系統ビットの書込は下位3bitを保持する -/
theorem setLineage_getLineage (w : CellWord) (l : LineageBits) :
    getLineage (setLineage w l) = l := by
  unfold getLineage setLineage
  bv_decide

end HematopoieticBitSpec
