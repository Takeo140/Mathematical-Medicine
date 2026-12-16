License Apache-2.0  Takeo Yamamoto
namespace BioBitTranscription

/-- 2-bit nucleotide code:
    0b00 = A, 0b01 = T (DNA) / U (RNA), 0b10 = G, 0b11 = C -/
abbrev Nuc2 := BitVec 2

def codeA : Nuc2 := 0b00#2
def codeT : Nuc2 := 0b01#2
def codeU : Nuc2 := 0b01#2
def codeG : Nuc2 := 0b10#2
def codeC : Nuc2 := 0b11#2

/-- 6-bit codon word: bits [5:4] = b1, bits [3:2] = b2, bits [1:0] = b3. -/
abbrev Codon6 := BitVec 6

def packCodon6 (b1 b2 b3 : Nuc2) : Codon6 :=
  (b1.zeroExtend 6 <<< 4) ||| (b2.zeroExtend 6 <<< 2) ||| b3.zeroExtend 6

def unpackCodon6 (c : Codon6) : Nuc2 × Nuc2 × Nuc2 :=
  ((c >>> 4).truncate 2, (c >>> 2).truncate 2, c.truncate 2)

theorem pack_unpack_codon6 (b1 b2 b3 : Nuc2) :
    unpackCodon6 (packCodon6 b1 b2 b3) = (b1, b2, b3) := by
  bv_decide

/-- DNA-to-RNA transcription on a 6-bit codon word.
    With T = 0b01 and U = 0b01, transcription preserves the 6-bit pattern. -/
def transcribeCodon6 (dnaCodon : Codon6) : Codon6 :=
  dnaCodon &&& 0b111111#6

theorem transcribeCodon6_id (c : Codon6) :
    transcribeCodon6 c = c := by
  bv_decide

/-- Transcribes a stream (list) of 6-bit DNA codons into 6-bit RNA codons. -/
def transcribeStream6 (dnaStream : List Codon6) : List Codon6 :=
  dnaStream.map transcribeCodon6

theorem transcribeStream6_eq (s : List Codon6) :
    transcribeStream6 s = s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [transcribeStream6, transcribeCodon6_id, ih]

/-- Stop codon 6-bit codes (corresponding to TAA/UAA, TAG/UAG, TGA/UGA):
    A=00, T/U=01, G=10 ->
    UAA = 01_00_00 = 0b010000 (16)
    UAG = 01_00_10 = 0b010010 (18)
    UGA = 01_10_00 = 0b011000 (24) -/
def stopUAA : Codon6 := packCodon6 codeU codeA codeA
def stopUAG : Codon6 := packCodon6 codeU codeA codeG
def stopUGA : Codon6 := packCodon6 codeU codeG codeA

/-- Bitwise stop-codon predicate on a 6-bit RNA/DNA codon. -/
def isStopCodon6 (c : Codon6) : Bool :=
  (c == stopUAA) || (c == stopUAG) || (c == stopUGA)

theorem isStopCodon6_UAA : isStopCodon6 stopUAA = true := by decide
theorem isStopCodon6_UAG : isStopCodon6 stopUAG = true := by decide
theorem isStopCodon6_UGA : isStopCodon6 stopUGA = true := by decide

/-- Start codon (ATG/AUG): A=00, U=01, G=10 -> 0b000110 (6). -/
def startAUG : Codon6 := packCodon6 codeA codeU codeG

theorem startAUG_not_stop : isStopCodon6 startAUG = false := by decide

/-- Reads a 6-bit codon stream up to the first stop codon.
    Returns `(readCodonsBeforeStop, terminatedByStop)`. -/
def readUntilStop6 : List Codon6 → List Codon6 × Bool
  | [] => ([], false)
  | c :: rest =>
      if isStopCodon6 c then
        ([], true)
      else
        let (acc, stopped) := readUntilStop6 rest
        (c :: acc, stopped)

theorem readUntilStop6_head_stop (rest : List Codon6) :
    readUntilStop6 (stopUAA :: rest) = ([], true) := by
  simp [readUntilStop6, isStopCodon6_UAA]

theorem readUntilStop6_start_then_stop :
    readUntilStop6 [startAUG, stopUGA, startAUG] = ([startAUG], true) := by
  decide

/-- Bitwise GC base counter on a 6-bit codon:
    G = 0b10 (bit1 = 1, bit0 = 0), C = 0b11 (bit1 = 1, bit0 = 1).
    Notice both G and C have their upper bit (bit 1) equal to 1! -/
def nucIsGC (n : Nuc2) : Bool :=
  (n &&& 0b10#2) == 0b10#2

theorem nucIsGC_A : nucIsGC codeA = false := by decide
theorem nucIsGC_T : nucIsGC codeT = false := by decide
theorem nucIsGC_G : nucIsGC codeG = true := by decide
theorem nucIsGC_C : nucIsGC codeC = true := by decide

def gcCountCodon6 (c : Codon6) : Nat :=
  let (b1, b2, b3) := unpackCodon6 c
  (if nucIsGC b1 then 1 else 0) +
  (if nucIsGC b2 then 1 else 0) +
  (if nucIsGC b3 then 1 else 0)

theorem gcCountCodon6_le_three (c : Codon6) : gcCountCodon6 c ≤ 3 := by
  unfold gcCountCodon6
  rcases h : unpackCodon6 c with ⟨b1, b2, b3⟩
  cases h1 : nucIsGC b1 <;> cases h2 : nucIsGC b2 <;> cases h3 : nucIsGC b3 <;> simp

end BioBitTranscription
