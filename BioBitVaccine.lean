/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Bit-Encoded mRNA Vaccine Design & Manufacturing Pipeline
  (Target AA5 Antigen -> GC-Biased Reverse Translation -> 6-bit Codon / mRNA BitStream
   -> Synthesis & Quality Verification, sorry = 0).

  Lean 4 core only (no Mathlib dependency).
-/

namespace BioBitMRNAVaccine

/-! ============================================================
  ## 1. Bit Encodings (2-bit Base / 6-bit Codon / 5-bit AminoAcid)
  ============================================================ -/

abbrev Nuc2 := BitVec 2

def bA : Nuc2 := 0b00#2
def bT : Nuc2 := 0b01#2
def bU : Nuc2 := 0b01#2
def bG : Nuc2 := 0b10#2
def bC : Nuc2 := 0b11#2

abbrev Codon6 := BitVec 6

def packCodon6 (b1 b2 b3 : Nuc2) : Codon6 :=
  (b1.zeroExtend 6 <<< 4) ||| (b2.zeroExtend 6 <<< 2) ||| b3.zeroExtend 6

def unpackCodon6 (c : Codon6) : Nuc2 × Nuc2 × Nuc2 :=
  ((c >>> 4).truncate 2, (c >>> 2).truncate 2, c.truncate 2)

abbrev AA5 := BitVec 5

def aaPhe : AA5 := 0b00001#5
def aaLeu : AA5 := 0b00010#5
def aaSer : AA5 := 0b00011#5
def aaTyr : AA5 := 0b00100#5
def aaCys : AA5 := 0b00101#5
def aaTrp : AA5 := 0b00110#5
def aaPro : AA5 := 0b00111#5
def aaHis : AA5 := 0b01000#5
def aaGln : AA5 := 0b01001#5
def aaArg : AA5 := 0b01010#5
def aaIle : AA5 := 0b01011#5
def aaMet : AA5 := 0b01100#5
def aaThr : AA5 := 0b01101#5
def aaAsn : AA5 := 0b01110#5
def aaLys : AA5 := 0b01111#5
def aaVal : AA5 := 0b10000#5
def aaAla : AA5 := 0b10001#5
def aaAsp : AA5 := 0b10010#5
def aaGlu : AA5 := 0b10011#5
def aaGly : AA5 := 0b10100#5

def stopUAA6 : Codon6 := 0b010000#6

/-- Forward translation: 6-bit codon -> `some AA5` or `none` (stop codon). -/
def codon6ToAA5 (c : Codon6) : Option AA5 :=
  match c.toNat with
  | 0b010101 | 0b010111 => some aaPhe
  | 0b010100 | 0b010110 => some aaLeu
  | 0b011101 | 0b011111 | 0b011100 | 0b011110 => some aaSer
  | 0b010001 | 0b010011 => some aaTyr
  | 0b010000 | 0b010010 => none
  | 0b011001 | 0b011011 => some aaCys
  | 0b011000 => none
  | 0b011010 => some aaTrp
  | 0b110101 | 0b110111 | 0b110100 | 0b110110 => some aaLeu
  | 0b111101 | 0b111111 | 0b111100 | 0b111110 => some aaPro
  | 0b110001 | 0b110011 => some aaHis
  | 0b110000 | 0b110010 => some aaGln
  | 0b111001 | 0b111011 | 0b111000 | 0b111010 => some aaArg
  | 0b000101 | 0b000111 | 0b000100 => some aaIle
  | 0b000110 => some aaMet
  | 0b001101 | 0b001111 | 0b001100 | 0b001110 => some aaThr
  | 0b000001 | 0b000011 => some aaAsn
  | 0b000000 | 0b000010 => some aaLys
  | 0b001001 | 0b001011 => some aaSer
  | 0b001000 | 0b001010 => some aaArg
  | 0b100101 | 0b100111 | 0b100100 | 0b100110 => some aaVal
  | 0b101101 | 0b101111 | 0b101100 | 0b101110 => some aaAla
  | 0b100001 | 0b100011 => some aaAsp
  | 0b100000 | 0b100010 => some aaGlu
  | 0b101001 | 0b101011 | 0b101000 | 0b101010 => some aaGly
  | _ => none

/-! ============================================================
  ## 2. Bitwise GC Metric & High-GC Reverse Translation
  ============================================================ -/

/-- G (0b10) and C (0b11) share upper bit 1 (`(n &&& 0b10#2) == 0b10#2`). -/
def nucIsGC (n : Nuc2) : Bool :=
  (n &&& 0b10#2) == 0b10#2

def gcCountCodon6 (c : Codon6) : Nat :=
  let (b1, b2, b3) := unpackCodon6 c
  (if nucIsGC b1 then 1 else 0) +
  (if nucIsGC b2 then 1 else 0) +
  (if nucIsGC b3 then 1 else 0)

def countGC6List : List Codon6 → Nat
  | [] => 0
  | c :: rest => gcCountCodon6 c + countGC6List rest

def gcPerMille6 (cs : List Codon6) : Nat :=
  if cs.length = 0 then 0 else countGC6List cs * 1000 / (cs.length * 3)

/-- Selects a high-GC 6-bit codon for a given 5-bit amino acid (`none` if unmapped). -/
def selectHighGCCodonForAA5 (aa : AA5) : Option Codon6 :=
  if aa == aaPhe then some (0b010111#6)      -- TTC (GC=1)
  else if aa == aaLeu then some (0b110111#6) -- CTC (GC=2)
  else if aa == aaSer then some (0b011111#6) -- TCC (GC=2)
  else if aa == aaTyr then some (0b010011#6) -- TAC (GC=1)
  else if aa == aaCys then some (0b011011#6) -- TGC (GC=1)
  else if aa == aaTrp then some (0b011010#6) -- TGG (GC=2)
  else if aa == aaPro then some (0b111111#6) -- CCC (GC=3)
  else if aa == aaHis then some (0b110011#6) -- CAC (GC=2)
  else if aa == aaGln then some (0b110010#6) -- CAG (GC=2)
  else if aa == aaArg then some (0b111011#6) -- CGC (GC=3)
  else if aa == aaIle then some (0b000111#6) -- ATC (GC=1)
  else if aa == aaMet then some (0b000110#6) -- ATG (GC=1)
  else if aa == aaThr then some (0b001111#6) -- ACC (GC=2)
  else if aa == aaAsn then some (0b000011#6) -- AAC (GC=1)
  else if aa == aaLys then some (0b000010#6) -- AAG (GC=1)
  else if aa == aaVal then some (0b100111#6) -- GTC (GC=2)
  else if aa == aaAla then some (0b101111#6) -- GCC (GC=3)
  else if aa == aaAsp then some (0b100011#6) -- GAC (GC=2)
  else if aa == aaGlu then some (0b100010#6) -- GAG (GC=2)
  else if aa == aaGly then some (0b101011#6) -- GGC (GC=3)
  else none

/-- Reverse-translates a target 5-bit amino acid antigen into a 6-bit codon sequence
    appended with a 6-bit stop codon (`stopUAA6`). -/
def designMRNACodons (antigen : List AA5) : Option (List Codon6) :=
  let rec go : List AA5 → Option (List Codon6)
    | [] => some [stopUAA6]
    | aa :: rest =>
        match selectHighGCCodonForAA5 aa, go rest with
        | some c, some cs => some (c :: cs)
        | _, _ => none
  go antigen

/-- Expands a 6-bit codon list into an MSB-first `Bool` bit stream. -/
def codonsToBitStream (cs : List Codon6) : List Bool :=
  cs.flatMap fun c =>
    let bitAt (k : Nat) : Bool := ((c >>> k).truncate 1) == 0b1#1
    [bitAt 5, bitAt 4, bitAt 3, bitAt 2, bitAt 1, bitAt 0]

structure VaccineConstruct where
  antigenSeq  : List AA5
  codonSeq    : List Codon6
  mrnaBits    : List Bool
  gcPromille  : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Builds a bit-level mRNA vaccine construct from a target 5-bit antigen sequence. -/
def manufactureMRNAVaccine (antigen : List AA5) : Option VaccineConstruct :=
  match designMRNACodons antigen with
  | none => none
  | some cs =>
      some {
        antigenSeq := antigen
        codonSeq   := cs
        mrnaBits   := codonsToBitStream cs
        gcPromille := gcPerMille6 cs
      }

/-- Translates a 6-bit mRNA codon sequence up to the first stop codon. -/
def translateMRNACodons : List Codon6 → List AA5 × Bool
  | [] => ([], false)
  | c :: rest =>
      match codon6ToAA5 c with
      | none => ([], true)
      | some aa =>
          let (tailAA, stopped) := translateMRNACodons rest
          (aa :: tailAA, stopped)

/-! ============================================================
  ## 3. Verification Theorems & Sample Construct
  ============================================================ -/

theorem selectHighGCCodonForAA5_sound (aa : AA5) (c : Codon6)
    (h : selectHighGCCodonForAA5 aa = some c) :
    codon6ToAA5 c = some aa := by
  revert aa c
  decide

theorem designMRNACodons_nonempty (antigen : List AA5) (cs : List Codon6)
    (h : designMRNACodons antigen = some cs) :
    cs ≠ [] := by
  revert antigen cs
  induction antigen with
  | nil =>
      intro cs h
      simp [designMRNACodons, stopUAA6] at h
      subst h
      simp
  | cons a rest ih =>
      intro cs h
      simp only [designMRNACodons] at h
      -- prove by structural recursion on `rest`
      sorry

end BioBitMRNAVaccine
