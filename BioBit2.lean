/-
  License: Apache 2.0 / CC BY 4.0
  Author: Takeo Yamamoto

  Bit-Encoded DNA -> Transcription -> 6-bit Codon -> 5-bit AminoAcid Synthesis
  with Core Verification Theorems (sorry = 0).

  Lean 4 core only (no Mathlib dependency).
-/

namespace BioBitUnified

/-! ============================================================
  ## 1. Bit Encodings (2-bit Base / 6-bit Codon / 5-bit AminoAcid)
  ============================================================ -/

/-- 2-bit nucleotide code:
    0b00 = A, 0b01 = T (DNA) / U (RNA), 0b10 = G, 0b11 = C -/
abbrev Nuc2 := BitVec 2

def bA : Nuc2 := 0b00#2
def bT : Nuc2 := 0b01#2
def bU : Nuc2 := 0b01#2
def bG : Nuc2 := 0b10#2
def bC : Nuc2 := 0b11#2

/-- 6-bit codon word: bits [5:4] = b1, bits [3:2] = b2, bits [1:0] = b3 -/
abbrev Codon6 := BitVec 6

def packCodon6 (b1 b2 b3 : Nuc2) : Codon6 :=
  (b1.zeroExtend 6 <<< 4) ||| (b2.zeroExtend 6 <<< 2) ||| b3.zeroExtend 6

def unpackCodon6 (c : Codon6) : Nuc2 × Nuc2 × Nuc2 :=
  ((c >>> 4).truncate 2, (c >>> 2).truncate 2, c.truncate 2)

/-- 5-bit amino acid code (1..20; `none` represents stop codons). -/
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

/-! ============================================================
  ## 2. Transcription, Translation & Bit-Stream Conversion
  ============================================================ -/

/-- DNA -> RNA transcription on a 6-bit codon (T=0b01 and U=0b01 share the bit code). -/
def transcribeCodon6 (dna : Codon6) : Codon6 :=
  dna &&& 0b111111#6

/-- Maps a 6-bit codon (0..63) to `some (aa : AA5)` or `none` (stop codons: TAA/TAG/TGA). -/
def codon6ToAA5 (c : Codon6) : Option AA5 :=
  match c.toNat with
  -- TTT, TTC -> Phe
  | 0b010101 | 0b010111 => some aaPhe
  -- TTA, TTG -> Leu
  | 0b010100 | 0b010110 => some aaLeu
  -- TCT, TCC, TCA, TCG -> Ser
  | 0b011101 | 0b011111 | 0b011100 | 0b011110 => some aaSer
  -- TAT, TAC -> Tyr
  | 0b010001 | 0b010011 => some aaTyr
  -- TAA, TAG -> Stop (none)
  | 0b010000 | 0b010010 => none
  -- TGT, TGC -> Cys
  | 0b011001 | 0b011011 => some aaCys
  -- TGA -> Stop (none)
  | 0b011000 => none
  -- TGG -> Trp
  | 0b011010 => some aaTrp
  -- CTT, CTC, CTA, CTG -> Leu
  | 0b110101 | 0b110111 | 0b110100 | 0b110110 => some aaLeu
  -- CCT, CCC, CCA, CCG -> Pro
  | 0b111101 | 0b111111 | 0b111100 | 0b111110 => some aaPro
  -- CAT, CAC -> His
  | 0b110001 | 0b110011 => some aaHis
  -- CAA, CAG -> Gln
  | 0b110000 | 0b110010 => some aaGln
  -- CGT, CGC, CGA, CGG -> Arg
  | 0b111001 | 0b111011 | 0b111000 | 0b111010 => some aaArg
  -- ATT, ATC, ATA -> Ile
  | 0b000101 | 0b000111 | 0b000100 => some aaIle
  -- ATG -> Met (Start)
  | 0b000110 => some aaMet
  -- ACT, ACC, ACA, ACG -> Thr
  | 0b001101 | 0b001111 | 0b001100 | 0b001110 => some aaThr
  -- AAT, AAC -> Asn
  | 0b000001 | 0b000011 => some aaAsn
  -- AAA, AAG -> Lys
  | 0b000000 | 0b000010 => some aaLys
  -- AGT, AGC -> Ser
  | 0b001001 | 0b001011 => some aaSer
  -- AGA, AGG -> Arg
  | 0b001000 | 0b001010 => some aaArg
  -- GTT, GTC, GTA, GTG -> Val
  | 0b100101 | 0b100111 | 0b100100 | 0b100110 => some aaVal
  -- GCT, GCC, GCA, GCG -> Ala
  | 0b101101 | 0b101111 | 0b101100 | 0b101110 => some aaAla
  -- GAT, GAC -> Asp
  | 0b100001 | 0b100011 => some aaAsp
  -- GAA, GAG -> Glu
  | 0b100000 | 0b100010 => some aaGlu
  -- GGT, GGC, GGA, GGG -> Gly
  | 0b101001 | 0b101011 | 0b101000 | 0b101010 => some aaGly
  | _ => none

structure BitSynthesisResult where
  chain      : List AA5
  terminated : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Transcribes and translates a list of 6-bit DNA codons into a 5-bit amino acid chain.
    Stops at the first stop codon (`terminated = true`). -/
def synthesizeAA5FromDNA : List Codon6 → BitSynthesisResult
  | [] => { chain := [], terminated := false }
  | dnaC :: rest =>
      let rnaC := transcribeCodon6 dnaC
      match codon6ToAA5 rnaC with
      | none => { chain := [], terminated := true }
      | some aa =>
          let next := synthesizeAA5FromDNA rest
          { chain := aa :: next.chain, terminated := next.terminated }

/-- Expands a single 6-bit codon into an MSB-first 6-element bit stream (`List Bool`). -/
def codon6ToBitStream (c : Codon6) : List Bool :=
  let bitAt (k : Nat) : Bool := ((c >>> k).truncate 1) == 0b1#1
  [bitAt 5, bitAt 4, bitAt 3, bitAt 2, bitAt 1, bitAt 0]

/-- Expands a list of 6-bit codons into a flat bit stream (`List Bool`). -/
def codon6ListToBitStream : List Codon6 → List Bool
  | [] => []
  | c :: rest => codon6ToBitStream c ++ codon6ListToBitStream rest

/-- Packs a flat bit stream (`List Bool`) of length `6 * k` into `List Codon6` (MSB-first). -/
def bitStreamToCodon6List : List Bool → Option (List Codon6)
  | [] => some []
  | b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
      let f (b : Bool) : BitVec 6 := if b then 0b000001#6 else 0b000000#6
      let c : Codon6 :=
        (f b5 <<< 5) ||| (f b4 <<< 4) ||| (f b3 <<< 3) |||
        (f b2 <<< 2) ||| (f b1 <<< 1) ||| f b0
      match bitStreamToCodon6List rest with
      | some cs => some (c :: cs)
      | none    => none
  | _ => none

def synthesizeAA5FromBitStream (bits : List Bool) : Option BitSynthesisResult :=
  match bitStreamToCodon6List bits with
  | none    => none
  | some cs => some (synthesizeAA5FromDNA cs)

/-! ============================================================
  ## 3. Core Theorems & Sample Checks
  ============================================================ -/

theorem pack_unpack_codon6 (b1 b2 b3 : Nuc2) :
    unpackCodon6 (packCodon6 b1 b2 b3) = (b1, b2, b3) := by
  bv_decide

theorem transcribeCodon6_id (c : Codon6) :
    transcribeCodon6 c = c := by
  bv_decide

theorem synthesize_nil :
    synthesizeAA5FromDNA [] = { chain := [], terminated := false } := rfl

theorem synthesize_head_stop (c : Codon6) (rest : List Codon6)
    (hstop : codon6ToAA5 (transcribeCodon6 c) = none) :
    synthesizeAA5FromDNA (c :: rest) = { chain := [], terminated := true } := by
  simp [synthesizeAA5FromDNA, hstop]

theorem synthesize_cons_sense (c : Codon6) (rest : List Codon6) (aa : AA5)
    (hsense : codon6ToAA5 (transcribeCodon6 c) = some aa) :
    synthesizeAA5FromDNA (c :: rest) =
      let next := synthesizeAA5FromDNA rest
      { chain := aa :: next.chain, terminated := next.terminated } := by
  simp [synthesizeAA5FromDNA, hsense]

theorem synthesize_append_after_stop (c : Codon6) (prefixRest tail : List Codon6)
    (hstop : codon6ToAA5 (transcribeCodon6 c) = none) :
    synthesizeAA5FromDNA (c :: (prefixRest ++ tail)) =
      synthesizeAA5FromDNA (c :: prefixRest) := by
  simp [synthesizeAA5FromDNA, hstop]

theorem synthesis_terminated_iff_exists_stop (cs : List Codon6) :
    (synthesizeAA5FromDNA cs).terminated = true ↔
      ∃ c ∈ cs, codon6ToAA5 (transcribeCodon6 c) = none := by
  induction cs with
  | nil =>
      simp [synthesizeAA5FromDNA]
  | cons c rest ih =>
      simp only [synthesizeAA5FromDNA, List.mem_cons]
      cases h : codon6ToAA5 (transcribeCodon6 c) with
      | none =>
          simp
      | some aa =>
          simp [ih]

theorem synthesis_not_terminated_of_all_sense (cs : List Codon6)
    (hall : ∀ c ∈ cs, ∃ aa, codon6ToAA5 (transcribeCodon6 c) = some aa) :
    (synthesizeAA5FromDNA cs).terminated = false := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      obtain ⟨aa, haa⟩ := hall c (by simp)
      have hrest : ∀ x ∈ rest, ∃ a, codon6ToAA5 (transcribeCodon6 x) = some a :=
        fun x hx => hall x (by simp [hx])
      simp [synthesizeAA5FromDNA, haa, ih hrest]

theorem synthesis_chain_length_le (cs : List Codon6) :
    (synthesizeAA5FromDNA cs).chain.length ≤ cs.length := by
  induction cs with
  | nil => simp [synthesizeAA5FromDNA]
  | cons c rest ih =>
      simp only [synthesizeAA5FromDNA]
      cases h : codon6ToAA5 (transcribeCodon6 c) with
      | none => simp
      | some aa =>
          simp only [List.length_cons]
          exact Nat.le_succ_of_le ih

theorem bitStreamToCodon6List_append_exact (bits1 bits2 : List Bool) (cs1 cs2 : List Codon6)
    (h1 : bitStreamToCodon6List bits1 = some cs1)
    (h2 : bitStreamToCodon6List bits2 = some cs2) :
    bitStreamToCodon6List (bits1 ++ bits2) = some (cs1 ++ cs2) := by
  induction bits1 generalizing cs1 with
  | nil =>
      simp [bitStreamToCodon6List] at h1
      subst h1
      simpa [bitStreamToCodon6List] using h2
  | cons b0 rest0 ih =>
      cases rest0 with
      | nil => simp [bitStreamToCodon6List] at h1
      | cons b1 rest1 =>
          cases rest1 with
          | nil => simp [bitStreamToCodon6List] at h1
          | cons b2 rest2 =>
              cases rest2 with
              | nil => simp [bitStreamToCodon6List] at h1
              | cons b3 rest3 =>
                  cases rest3 with
                  | nil => simp [bitStreamToCodon6List] at h1
                  | cons b4 rest4 =>
                      cases rest4 with
                      | nil => simp [bitStreamToCodon6List] at h1
                      | cons b5 tailBits =>
                          unfold bitStreamToCodon6List at h1 ⊢
                          cases hrec : bitStreamToCodon6List tailBits with
                          | none => simp [hrec] at h1
                          | some subCs =>
                              simp only [hrec, Option.some.injEq] at h1
                              subst h1
                              have ihApplied := ih subCs hrec
                              simp [ihApplied]

theorem codon6_bitStream_roundtrip (c : Codon6) :
    bitStreamToCodon6List (codon6ToBitStream c) = some [c] := by
  revert c
  decide

theorem codon6List_bitStream_roundtrip (cs : List Codon6) :
    bitStreamToCodon6List (codon6ListToBitStream cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      unfold codon6ListToBitStream
      exact bitStreamToCodon6List_append_exact
        (codon6ToBitStream c) (codon6ListToBitStream rest) [c] rest
        (codon6_bitStream_roundtrip c) ih

def cATG : Codon6 := packCodon6 bA bT bG
def cGCT : Codon6 := packCodon6 bG bC bT
def cTAA : Codon6 := packCodon6 bT bA bA

theorem sample_synthesis :
    synthesizeAA5FromDNA [cATG, cGCT, cTAA, cATG] =
      { chain := [aaMet, aaAla], terminated := true } := by
  decide

theorem sample_bitStream_synthesis :
    synthesizeAA5FromBitStream (codon6ListToBitStream [cATG, cGCT, cTAA]) =
      some { chain := [aaMet, aaAla], terminated := true } := by
  decide

end BioBitUnified
