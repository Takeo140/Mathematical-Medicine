import Std.Tactic.BVDecide

/-
  License: Apache 2.0 / CC BY 4.0
  Author: Takeo Yamamoto

  Complete Unified 9-Layer Bit-Encoded Gene-to-Therapy & Polygenic Specification Suite (refined):
    1. BioBitCore            : 2-bit Base / 6-bit Codon / 5-bit AA Synthesis & BitStream
    2. BioBitExpression      : Expression Gating (Chromatin/Promoter/Tissue/Splice) & Protein Function Bits
    3. BioBitMRNA            : GC-Biased Reverse Translation & mRNA Construct Verification
    4. BioBitDupRepair       : Antiparallel Replication & Bitwise Mismatch Repair / Parity
    5. BioBitPolygenic       : 16-Locus Polygenic Bits, Score, Risk Tier Stratification & Protocol Coupling
    6. BioBitIPS             : Factor Bitmasks, Multi-Stage Reprogramming & Risk Bit Control
    7. BioBitWholeHuman      : 16-bit Subsystems, Physiological Flags, Stress & Recovery
    8. BioBitDeliveryOutcome : Delivery Flags, Decay/Clearance & Post-Therapy Outcome Evaluation
    9. BioBitTherapyDesign   : Staged Protocol Transitions, Immune/Off-Target Guards & Outcome Loop

  Note: Formal specification and invariant verification model for protocol and state logic;
  not a clinical treatment or medical instruction.

  Lean 4 core only (no Mathlib dependency; `import Std.Tactic.BVDecide` is required for `bv_decide`).
  Zero `sorry`.
-/

/-! ============================================================
  ## Layer 1: 2-bit Base / 6-bit Codon / 5-bit AminoAcid Core
  ============================================================ -/
namespace BioBitCore

abbrev Nuc2 := BitVec 2

def bA : Nuc2 := 0b00#2
def bT : Nuc2 := 0b01#2
/-- U shares the encoding of T. -/
def bU : Nuc2 := 0b01#2
def bG : Nuc2 := 0b10#2
def bC : Nuc2 := 0b11#2

abbrev Codon6 := BitVec 6

def packCodon6 (b1 b2 b3 : Nuc2) : Codon6 :=
  (b1.setWidth 6 <<< 4) ||| (b2.setWidth 6 <<< 2) ||| b3.setWidth 6

def unpackCodon6 (c : Codon6) : Nuc2 × Nuc2 × Nuc2 :=
  ((c >>> 4).setWidth 2, (c >>> 2).setWidth 2, c.setWidth 2)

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

/-- The 20 standard amino-acid codes (1..20). -/
def isStandardAA5 (aa : AA5) : Bool :=
  decide (1 ≤ aa.toNat) && decide (aa.toNat ≤ 20)

def stopUAA6 : Codon6 := 0b010000#6

/-- T and U share one encoding, so coding-strand DNA → mRNA is the identity on bits. -/
def transcribeCodon6 (dna : Codon6) : Codon6 := dna

theorem transcribeCodon6_id (c : Codon6) : transcribeCodon6 c = c := rfl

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

/-- `none` is returned exactly for the three stop codons UAA, UAG, UGA
    (so the catch-all branch above is unreachable: the table is total). -/
theorem codon6ToAA5_none_iff_stop :
    ∀ c : Codon6, codon6ToAA5 c = none ↔
      (c = 0b010000#6 ∨ c = 0b010010#6 ∨ c = 0b011000#6) := by
  decide +kernel

structure SynthesisResult5 where
  chain      : List AA5
  terminated : Bool
  deriving Repr, DecidableEq, Inhabited

def synthesizeAA5FromDNA : List Codon6 → SynthesisResult5
  | [] => { chain := [], terminated := false }
  | dnaC :: rest =>
      match codon6ToAA5 (transcribeCodon6 dnaC) with
      | none => { chain := [], terminated := true }
      | some aa =>
          let next := synthesizeAA5FromDNA rest
          { chain := aa :: next.chain, terminated := next.terminated }

def codon6ToBitStream (c : Codon6) : List Bool :=
  [c.getLsbD 5, c.getLsbD 4, c.getLsbD 3, c.getLsbD 2, c.getLsbD 1, c.getLsbD 0]

def codon6ListToBitStream : List Codon6 → List Bool
  | [] => []
  | c :: rest => codon6ToBitStream c ++ codon6ListToBitStream rest

/-- Assemble a codon from six bits, MSB first. -/
def codon6OfBits (b5 b4 b3 b2 b1 b0 : Bool) : Codon6 :=
  let f (b : Bool) : Codon6 := if b then 0b000001#6 else 0b000000#6
  (f b5 <<< 5) ||| (f b4 <<< 4) ||| (f b3 <<< 3) |||
  (f b2 <<< 2) ||| (f b1 <<< 1) ||| f b0

/-- Decoder: succeeds only when the length is a multiple of 6. -/
def bitStreamToCodon6List : List Bool → Option (List Codon6)
  | [] => some []
  | b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
      (bitStreamToCodon6List rest).map
        (fun cs => codon6OfBits b5 b4 b3 b2 b1 b0 :: cs)
  | _ => none

theorem bitStreamToCodon6List_cons6 (b5 b4 b3 b2 b1 b0 : Bool) (rest : List Bool) :
    bitStreamToCodon6List (b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest) =
      (bitStreamToCodon6List rest).map
        (fun cs => codon6OfBits b5 b4 b3 b2 b1 b0 :: cs) := by
  first | rfl | simp [bitStreamToCodon6List]

theorem pack_unpack_codon6 (b1 b2 b3 : Nuc2) :
    unpackCodon6 (packCodon6 b1 b2 b3) = (b1, b2, b3) := by
  revert b1 b2 b3
  decide

theorem synthesizeAA5FromDNA_length_le (cs : List Codon6) :
    (synthesizeAA5FromDNA cs).chain.length ≤ cs.length := by
  induction cs with
  | nil => simp [synthesizeAA5FromDNA]
  | cons c rest ih =>
      cases h : codon6ToAA5 (transcribeCodon6 c) with
      | none =>
          have e : synthesizeAA5FromDNA (c :: rest) = { chain := [], terminated := true } := by
            simp [synthesizeAA5FromDNA, h]
          rw [e]
          simp
      | some aa =>
          have e : synthesizeAA5FromDNA (c :: rest) =
              { chain := aa :: (synthesizeAA5FromDNA rest).chain,
                terminated := (synthesizeAA5FromDNA rest).terminated } := by
            simp [synthesizeAA5FromDNA, h]
          rw [e]
          simp only [List.length_cons]
          omega

theorem synthesis_terminated_iff_exists_stop (cs : List Codon6) :
    (synthesizeAA5FromDNA cs).terminated = true ↔
      ∃ c ∈ cs, codon6ToAA5 (transcribeCodon6 c) = none := by
  induction cs with
  | nil => simp [synthesizeAA5FromDNA]
  | cons c rest ih =>
      cases h : codon6ToAA5 (transcribeCodon6 c) with
      | none =>
          have e : synthesizeAA5FromDNA (c :: rest) = { chain := [], terminated := true } := by
            simp [synthesizeAA5FromDNA, h]
          rw [e]
          exact ⟨fun _ => ⟨c, by simp, h⟩, fun _ => rfl⟩
      | some aa =>
          have e : synthesizeAA5FromDNA (c :: rest) =
              { chain := aa :: (synthesizeAA5FromDNA rest).chain,
                terminated := (synthesizeAA5FromDNA rest).terminated } := by
            simp [synthesizeAA5FromDNA, h]
          rw [e]
          constructor
          · intro ht
            obtain ⟨d, hd, hdn⟩ := ih.mp ht
            exact ⟨d, List.mem_cons_of_mem c hd, hdn⟩
          · rintro ⟨d, hd, hdn⟩
            rcases List.mem_cons.mp hd with hdc | hd'
            · rw [hdc, h] at hdn
              cases hdn
            · exact ih.mpr ⟨d, hd', hdn⟩

/-- (Fixed) The original proof applied the induction hypothesis for the tail one bit shorter
    to a tail six bits shorter. Here we use strong induction on the bit length. -/
theorem bitStreamToCodon6List_append_exact (bits1 bits2 : List Bool) (cs1 cs2 : List Codon6)
    (h1 : bitStreamToCodon6List bits1 = some cs1)
    (h2 : bitStreamToCodon6List bits2 = some cs2) :
    bitStreamToCodon6List (bits1 ++ bits2) = some (cs1 ++ cs2) := by
  have key : ∀ (n : Nat) (bs : List Bool) (cs : List Codon6), bs.length = n →
      bitStreamToCodon6List bs = some cs →
      bitStreamToCodon6List (bs ++ bits2) = some (cs ++ cs2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro bs cs hn h
      rcases bs with _ | ⟨b5, _ | ⟨b4, _ | ⟨b3, _ | ⟨b2, _ | ⟨b1, _ | ⟨b0, rest⟩⟩⟩⟩⟩⟩
      · have e : bitStreamToCodon6List [] = some [] := by
          first | rfl | simp [bitStreamToCodon6List]
        rw [e] at h
        cases h
        simpa using h2
      · have e : bitStreamToCodon6List [b5] = none := by
          first | rfl | simp [bitStreamToCodon6List]
        rw [e] at h; cases h
      · have e : bitStreamToCodon6List [b5, b4] = none := by
          first | rfl | simp [bitStreamToCodon6List]
        rw [e] at h; cases h
      · have e : bitStreamToCodon6List [b5, b4, b3] = none := by
          first | rfl | simp [bitStreamToCodon6List]
        rw [e] at h; cases h
      · have e : bitStreamToCodon6List [b5, b4, b3, b2] = none := by
          first | rfl | simp [bitStreamToCodon6List]
        rw [e] at h; cases h
      · have e : bitStreamToCodon6List [b5, b4, b3, b2, b1] = none := by
          first | rfl | simp [bitStreamToCodon6List]
        rw [e] at h; cases h
      · have hlt : rest.length < n := by
          simp only [List.length_cons] at hn
          omega
        rw [bitStreamToCodon6List_cons6] at h
        cases hr : bitStreamToCodon6List rest with
        | none =>
            rw [hr] at h
            simp at h
        | some subCs =>
            rw [hr] at h
            simp at h
            subst h
            have ihApplied := ih rest.length hlt rest subCs rfl hr
            simp only [List.cons_append]
            rw [bitStreamToCodon6List_cons6, ihApplied]
            simp
  exact key _ bits1 cs1 rfl h1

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

/-- The bit stream length is always 6 × (number of codons). -/
theorem codon6ListToBitStream_length (cs : List Codon6) :
    (codon6ListToBitStream cs).length = 6 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [codon6ListToBitStream, List.length_append, List.length_cons, ih]
      have : (codon6ToBitStream c).length = 6 := rfl
      omega

end BioBitCore

/-! ============================================================
  ## Layer 2: Expression Gating & Post-Translation Function Bits
  ============================================================ -/
namespace BioBitExpression

open BioBitCore

abbrev RegBits8 := BitVec 8

def regChromatinOpen : RegBits8 := 0b00000001#8
def regPromoterOn    : RegBits8 := 0b00000010#8
def regTissueMatch   : RegBits8 := 0b00000100#8
def regSpliceReady   : RegBits8 := 0b00001000#8

def expressionPermitMask8 : RegBits8 :=
  regChromatinOpen ||| regPromoterOn ||| regTissueMatch ||| regSpliceReady

def canExpress8 (reg : RegBits8) : Bool :=
  (reg &&& expressionPermitMask8) == expressionPermitMask8

def gatedSynthesizeAA5 (reg : RegBits8) (cs : List Codon6) : SynthesisResult5 :=
  if canExpress8 reg then
    synthesizeAA5FromDNA cs
  else
    { chain := [], terminated := false }

abbrev FuncBits8 := BitVec 8

def funcFolded    : FuncBits8 := 0b00000001#8
def funcModified  : FuncBits8 := 0b00000010#8
def funcLocalized : FuncBits8 := 0b00000100#8
def funcActive    : FuncBits8 := 0b00001000#8

def fullFunctionMask8 : FuncBits8 :=
  funcFolded ||| funcModified ||| funcLocalized ||| funcActive

def matureProteinFunction (res : SynthesisResult5) (baseFunc : FuncBits8) : FuncBits8 :=
  if res.chain.length > 0 then
    baseFunc ||| fullFunctionMask8
  else
    baseFunc &&& (~~~funcActive)

theorem gatedTranscription_blocks_when_closed (reg : RegBits8) (cs : List Codon6)
    (hclosed : canExpress8 reg = false) :
    gatedSynthesizeAA5 reg cs = { chain := [], terminated := false } := by
  simp [gatedSynthesizeAA5, hclosed]

/-- (New) When all four gates are open, gating is transparent. -/
theorem gatedTranscription_passes_when_open (reg : RegBits8) (cs : List Codon6)
    (hopen : canExpress8 reg = true) :
    gatedSynthesizeAA5 reg cs = synthesizeAA5FromDNA cs := by
  simp [gatedSynthesizeAA5, hopen]

theorem matureProtein_active_when_nonempty (chain : List AA5) (term : Bool) (baseFunc : FuncBits8)
    (hne : chain.length > 0) :
    (matureProteinFunction { chain := chain, terminated := term } baseFunc &&& funcActive)
      = funcActive := by
  simp only [matureProteinFunction, hne, ↓reduceIte]
  unfold fullFunctionMask8 funcFolded funcModified funcLocalized funcActive
  bv_decide

/-- (New) An empty chain yields an inactive protein. -/
theorem matureProtein_inactive_when_empty (term : Bool) (baseFunc : FuncBits8) :
    (matureProteinFunction { chain := [], terminated := term } baseFunc &&& funcActive)
      = 0b00000000#8 := by
  simp [matureProteinFunction] <;>
  (unfold funcActive; bv_decide)

end BioBitExpression

/-! ============================================================
  ## Layer 3: mRNA Vaccine Sequence Design & Verification
  (CDS-level model only: no 5'UTR / cap / poly-A modelled.)
  ============================================================ -/
namespace BioBitMRNA

open BioBitCore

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

def selectHighGCCodonForAA5 (aa : AA5) : Option Codon6 :=
  if aa == aaPhe then some (0b010111#6)
  else if aa == aaLeu then some (0b110111#6)
  else if aa == aaSer then some (0b011111#6)
  else if aa == aaTyr then some (0b010011#6)
  else if aa == aaCys then some (0b011011#6)
  else if aa == aaTrp then some (0b011010#6)
  else if aa == aaPro then some (0b111111#6)
  else if aa == aaHis then some (0b110011#6)
  else if aa == aaGln then some (0b110010#6)
  else if aa == aaArg then some (0b111011#6)
  else if aa == aaIle then some (0b000111#6)
  else if aa == aaMet then some (0b000110#6)
  else if aa == aaThr then some (0b001111#6)
  else if aa == aaAsn then some (0b000011#6)
  else if aa == aaLys then some (0b000010#6)
  else if aa == aaVal then some (0b100111#6)
  else if aa == aaAla then some (0b101111#6)
  else if aa == aaAsp then some (0b100011#6)
  else if aa == aaGlu then some (0b100010#6)
  else if aa == aaGly then some (0b101011#6)
  else none

def designGo : List AA5 → Option (List Codon6)
  | [] => some [stopUAA6]
  | aa :: rest =>
      match selectHighGCCodonForAA5 aa, designGo rest with
      | some c, some cs => some (c :: cs)
      | _, _ => none

def designMRNACodons (antigen : List AA5) : Option (List Codon6) :=
  designGo antigen

structure VaccineConstruct where
  antigenSeq : List AA5
  codonSeq   : List Codon6
  mrnaBits   : List Bool
  gcPromille : Nat
  deriving Repr, DecidableEq, Inhabited

def manufactureMRNAVaccine (antigen : List AA5) : Option VaccineConstruct :=
  match designMRNACodons antigen with
  | none => none
  | some cs =>
      some {
        antigenSeq := antigen
        codonSeq   := cs
        mrnaBits   := codon6ListToBitStream cs
        gcPromille := gcPerMille6 cs
      }

def translateMRNACodons : List Codon6 → List AA5 × Bool
  | [] => ([], false)
  | c :: rest =>
      match codon6ToAA5 c with
      | none => ([], true)
      | some aa =>
          let (tailAA, stopped) := translateMRNACodons rest
          (aa :: tailAA, stopped)

/-- (Restated) Soundness over all 32 AA codes: 32 cases, cheap to decide. -/
theorem selectHighGC_sound_all :
    ∀ aa : AA5, (selectHighGCCodonForAA5 aa).all
      (fun c => codon6ToAA5 c == some aa) = true := by
  decide

theorem selectHighGCCodonForAA5_sound (aa : AA5) (c : Codon6)
    (h : selectHighGCCodonForAA5 aa = some c) :
    codon6ToAA5 c = some aa := by
  have := selectHighGC_sound_all aa
  rw [h] at this
  simpa using this

/-- (New) Every standard amino acid has a designed codon. -/
theorem selectHighGC_total_on_standard :
    ∀ aa : AA5, isStandardAA5 aa = true → (selectHighGCCodonForAA5 aa).isSome = true := by
  decide

/-- (New) "High-GC" is precise: the chosen codon attains the maximum GC count
    among all synonymous codons of the same amino acid. -/
theorem selectHighGC_maximal :
    ∀ (aa : AA5) (d : Codon6), (selectHighGCCodonForAA5 aa).all
      (fun c => !(codon6ToAA5 d == some aa) ||
                decide (gcCountCodon6 d ≤ gcCountCodon6 c)) = true := by
  decide +kernel

/-- (New) A codon has at most 3 GC bases, so `gcPerMille6 ≤ 1000` follows. -/
theorem gcCountCodon6_le_three : ∀ c : Codon6, gcCountCodon6 c ≤ 3 := by
  decide

theorem designMRNACodons_nonempty (antigen : List AA5) (cs : List Codon6)
    (h : designMRNACodons antigen = some cs) :
    cs ≠ [] := by
  cases antigen with
  | nil =>
      simp [designMRNACodons, designGo] at h
      subst h
      simp
  | cons a rest =>
      simp only [designMRNACodons, designGo] at h
      cases ha : selectHighGCCodonForAA5 a with
      | none => simp [ha] at h
      | some c =>
          cases hrest : designGo rest with
          | none => simp [ha, hrest] at h
          | some subCs =>
              simp only [ha, hrest, Option.some.injEq] at h
              subst h
              simp

theorem translateMRNACodons_designGo (antigen : List AA5) (cs : List Codon6)
    (h : designGo antigen = some cs) :
    translateMRNACodons cs = (antigen, true) := by
  induction antigen generalizing cs with
  | nil =>
      simp [designGo] at h
      subst h
      decide
  | cons a rest ih =>
      simp only [designGo] at h
      cases ha : selectHighGCCodonForAA5 a with
      | none => simp [ha] at h
      | some c =>
          cases hrest : designGo rest with
          | none => simp [ha, hrest] at h
          | some subCs =>
              simp only [ha, hrest, Option.some.injEq] at h
              subst h
              have hAA : codon6ToAA5 c = some a :=
                selectHighGCCodonForAA5_sound a c ha
              have ihApplied := ih subCs hrest
              simp [translateMRNACodons, hAA, ihApplied]

/-- (New) The manufactured bit stream decodes back to the codon sequence. -/
theorem manufacture_bits_roundtrip (antigen : List AA5) (v : VaccineConstruct)
    (h : manufactureMRNAVaccine antigen = some v) :
    bitStreamToCodon6List v.mrnaBits = some v.codonSeq := by
  unfold manufactureMRNAVaccine at h
  cases hd : designMRNACodons antigen with
  | none => simp [hd] at h
  | some cs =>
      simp [hd] at h
      subst h
      exact codon6List_bitStream_roundtrip cs

end BioBitMRNA

/-! ============================================================
  ## Layer 4: DNA Replication & Bitwise Repair / Parity
  ============================================================ -/
namespace BioBitDupRepair

open BioBitCore

def complementNuc2 (b : Nuc2) : Nuc2 :=
  b ^^^ 0b01#2

def complementStrand2 (s : List Nuc2) : List Nuc2 :=
  s.map complementNuc2

def replicateStrand2 (template : List Nuc2) : List Nuc2 :=
  (complementStrand2 template).reverse

def replicateCodon6 (c : Codon6) : Codon6 :=
  let (b1, b2, b3) := unpackCodon6 c
  packCodon6 (complementNuc2 b3) (complementNuc2 b2) (complementNuc2 b1)

def replicateCodonStream6 (cs : List Codon6) : List Codon6 :=
  (cs.map replicateCodon6).reverse

structure Duplex2 where
  template : List Nuc2
  nascent  : List Nuc2
  deriving Repr, DecidableEq, Inhabited

def synthesizeDuplex2 (template : List Nuc2) : Duplex2 :=
  { template := template, nascent := complementStrand2 template }

def isBasePairMatch2 (b1 b2 : Nuc2) : Bool :=
  (b1 ^^^ b2) == 0b01#2

def isDuplexIntact2 : List Nuc2 → List Nuc2 → Bool
  | [], [] => true
  | t :: ts, n :: ns => isBasePairMatch2 t n && isDuplexIntact2 ts ns
  | _, _ => false

def countMismatches2 : List Nuc2 → List Nuc2 → Nat
  | [], [] => 0
  | t :: ts, n :: ns =>
      (if isBasePairMatch2 t n then 0 else 1) + countMismatches2 ts ns
  | ts, ns => ts.length + ns.length

def repairStrand2 : List Nuc2 → List Nuc2 → List Nuc2
  | [], _ => []
  | _ :: _, [] => []
  | t :: ts, n :: ns =>
      let fixed := if isBasePairMatch2 t n then n else complementNuc2 t
      fixed :: repairStrand2 ts ns

def repairDuplex2 (d : Duplex2) : Duplex2 :=
  { template := d.template, nascent := repairStrand2 d.template d.nascent }

def codonParity2 (c : Codon6) : Nuc2 :=
  let (b1, b2, b3) := unpackCodon6 c
  b1 ^^^ b2 ^^^ b3

def verifyCodonParity (c : Codon6) (expectedParity : Nuc2) : Bool :=
  codonParity2 c == expectedParity

theorem complementNuc2_involutive (b : Nuc2) :
    complementNuc2 (complementNuc2 b) = b := by
  unfold complementNuc2
  bv_decide

theorem replicateStrand2_involutive (s : List Nuc2) :
    replicateStrand2 (replicateStrand2 s) = s := by
  unfold replicateStrand2 complementStrand2
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    complementNuc2_involutive]

/-- (New, needed for the fix below) Codon-level reverse complement is involutive. -/
theorem replicateCodon6_involutive : ∀ c : Codon6,
    replicateCodon6 (replicateCodon6 c) = c := by
  decide

/-- (Fixed) The original ended with `revert cs; decide`, which cannot work for an
    unbounded `List Codon6`. We now use the pointwise lemma plus `simp`. -/
theorem replicateCodonStream6_involutive (cs : List Codon6) :
    replicateCodonStream6 (replicateCodonStream6 cs) = cs := by
  unfold replicateCodonStream6
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    replicateCodon6_involutive]

theorem isBasePairMatch2_complement (b : Nuc2) :
    isBasePairMatch2 b (complementNuc2 b) = true := by
  unfold isBasePairMatch2 complementNuc2
  bv_decide

theorem isBasePairMatch2_eq_iff (b1 b2 : Nuc2) :
    isBasePairMatch2 b1 b2 = true ↔ b2 = complementNuc2 b1 := by
  revert b1 b2
  decide

/-- (Restructured) Prove the statement on `complementStrand2` directly: the original
    induction hypothesis mentioned `synthesizeDuplex2 rest`, which `simp` does not unfold. -/
theorem isDuplexIntact2_complement (t : List Nuc2) :
    isDuplexIntact2 t (complementStrand2 t) = true := by
  induction t with
  | nil => rfl
  | cons b rest ih =>
      have ih' : isDuplexIntact2 rest (rest.map complementNuc2) = true := ih
      simp [complementStrand2, isDuplexIntact2, isBasePairMatch2_complement, ih']

theorem synthesizeDuplex2_intact (template : List Nuc2) :
    isDuplexIntact2 (synthesizeDuplex2 template).template
      (synthesizeDuplex2 template).nascent = true :=
  isDuplexIntact2_complement template

theorem repairStrand2_restores_complement (template nascent : List Nuc2)
    (hlen : template.length = nascent.length) :
    repairStrand2 template nascent = complementStrand2 template := by
  induction template generalizing nascent with
  | nil => cases nascent <;> simp [repairStrand2, complementStrand2] at hlen ⊢
  | cons t ts ih =>
      cases nascent with
      | nil => simp at hlen
      | cons n ns =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [repairStrand2, complementStrand2, List.map_cons, List.cons.injEq]
          refine ⟨?_, ih ns hlen⟩
          cases hmatch : isBasePairMatch2 t n with
          | true => exact (isBasePairMatch2_eq_iff t n).mp hmatch
          | false => rfl

/-- (New) Helper replacing the unsound `induction d.template` of the original. -/
theorem countMismatches2_complement (t : List Nuc2) :
    countMismatches2 t (complementStrand2 t) = 0 := by
  induction t with
  | nil => rfl
  | cons b rest ih =>
      have ih' : countMismatches2 rest (rest.map complementNuc2) = 0 := ih
      simp [complementStrand2, countMismatches2, isBasePairMatch2_complement, ih']

theorem repairDuplex2_zero_mismatches (d : Duplex2)
    (hlen : d.template.length = d.nascent.length) :
    countMismatches2 (repairDuplex2 d).template (repairDuplex2 d).nascent = 0 := by
  have hrep : repairStrand2 d.template d.nascent = complementStrand2 d.template :=
    repairStrand2_restores_complement d.template d.nascent hlen
  show countMismatches2 d.template (repairStrand2 d.template d.nascent) = 0
  rw [hrep]
  exact countMismatches2_complement d.template

theorem single_base_mutation_detected_by_parity
    (b1 b2 b3 b1' : Nuc2) (hmut : b1' ≠ b1) :
    verifyCodonParity (packCodon6 b1' b2 b3) (codonParity2 (packCodon6 b1 b2 b3)) = false := by
  revert b1 b2 b3 b1' hmut
  decide

/-- (New) Same for a mutation at the 2nd or 3rd base. -/
theorem single_base_mutation_detected_by_parity_pos2
    (b1 b2 b3 b2' : Nuc2) (hmut : b2' ≠ b2) :
    verifyCodonParity (packCodon6 b1 b2' b3) (codonParity2 (packCodon6 b1 b2 b3)) = false := by
  revert b1 b2 b3 b2' hmut
  decide

theorem single_base_mutation_detected_by_parity_pos3
    (b1 b2 b3 b3' : Nuc2) (hmut : b3' ≠ b3) :
    verifyCodonParity (packCodon6 b1 b2 b3') (codonParity2 (packCodon6 b1 b2 b3)) = false := by
  revert b1 b2 b3 b3' hmut
  decide

/-- (New) Limit of the parity check: a double mutation (AAA → TTA) is invisible. -/
theorem double_mutation_can_evade_parity :
    verifyCodonParity (packCodon6 bT bT bA) (codonParity2 (packCodon6 bA bA bA)) = true := by
  decide

end BioBitDupRepair

/-! ============================================================
  ## Layer 5: 16-Locus Polygenic Diagnosis & Stratification
  ============================================================ -/
namespace BioBitPolygenic

abbrev PolyBits16 := BitVec 16

abbrev RiskTier2 := BitVec 2

def tierLow       : RiskTier2 := 0b00#2
def tierModerate  : RiskTier2 := 0b01#2
def tierHigh      : RiskTier2 := 0b10#2
def tierEscalated : RiskTier2 := 0b11#2

def bitAt16 (x : PolyBits16) (i : Nat) : Bool :=
  x.getLsbD i

def countBitsUpTo (x : PolyBits16) : Nat → Nat
  | 0 => 0
  | k + 1 => countBitsUpTo x k + (if bitAt16 x k then 1 else 0)

def polygenicScore16 (x : PolyBits16) : Nat :=
  countBitsUpTo x 16

/-- (Hoisted from a local `let rec` to top level so it can be reasoned about.) -/
def weightedGo (x : PolyBits16) : Nat → List Nat → Nat
  | _, [] => 0
  | idx, w :: rest => (if bitAt16 x idx then w else 0) + weightedGo x (idx + 1) rest

def weightedPolygenicScore (x : PolyBits16) (weights : List Nat) : Nat :=
  weightedGo x 0 weights

def moderateThreshold : Nat := 4
def highThreshold     : Nat := 8

def diagnosePolygenicTier (genotype : PolyBits16) (highEffectMask : PolyBits16) : RiskTier2 :=
  let score := polygenicScore16 genotype
  let hasHighEffect := (genotype &&& highEffectMask) != 0b0000000000000000#16
  if score ≥ highThreshold && hasHighEffect then
    tierEscalated
  else if score ≥ highThreshold then
    tierHigh
  else if score ≥ moderateThreshold then
    tierModerate
  else
    tierLow

theorem zero_genotype_score_zero :
    polygenicScore16 0b0000000000000000#16 = 0 := by
  decide

theorem countBitsUpTo_le (x : PolyBits16) (n : Nat) :
    countBitsUpTo x n ≤ n := by
  induction n with
  | zero => simp [countBitsUpTo]
  | succ k ih =>
      simp only [countBitsUpTo]
      split <;> omega

theorem polygenicScore16_le_16 (x : PolyBits16) :
    polygenicScore16 x ≤ 16 := by
  exact countBitsUpTo_le x 16

/-- (New) Concrete tier checks (all by evaluation). -/
theorem tier_zero_is_low :
    diagnosePolygenicTier 0b0000000000000000#16 0b1111111111111111#16 = tierLow := by
  decide

theorem tier_score8_no_effect_is_high :
    diagnosePolygenicTier 0b0000000011111111#16 0b0000000000000000#16 = tierHigh := by
  decide

theorem tier_score8_with_effect_is_escalated :
    diagnosePolygenicTier 0b0000000011111111#16 0b0000000000000001#16 = tierEscalated := by
  decide

theorem tier_score4_is_moderate :
    diagnosePolygenicTier 0b0000000000001111#16 0b0000000000000000#16 = tierModerate := by
  decide

end BioBitPolygenic

/-! ============================================================
  ## Layer 6: iPS Cell Reprogramming Bit Transitions
  ============================================================ -/
namespace BioBitIPS

abbrev FactorBits8 := BitVec 8

def bitOct4          : FactorBits8 := 0b00000001#8
def bitSox2          : FactorBits8 := 0b00000010#8
def bitKlf4          : FactorBits8 := 0b00000100#8
def bitMyc           : FactorBits8 := 0b00001000#8
def bitPluripotent   : FactorBits8 := 0b00010000#8
def bitSomaticUnlock : FactorBits8 := 0b00100000#8

def coreOSKMask : FactorBits8 := bitOct4 ||| bitSox2 ||| bitKlf4
def oskmMask    : FactorBits8 := coreOSKMask ||| bitMyc

abbrev CellPhase2 := BitVec 2

def phaseSomatic       : CellPhase2 := 0b00#2
def phaseReprogramming : CellPhase2 := 0b01#2
def phaseIPS           : CellPhase2 := 0b10#2

structure BitCell where
  factors : FactorBits8
  phase   : CellPhase2
  deriving Repr, DecidableEq, Inhabited

def hasAllBits8 (factors mask : FactorBits8) : Bool :=
  (factors &&& mask) == mask

def deliverFactors8 (cell : BitCell) (deliveryMask : FactorBits8) : BitCell :=
  { cell with factors := cell.factors ||| deliveryMask }

def stepToReprogramming (cell : BitCell) : BitCell :=
  let unlocked := cell.factors ||| bitSomaticUnlock
  if cell.phase == phaseSomatic && hasAllBits8 unlocked coreOSKMask then
    { factors := unlocked, phase := phaseReprogramming }
  else
    cell

def stepToIPS (cell : BitCell) : BitCell :=
  if cell.phase == phaseReprogramming && hasAllBits8 cell.factors coreOSKMask then
    { factors := cell.factors ||| bitPluripotent, phase := phaseIPS }
  else
    cell

def induceIPSFromSomatic (cell : BitCell) (deliveryMask : FactorBits8) : BitCell :=
  stepToIPS (stepToReprogramming (deliverFactors8 cell deliveryMask))

def hasMycRiskBit (factors : FactorBits8) : Bool :=
  (factors &&& bitMyc) != 0b00000000#8

def clearMycBit (factors : FactorBits8) : FactorBits8 :=
  factors &&& (~~~bitMyc)

/-- (New) The layer title promises "Risk Bit Control", but `clearMycBit` was never wired
    into the pipeline. This variant clears the Myc bit after induction. -/
def induceIPSMycFree (cell : BitCell) (deliveryMask : FactorBits8) : BitCell :=
  let c := induceIPSFromSomatic cell deliveryMask
  { c with factors := clearMycBit c.factors }

theorem deliverFactors8_monotone_bits (cell : BitCell) (m : FactorBits8) :
    (cell.factors &&& (deliverFactors8 cell m).factors) = cell.factors := by
  unfold deliverFactors8
  bv_decide

theorem clearMycBit_removes_risk (f : FactorBits8) :
    hasMycRiskBit (clearMycBit f) = false := by
  unfold hasMycRiskBit clearMycBit bitMyc
  bv_decide

theorem clearMycBit_preserves_osk (f : FactorBits8) :
    hasAllBits8 (clearMycBit f) coreOSKMask = hasAllBits8 f coreOSKMask := by
  unfold hasAllBits8 clearMycBit coreOSKMask bitOct4 bitSox2 bitKlf4 bitMyc
  bv_decide

theorem induceIPSMycFree_no_myc (cell : BitCell) (m : FactorBits8) :
    hasMycRiskBit (induceIPSMycFree cell m).factors = false :=
  clearMycBit_removes_risk _

theorem induceIPSMycFree_phase (cell : BitCell) (m : FactorBits8) :
    (induceIPSMycFree cell m).phase = (induceIPSFromSomatic cell m).phase := rfl

def initialSomatic : BitCell :=
  { factors := 0b00000000#8, phase := phaseSomatic }

theorem sample_oskm_reaches_ips :
    (induceIPSFromSomatic initialSomatic oskmMask).phase = phaseIPS := by
  decide

theorem missing_factor_blocks_ips :
    (induceIPSFromSomatic initialSomatic (bitOct4 ||| bitSox2)).phase = phaseSomatic := by
  decide

/-- (New) OSK alone (no Myc) already reaches iPS and ends Myc-free. -/
theorem sample_osk_only_reaches_ips_myc_free :
    (induceIPSMycFree initialSomatic coreOSKMask).phase = phaseIPS ∧
    hasMycRiskBit (induceIPSMycFree initialSomatic coreOSKMask).factors = false := by
  decide

end BioBitIPS

/-! ============================================================
  ## Layer 7: Whole-Human Physiological & Homeostasis Model
  ============================================================ -/
namespace BioBitWholeHuman

abbrev SystemBits16 := BitVec 16

def sysNeuro     : SystemBits16 := 0x0001#16
def sysEndocrine : SystemBits16 := 0x0002#16
def sysImmune    : SystemBits16 := 0x0004#16
def sysCardio    : SystemBits16 := 0x0008#16
def sysRespir    : SystemBits16 := 0x0010#16
def sysMetab     : SystemBits16 := 0x0020#16
def sysDigest    : SystemBits16 := 0x0040#16
def sysMusculo   : SystemBits16 := 0x0080#16
def sysGenomeRep : SystemBits16 := 0x0100#16
def sysRenewal   : SystemBits16 := 0x0200#16
def sysThermal   : SystemBits16 := 0x0400#16
def sysCircadian : SystemBits16 := 0x0800#16

def coreLifeMask16 : SystemBits16 :=
  sysNeuro ||| sysEndocrine ||| sysImmune ||| sysCardio |||
  sysRespir ||| sysMetab ||| sysGenomeRep ||| sysThermal

def fullHealthyMask16 : SystemBits16 :=
  coreLifeMask16 ||| sysDigest ||| sysMusculo ||| sysRenewal ||| sysCircadian

abbrev PhysioBits8 := BitVec 8

def physO2OK           : PhysioBits8 := 0b00000001#8
def physEnergyOK       : PhysioBits8 := 0b00000010#8
def physImmuneBal      : PhysioBits8 := 0b00000100#8
def physParasymp       : PhysioBits8 := 0b00001000#8
def physStressSurge    : PhysioBits8 := 0b00010000#8
def physCellularStrain : PhysioBits8 := 0b00100000#8

def healthyPhysioMask8 : PhysioBits8 :=
  physO2OK ||| physEnergyOK ||| physImmuneBal ||| physParasymp

abbrev OrganismPhase2 := BitVec 2

def phaseBaseline      : OrganismPhase2 := 0b00#2
def phaseStressed      : OrganismPhase2 := 0b01#2
def phaseRecovering    : OrganismPhase2 := 0b10#2
def phaseCriticalGuard : OrganismPhase2 := 0b11#2

structure HumanBitState where
  subsystems : SystemBits16
  physio     : PhysioBits8
  phase      : OrganismPhase2
  stressLoad : Nat
  deriving Repr, DecidableEq, Inhabited

def hasAll16 (x mask : SystemBits16) : Bool :=
  (x &&& mask) == mask

def hasAll8 (x mask : PhysioBits8) : Bool :=
  (x &&& mask) == mask

def stressThreshold : Nat := 10
def recoveryStepAmount : Nat := 4

def applyLoadStep (st : HumanBitState) (deltaLoad : Nat) : HumanBitState :=
  let nextLoad := st.stressLoad + deltaLoad
  let nextPhys :=
    (st.physio ||| physStressSurge ||| physCellularStrain) &&& (~~~physParasymp)
  if decide (nextLoad ≥ stressThreshold) then
    { st with
        physio     := nextPhys
        phase      := phaseCriticalGuard
        stressLoad := nextLoad }
  else
    { st with
        physio     := nextPhys
        phase      := phaseStressed
        stressLoad := nextLoad }

def recoverStep (st : HumanBitState) : HumanBitState :=
  let reducedLoad := st.stressLoad - recoveryStepAmount
  let restoredPhys :=
    ((st.physio ||| healthyPhysioMask8) &&& (~~~physStressSurge)) &&& (~~~physCellularStrain)
  let restoredSub := st.subsystems ||| coreLifeMask16
  let nextPhase :=
    if decide (reducedLoad < stressThreshold) then phaseBaseline else phaseRecovering
  { subsystems := restoredSub
    physio     := restoredPhys
    phase      := nextPhase
    stressLoad := reducedLoad }

theorem recoverStep_clears_stress_flags (st : HumanBitState) :
    ((recoverStep st).physio &&& (physStressSurge ||| physCellularStrain)) = 0b00000000#8 := by
  unfold recoverStep physStressSurge physCellularStrain healthyPhysioMask8
    physO2OK physEnergyOK physImmuneBal physParasymp
  bv_decide

theorem recoverStep_restores_core_subsystems (st : HumanBitState) :
    hasAll16 (recoverStep st).subsystems coreLifeMask16 = true := by
  unfold recoverStep hasAll16 coreLifeMask16 sysNeuro sysEndocrine sysImmune
    sysCardio sysRespir sysMetab sysGenomeRep sysThermal
  bv_decide

theorem applyLoadStep_enters_critical_guard (st : HumanBitState) (deltaLoad : Nat)
    (hhigh : st.stressLoad + deltaLoad ≥ stressThreshold) :
    (applyLoadStep st deltaLoad).phase = phaseCriticalGuard := by
  simp [applyLoadStep, hhigh]

/-- (New) Below the threshold the phase is `Stressed`. -/
theorem applyLoadStep_stressed_below (st : HumanBitState) (deltaLoad : Nat)
    (hlow : st.stressLoad + deltaLoad < stressThreshold) :
    (applyLoadStep st deltaLoad).phase = phaseStressed := by
  have hnot : ¬ (st.stressLoad + deltaLoad ≥ stressThreshold) := by omega
  simp [applyLoadStep, hnot]

/-- (New) Load accounting is exact. -/
theorem applyLoadStep_load (st : HumanBitState) (deltaLoad : Nat) :
    (applyLoadStep st deltaLoad).stressLoad = st.stressLoad + deltaLoad := by
  unfold applyLoadStep
  split <;> rfl

/-- (New) Recovery never increases the load (Nat subtraction truncates at 0). -/
theorem recoverStep_load_le (st : HumanBitState) :
    (recoverStep st).stressLoad ≤ st.stressLoad := by
  show st.stressLoad - recoveryStepAmount ≤ st.stressLoad
  exact Nat.sub_le _ _

end BioBitWholeHuman

/-! ============================================================
  ## Layer 8: Delivery, Decay & Post-Therapy Outcome Evaluation
  ============================================================ -/
namespace BioBitDeliveryOutcome

abbrev DeliveryBits8 := BitVec 8

def delivEncapsulated : DeliveryBits8 := 0b00000001#8
def delivTargetHit    : DeliveryBits8 := 0b00000010#8
def delivUptakeDone   : DeliveryBits8 := 0b00000100#8
def delivPayloadOn    : DeliveryBits8 := 0b00001000#8

def fullDeliveryMask8 : DeliveryBits8 :=
  delivEncapsulated ||| delivTargetHit ||| delivUptakeDone ||| delivPayloadOn

def isDelivered8 (d : DeliveryBits8) : Bool :=
  (d &&& fullDeliveryMask8) == fullDeliveryMask8

def decayStep (d : DeliveryBits8) (residualUnits decayAmount : Nat) :
    DeliveryBits8 × Nat :=
  let nextResidual := residualUnits - decayAmount
  let nextDeliv :=
    if decide (nextResidual == 0) then d &&& (~~~delivPayloadOn) else d
  (nextDeliv, nextResidual)

abbrev OutcomeBits8 := BitVec 8

def outTargetCorrected  : OutcomeBits8 := 0b00000001#8
def outFunctionRestored : OutcomeBits8 := 0b00000010#8
def outNoPathology      : OutcomeBits8 := 0b00000100#8

def desiredOutcomeMask8 : OutcomeBits8 :=
  outTargetCorrected ||| outFunctionRestored ||| outNoPathology

def outcomeSatisfied8 (o : OutcomeBits8) : Bool :=
  (o &&& desiredOutcomeMask8) == desiredOutcomeMask8

theorem decayStep_residual_le (d : DeliveryBits8) (residualUnits decayAmount : Nat) :
    (decayStep d residualUnits decayAmount).2 ≤ residualUnits := by
  simp [decayStep, Nat.sub_le]

theorem decayStep_clears_payload_when_zero (d : DeliveryBits8) (residualUnits decayAmount : Nat)
    (hzero : residualUnits - decayAmount = 0) :
    ((decayStep d residualUnits decayAmount).1 &&& delivPayloadOn) = 0b00000000#8 := by
  simp [decayStep, hzero, delivPayloadOn] <;> bv_decide

/-- (New) Once the residual is exhausted the payload is no longer "delivered". -/
theorem decayStep_undelivers_when_zero (d : DeliveryBits8) (residualUnits decayAmount : Nat)
    (hzero : residualUnits - decayAmount = 0) :
    isDelivered8 (decayStep d residualUnits decayAmount).1 = false := by
  have h : (decayStep d residualUnits decayAmount).1 = d &&& (~~~delivPayloadOn) := by
    simp [decayStep, hzero]
  rw [h]
  unfold isDelivered8 fullDeliveryMask8 delivEncapsulated delivTargetHit
    delivUptakeDone delivPayloadOn
  bv_decide

/-- (New) A fully satisfied outcome mask is satisfied (sanity check). -/
theorem desiredOutcome_satisfies : outcomeSatisfied8 desiredOutcomeMask8 = true := by
  decide

end BioBitDeliveryOutcome

/-! ============================================================
  ## Layer 9: Staged Therapy Protocol & Polygenic Coupling
  ============================================================ -/
namespace BioBitTherapyDesign

open BioBitDeliveryOutcome
open BioBitPolygenic

abbrev ConditionBits8 := BitVec 8

def flagEligible       : ConditionBits8 := 0b00000001#8
def flagPreconditioned : ConditionBits8 := 0b00000010#8
def flagTargetReady    : ConditionBits8 := 0b00000100#8
def flagImmuneAlert    : ConditionBits8 := 0b00001000#8
def flagOffTargetAlert : ConditionBits8 := 0b00010000#8
def flagStabilized     : ConditionBits8 := 0b00100000#8
def flagIntenseMon     : ConditionBits8 := 0b01000000#8

def anySafetyAlertMask8    : ConditionBits8 := flagImmuneAlert ||| flagOffTargetAlert
def precondReqMask8        : ConditionBits8 := flagEligible ||| flagTargetReady
def interventionReqMask8 : ConditionBits8 :=
  flagEligible ||| flagPreconditioned ||| flagTargetReady

abbrev ProtocolStage2 := BitVec 2

def stageScreening      : ProtocolStage2 := 0b00#2
def stagePreconditioned : ProtocolStage2 := 0b01#2
def stageIntervened     : ProtocolStage2 := 0b10#2
def stageHold           : ProtocolStage2 := 0b11#2

structure TherapySpecState where
  conds     : ConditionBits8
  delivery  : DeliveryBits8
  outcome   : OutcomeBits8
  stage     : ProtocolStage2
  doseUnits : Nat
  deriving Repr, DecidableEq, Inhabited

def hasAll8 (x mask : ConditionBits8) : Bool :=
  (x &&& mask) == mask

def hasSafetyAlert (conds : ConditionBits8) : Bool :=
  (conds &&& anySafetyAlertMask8) != 0b00000000#8

/-- (BEHAVIOUR CHANGE, safety fix) The original cleared `anySafetyAlertMask8` (and
    `flagIntenseMon`) for the Low/Moderate/High tiers, so a *low* polygenic tier could
    erase an alert raised by an independent monitor. The tier now only ADDS flags;
    it never clears any. Escalated still raises `flagImmuneAlert`. -/
def applyPolygenicTierToConds (baseConds : ConditionBits8) (tier : RiskTier2) : ConditionBits8 :=
  if tier == tierEscalated then
    baseConds ||| flagTargetReady ||| flagIntenseMon ||| flagImmuneAlert
  else if tier == tierHigh then
    baseConds ||| flagTargetReady ||| flagIntenseMon
  else if tier == tierModerate then
    baseConds ||| flagTargetReady
  else
    baseConds

def triggerSafetyHold (st : TherapySpecState) : TherapySpecState :=
  { st with
      conds := st.conds ||| flagImmuneAlert
      stage := stageHold }

def advanceToPreconditioned (st : TherapySpecState) : TherapySpecState :=
  if st.stage == stageScreening && (!hasSafetyAlert st.conds) &&
      hasAll8 st.conds precondReqMask8 then
    { st with
        conds := st.conds ||| flagPreconditioned
        stage := stagePreconditioned }
  else
    triggerSafetyHold st

def executeInterventionStep (st : TherapySpecState) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8) : TherapySpecState :=
  let nextDeliv := st.delivery ||| delivMask
  if st.stage == stagePreconditioned && (!hasSafetyAlert st.conds) &&
      hasAll8 st.conds interventionReqMask8 && isDelivered8 nextDeliv then
    let nextOut := st.outcome ||| outMask
    let nextConds :=
      if outcomeSatisfied8 nextOut then st.conds ||| flagStabilized else st.conds
    { st with
        conds     := nextConds
        delivery  := nextDeliv
        outcome   := nextOut
        stage     := stageIntervened
        doseUnits := st.doseUnits + deltaDose }
  else
    { (triggerSafetyHold st) with delivery := nextDeliv }

/-- (Factored out so that proofs need not repeat the initial-state literal.) -/
def initState (initConds : ConditionBits8) : TherapySpecState :=
  { conds     := initConds
    delivery  := 0b00000000#8
    outcome   := 0b00000000#8
    stage     := stageScreening
    doseUnits := 0 }

def runTherapySpec (initConds : ConditionBits8) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8) : TherapySpecState :=
  executeInterventionStep (advanceToPreconditioned (initState initConds))
    deltaDose delivMask outMask

def runTherapyFromPolygenic (genotype highEffectMask : PolyBits16)
    (baseConds : ConditionBits8) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8) : TherapySpecState :=
  runTherapySpec
    (applyPolygenicTierToConds baseConds (diagnosePolygenicTier genotype highEffectMask))
    deltaDose delivMask outMask

theorem triggerSafetyHold_preserves_dose (st : TherapySpecState) :
    (triggerSafetyHold st).doseUnits = st.doseUnits := by
  rfl

/-- (New) A hold always carries an alert (the hold is self-consistent). -/
theorem triggerSafetyHold_has_alert (st : TherapySpecState) :
    hasSafetyAlert (triggerSafetyHold st).conds = true := by
  simp [triggerSafetyHold, hasSafetyAlert, anySafetyAlertMask8,
    flagImmuneAlert, flagOffTargetAlert] <;> bv_decide

theorem executeInterventionStep_no_dose_on_alert (st : TherapySpecState) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8)
    (halert : hasSafetyAlert st.conds = true) :
    (executeInterventionStep st deltaDose delivMask outMask).doseUnits = st.doseUnits ∧
    (executeInterventionStep st deltaDose delivMask outMask).stage = stageHold := by
  simp [executeInterventionStep, halert, triggerSafetyHold]

/-- (New) The tier coupling is monotone: it never clears an existing flag. -/
theorem applyPolygenicTier_never_clears :
    ∀ (b : ConditionBits8) (t : RiskTier2), (b &&& applyPolygenicTierToConds b t) = b := by
  decide +kernel

/-- (New) In particular an existing safety alert survives every tier. -/
theorem applyPolygenicTier_preserves_alert :
    ∀ (b : ConditionBits8) (t : RiskTier2),
      hasSafetyAlert b = true → hasSafetyAlert (applyPolygenicTierToConds b t) = true := by
  decide +kernel

theorem escalated_conds_have_alert (b : ConditionBits8) :
    hasSafetyAlert (applyPolygenicTierToConds b tierEscalated) = true := by
  simp [applyPolygenicTierToConds, hasSafetyAlert, anySafetyAlertMask8,
    flagImmuneAlert, flagOffTargetAlert, flagTargetReady, flagIntenseMon] <;> bv_decide

theorem advance_holds_on_alert (st : TherapySpecState)
    (halert : hasSafetyAlert st.conds = true) :
    hasSafetyAlert (advanceToPreconditioned st).conds = true ∧
    (advanceToPreconditioned st).stage = stageHold ∧
    (advanceToPreconditioned st).doseUnits = st.doseUnits := by
  have e : advanceToPreconditioned st = triggerSafetyHold st := by
    simp [advanceToPreconditioned, halert]
  rw [e]
  exact ⟨triggerSafetyHold_has_alert st, rfl, rfl⟩

theorem runFromPolygenic_escalated_holds (genotype highEffectMask : PolyBits16)
    (baseConds : ConditionBits8) (deltaDose : Nat)
    (delivMask : DeliveryBits8) (outMask : OutcomeBits8)
    (hesc : diagnosePolygenicTier genotype highEffectMask = tierEscalated) :
    (runTherapyFromPolygenic genotype highEffectMask baseConds deltaDose delivMask outMask).stage
      = stageHold ∧
    (runTherapyFromPolygenic genotype highEffectMask baseConds deltaDose delivMask outMask).doseUnits
      = 0 := by
  unfold runTherapyFromPolygenic runTherapySpec
  rw [hesc]
  have hAlert := escalated_conds_have_alert baseConds
  have hInit : hasSafetyAlert (initState (applyPolygenicTierToConds baseConds tierEscalated)).conds
      = true := hAlert
  obtain ⟨hA1, hA2, hA3⟩ := advance_holds_on_alert _ hInit
  have hExec := executeInterventionStep_no_dose_on_alert
    (advanceToPreconditioned (initState (applyPolygenicTierToConds baseConds tierEscalated)))
    deltaDose delivMask outMask hA1
  refine ⟨hExec.2, ?_⟩
  rw [hExec.1, hA3]
  rfl

theorem sample_polygenic_high_stabilized :
    (runTherapyFromPolygenic
      0b0000000011111111#16
      0b0000000000000000#16
      flagEligible
      5
      fullDeliveryMask8
      desiredOutcomeMask8).stage = stageIntervened ∧
    hasAll8 (runTherapyFromPolygenic
      0b0000000011111111#16
      0b0000000000000000#16
      flagEligible
      5
      fullDeliveryMask8
      desiredOutcomeMask8).conds
      (flagTargetReady ||| flagIntenseMon ||| flagStabilized) = true := by
  decide

/-- (New) The dose is exactly the requested amount on the happy path. -/
theorem sample_polygenic_high_dose :
    (runTherapyFromPolygenic
      0b0000000011111111#16
      0b0000000000000000#16
      flagEligible
      5
      fullDeliveryMask8
      desiredOutcomeMask8).doseUnits = 5 := by
  decide

/-- (New) Regression for the fixed bug: an alert in `baseConds` is not erased by a
    Low-tier genotype, so the run is held with zero dose. -/
theorem sample_low_tier_keeps_external_alert :
    (runTherapyFromPolygenic
      0b0000000000000000#16
      0b0000000000000000#16
      (flagEligible ||| flagOffTargetAlert)
      5
      fullDeliveryMask8
      desiredOutcomeMask8).stage = stageHold ∧
    (runTherapyFromPolygenic
      0b0000000000000000#16
      0b0000000000000000#16
      (flagEligible ||| flagOffTargetAlert)
      5
      fullDeliveryMask8
      desiredOutcomeMask8).doseUnits = 0 := by
  decide

end BioBitTherapyDesign
