/-
  License: Apache 2.0 / CC BY 4.0
  Author: Takeo Yamamoto

  Verified Mathematical Medicine - Production-Grade Prototype (sorry = 0)
  DNA -> Codon -> AminoAcid -> Protein -> Cell -> Protocol -> Protein Synthesis
  -> mRNA Vaccine Design -> Personalized mRNA Vaccine

  Lean 4 core only (no Mathlib dependency).
-/

namespace Bio

/-! ============================================================
  ## 0. Specification Layer
  ============================================================ -/

/-- State invariant specification with decidable runtime/kernel check. -/
class Spec (α : Type) where
  invariant : α → Prop
  decidableInvariant : ∀ a, Decidable (invariant a)

/-- Functional pipeline contract enforcing totality and determinism. -/
structure PipelineSpec (In Out : Type) where
  relation : In → Out → Prop
  total : ∀ i, ∃ o, relation i o
  deterministic : ∀ i o₁ o₂, relation i o₁ → relation i o₂ → o₁ = o₂

/-- Canonical `PipelineSpec` induced by a total deterministic function. -/
def PipelineSpec.ofFun {In Out : Type} (f : In → Out) : PipelineSpec In Out where
  relation i o := f i = o
  total i := ⟨f i, rfl⟩
  deterministic _ _ _ h₁ h₂ := Eq.trans (Eq.symm h₁) h₂

/-! ============================================================
  ## 1. DNA Bases & Reverse Complement
  ============================================================ -/

/-- Canonical DNA nucleotide bases. -/
inductive Base : Type
  | A | T | G | C
  deriving Repr, DecidableEq, Inhabited

/-- Ordered list of all four DNA bases. -/
def allBases : List Base := [Base.A, Base.T, Base.G, Base.C]

theorem allBases_length : allBases.length = 4 := rfl
theorem allBases_nodup : allBases.Nodup := by decide
theorem allBases_complete (b : Base) : b ∈ allBases := by cases b <;> decide

/-- Parses a single ASCII nucleotide character into a `Base`. -/
def charToBase : Char → Option Base
  | 'A' => some Base.A
  | 'T' => some Base.T
  | 'G' => some Base.G
  | 'C' => some Base.C
  | _   => none

/-- Formats a `Base` as its canonical uppercase character. -/
def baseToChar : Base → Char
  | Base.A => 'A'
  | Base.T => 'T'
  | Base.G => 'G'
  | Base.C => 'C'

/-- Watson-Crick base complement. -/
def complement : Base → Base
  | Base.A => Base.T
  | Base.T => Base.A
  | Base.G => Base.C
  | Base.C => Base.G

/-- Complements known DNA characters while preserving non-DNA characters. -/
def complementChar (c : Char) : Char :=
  match charToBase c with
  | some b => baseToChar (complement b)
  | none   => c

/-- Reverse-complements a character list. -/
def rcList (l : List Char) : List Char :=
  l.reverse.map complementChar

/-- Reverse-complements a DNA string. -/
def reverseComplement (s : String) : String :=
  String.ofList (rcList s.toList)

def IsDNAChar (c : Char) : Prop := ∃ b, charToBase c = some b
def IsDNAString (s : String) : Prop := ∀ c ∈ s.toList, IsDNAChar c

theorem complement_involutive (b : Base) : complement (complement b) = b := by
  cases b <;> rfl

theorem complement_ne_self (b : Base) : complement b ≠ b := by
  cases b <;> decide

theorem complement_injective {a b : Base} (h : complement a = complement b) : a = b := by
  have := congrArg complement h
  rwa [complement_involutive, complement_involutive] at this

theorem complement_surjective (b : Base) : ∃ a, complement a = b :=
  ⟨complement b, complement_involutive b⟩

theorem complement_bijective : Function.Bijective complement :=
  ⟨complement_injective, complement_surjective⟩

theorem charToBase_baseToChar (b : Base) :
    charToBase (baseToChar b) = some b := by
  cases b <;> rfl

theorem eq_baseToChar_of_charToBase {c : Char} {b : Base}
    (h : charToBase c = some b) : c = baseToChar b := by
  unfold charToBase at h
  split at h <;> simp_all [baseToChar]

theorem complementChar_baseToChar (b : Base) :
    complementChar (baseToChar b) = baseToChar (complement b) := by
  simp [complementChar, charToBase_baseToChar]

theorem complementChar_of_not_dna {c : Char} (h : charToBase c = none) :
    complementChar c = c := by
  simp [complementChar, h]

theorem complementChar_involutive {c : Char} (hc : IsDNAChar c) :
    complementChar (complementChar c) = c := by
  obtain ⟨b, hb⟩ := hc
  have hc' : c = baseToChar b := eq_baseToChar_of_charToBase hb
  subst hc'
  rw [complementChar_baseToChar, complementChar_baseToChar, complement_involutive]

theorem rcList_length (l : List Char) : (rcList l).length = l.length := by
  simp [rcList]

theorem rcList_involutive (l : List Char) (h : ∀ c ∈ l, IsDNAChar c) :
    rcList (rcList l) = l := by
  have key : l.map (fun c => complementChar (complementChar c)) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : complementChar (complementChar x) = x :=
        complementChar_involutive (h x (by simp))
      have hxs := ih (fun c hc => h c (by simp [hc]))
      simp [hx, hxs]
  unfold rcList
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def, key]

theorem reverseComplement_involutive (s : String) (h : IsDNAString s) :
    reverseComplement (reverseComplement s) = s := by
  have key := rcList_involutive s.toList h
  simp [reverseComplement, key]

theorem reverseComplement_length (s : String) :
    (reverseComplement s).length = s.length := by
  simp [reverseComplement, rcList]

/-! ============================================================
  ## 2. Codons
  ============================================================ -/

/-- Three-base DNA codon in 5' -> 3' orientation. -/
structure Codon where
  b1 : Base
  b2 : Base
  b3 : Base
  deriving Repr, DecidableEq, Inhabited

/-- Parses a 3-character DNA string into a `Codon`. -/
def stringToCodon (s : String) : Option Codon :=
  match s.toList.map charToBase with
  | [some b1, some b2, some b3] => some ⟨b1, b2, b3⟩
  | _ => none

/-- Formats a `Codon` as a 3-character DNA string. -/
def codonToString (c : Codon) : String :=
  String.ofList [baseToChar c.b1, baseToChar c.b2, baseToChar c.b3]

/-- Reverse complement of a codon (antiparallel 5' -> 3' reading). -/
def codonRC (c : Codon) : Codon :=
  ⟨complement c.b3, complement c.b2, complement c.b1⟩

/-- Complete enumeration of all 64 codons. -/
def allCodons : List Codon :=
  allBases.flatMap fun b1 =>
    allBases.flatMap fun b2 =>
      allBases.map fun b3 => ⟨b1, b2, b3⟩

theorem allCodons_length : allCodons.length = 64 := by decide
theorem allCodons_nodup : allCodons.Nodup := by decide
theorem allCodons_complete (c : Codon) : c ∈ allCodons := by
  cases c with | mk b1 b2 b3 => cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem stringToCodon_codonToString (c : Codon) :
    stringToCodon (codonToString c) = some c := by
  cases c with
  | mk b1 b2 b3 =>
    cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem stringToCodon_none_of_length {s : String} (h : s.toList.length ≠ 3) :
    stringToCodon s = none := by
  unfold stringToCodon
  have hlen : (s.toList.map charToBase).length ≠ 3 := by simpa using h
  split
  · rename_i b1 b2 b3 heq
    rw [heq] at hlen
    exact absurd rfl hlen
  · rfl

theorem codonRC_involutive (c : Codon) : codonRC (codonRC c) = c := by
  cases c with
  | mk b1 b2 b3 =>
    simp [codonRC, complement_involutive]

theorem codonRC_ATG : codonRC ⟨Base.A, Base.T, Base.G⟩ = ⟨Base.C, Base.A, Base.T⟩ := rfl

/-! ============================================================
  ## 3. Standard Genetic Code (64 Codons)
  ============================================================ -/

/-- Canonical 20 proteinogenic amino acids. -/
inductive AminoAcid : Type
  | Ala | Arg | Asn | Asp | Cys
  | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro
  | Ser | Thr | Trp | Tyr | Val
  deriving Repr, DecidableEq, Inhabited

/-- Standard genetic code mapping DNA codons to amino acids (`none` for stop codons). -/
def codonToAA : Codon → Option AminoAcid
  | ⟨Base.T, Base.T, Base.T⟩ => some AminoAcid.Phe
  | ⟨Base.T, Base.T, Base.C⟩ => some AminoAcid.Phe
  | ⟨Base.T, Base.T, Base.A⟩ => some AminoAcid.Leu
  | ⟨Base.T, Base.T, Base.G⟩ => some AminoAcid.Leu
  | ⟨Base.T, Base.C, Base.T⟩ => some AminoAcid.Ser
  | ⟨Base.T, Base.C, Base.C⟩ => some AminoAcid.Ser
  | ⟨Base.T, Base.C, Base.A⟩ => some AminoAcid.Ser
  | ⟨Base.T, Base.C, Base.G⟩ => some AminoAcid.Ser
  | ⟨Base.T, Base.A, Base.T⟩ => some AminoAcid.Tyr
  | ⟨Base.T, Base.A, Base.C⟩ => some AminoAcid.Tyr
  | ⟨Base.T, Base.A, Base.A⟩ => none
  | ⟨Base.T, Base.A, Base.G⟩ => none
  | ⟨Base.T, Base.G, Base.T⟩ => some AminoAcid.Cys
  | ⟨Base.T, Base.G, Base.C⟩ => some AminoAcid.Cys
  | ⟨Base.T, Base.G, Base.A⟩ => none
  | ⟨Base.T, Base.G, Base.G⟩ => some AminoAcid.Trp
  | ⟨Base.C, Base.T, Base.T⟩ => some AminoAcid.Leu
  | ⟨Base.C, Base.T, Base.C⟩ => some AminoAcid.Leu
  | ⟨Base.C, Base.T, Base.A⟩ => some AminoAcid.Leu
  | ⟨Base.C, Base.T, Base.G⟩ => some AminoAcid.Leu
  | ⟨Base.C, Base.C, Base.T⟩ => some AminoAcid.Pro
  | ⟨Base.C, Base.C, Base.C⟩ => some AminoAcid.Pro
  | ⟨Base.C, Base.C, Base.A⟩ => some AminoAcid.Pro
  | ⟨Base.C, Base.C, Base.G⟩ => some AminoAcid.Pro
  | ⟨Base.C, Base.A, Base.T⟩ => some AminoAcid.His
  | ⟨Base.C, Base.A, Base.C⟩ => some AminoAcid.His
  | ⟨Base.C, Base.A, Base.A⟩ => some AminoAcid.Gln
  | ⟨Base.C, Base.A, Base.G⟩ => some AminoAcid.Gln
  | ⟨Base.C, Base.G, Base.T⟩ => some AminoAcid.Arg
  | ⟨Base.C, Base.G, Base.C⟩ => some AminoAcid.Arg
  | ⟨Base.C, Base.G, Base.A⟩ => some AminoAcid.Arg
  | ⟨Base.C, Base.G, Base.G⟩ => some AminoAcid.Arg
  | ⟨Base.A, Base.T, Base.T⟩ => some AminoAcid.Ile
  | ⟨Base.A, Base.T, Base.C⟩ => some AminoAcid.Ile
  | ⟨Base.A, Base.T, Base.A⟩ => some AminoAcid.Ile
  | ⟨Base.A, Base.T, Base.G⟩ => some AminoAcid.Met
  | ⟨Base.A, Base.C, Base.T⟩ => some AminoAcid.Thr
  | ⟨Base.A, Base.C, Base.C⟩ => some AminoAcid.Thr
  | ⟨Base.A, Base.C, Base.A⟩ => some AminoAcid.Thr
  | ⟨Base.A, Base.C, Base.G⟩ => some AminoAcid.Thr
  | ⟨Base.A, Base.A, Base.T⟩ => some AminoAcid.Asn
  | ⟨Base.A, Base.A, Base.C⟩ => some AminoAcid.Asn
  | ⟨Base.A, Base.A, Base.A⟩ => some AminoAcid.Lys
  | ⟨Base.A, Base.A, Base.G⟩ => some AminoAcid.Lys
  | ⟨Base.A, Base.G, Base.T⟩ => some AminoAcid.Ser
  | ⟨Base.A, Base.G, Base.C⟩ => some AminoAcid.Ser
  | ⟨Base.A, Base.G, Base.A⟩ => some AminoAcid.Arg
  | ⟨Base.A, Base.G, Base.G⟩ => some AminoAcid.Arg
  | ⟨Base.G, Base.T, Base.T⟩ => some AminoAcid.Val
  | ⟨Base.G, Base.T, Base.C⟩ => some AminoAcid.Val
  | ⟨Base.G, Base.T, Base.A⟩ => some AminoAcid.Val
  | ⟨Base.G, Base.T, Base.G⟩ => some AminoAcid.Val
  | ⟨Base.G, Base.C, Base.T⟩ => some AminoAcid.Ala
  | ⟨Base.G, Base.C, Base.C⟩ => some AminoAcid.Ala
  | ⟨Base.G, Base.C, Base.A⟩ => some AminoAcid.Ala
  | ⟨Base.G, Base.C, Base.G⟩ => some AminoAcid.Ala
  | ⟨Base.G, Base.A, Base.T⟩ => some AminoAcid.Asp
  | ⟨Base.G, Base.A, Base.C⟩ => some AminoAcid.Asp
  | ⟨Base.G, Base.A, Base.A⟩ => some AminoAcid.Glu
  | ⟨Base.G, Base.A, Base.G⟩ => some AminoAcid.Glu
  | ⟨Base.G, Base.G, Base.T⟩ => some AminoAcid.Gly
  | ⟨Base.G, Base.G, Base.C⟩ => some AminoAcid.Gly
  | ⟨Base.G, Base.G, Base.A⟩ => some AminoAcid.Gly
  | ⟨Base.G, Base.G, Base.G⟩ => some AminoAcid.Gly

/-- Canonical start codon (`ATG`). -/
def startCodon : Codon := ⟨Base.A, Base.T, Base.G⟩

/-- Predicate identifying the three standard stop codons (`TAA`, `TAG`, `TGA`). -/
def IsStopCodon (c : Codon) : Prop :=
  c = ⟨Base.T, Base.A, Base.A⟩ ∨
  c = ⟨Base.T, Base.A, Base.G⟩ ∨
  c = ⟨Base.T, Base.G, Base.A⟩

/-- Default stop codon (`TAA`). -/
def stopCodon : Codon := ⟨Base.T, Base.A, Base.A⟩

def allStopCodons : List Codon :=
  [⟨Base.T, Base.A, Base.A⟩, ⟨Base.T, Base.A, Base.G⟩, ⟨Base.T, Base.G, Base.A⟩]

theorem allStopCodons_length : allStopCodons.length = 3 := rfl

theorem codonToAA_start : codonToAA startCodon = some AminoAcid.Met := rfl
theorem codonToAA_stop_TAA : codonToAA ⟨Base.T, Base.A, Base.A⟩ = none := rfl
theorem codonToAA_stop_TAG : codonToAA ⟨Base.T, Base.A, Base.G⟩ = none := rfl
theorem codonToAA_stop_TGA : codonToAA ⟨Base.T, Base.G, Base.A⟩ = none := rfl

theorem codonToAA_eq_none_iff (c : Codon) : codonToAA c = none ↔ IsStopCodon c := by
  cases c with
  | mk b1 b2 b3 =>
    cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem codonToAA_isSome {c : Codon} (h : ¬ IsStopCodon c) :
    ∃ a, codonToAA c = some a := by
  cases hc : codonToAA c with
  | none => exact absurd ((codonToAA_eq_none_iff c).mp hc) h
  | some a => exact ⟨a, rfl⟩

theorem codonToAA_eq_Met_iff (c : Codon) :
    codonToAA c = some AminoAcid.Met ↔ c = startCodon := by
  cases c with
  | mk b1 b2 b3 =>
    cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem codonToAA_not_injective :
    ∃ c₁ c₂ : Codon, c₁ ≠ c₂ ∧ codonToAA c₁ = codonToAA c₂ :=
  ⟨⟨Base.T, Base.T, Base.T⟩, ⟨Base.T, Base.T, Base.C⟩, by decide, by decide⟩

theorem allCodons_stop_count :
    (allCodons.filter fun c => codonToAA c = none).length = 3 := by decide

theorem allCodons_sense_count :
    (allCodons.filter fun c => (codonToAA c).isSome).length = 61 := by decide

theorem allAminoAcids_covered (a : AminoAcid) : ∃ c, codonToAA c = some a := by
  cases a
  · exact ⟨⟨Base.G, Base.C, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.C, Base.G, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.A, Base.A, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.G, Base.A, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.T, Base.G, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.C, Base.A, Base.A⟩, rfl⟩
  · exact ⟨⟨Base.G, Base.A, Base.A⟩, rfl⟩
  · exact ⟨⟨Base.G, Base.G, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.C, Base.A, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.A, Base.T, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.C, Base.T, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.A, Base.A, Base.A⟩, rfl⟩
  · exact ⟨⟨Base.A, Base.T, Base.G⟩, rfl⟩
  · exact ⟨⟨Base.T, Base.T, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.C, Base.C, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.T, Base.C, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.A, Base.C, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.T, Base.G, Base.G⟩, rfl⟩
  · exact ⟨⟨Base.T, Base.A, Base.T⟩, rfl⟩
  · exact ⟨⟨Base.G, Base.T, Base.T⟩, rfl⟩

theorem codonToAA_spot_checks :
    codonToAA ⟨Base.T, Base.T, Base.T⟩ = some AminoAcid.Phe ∧
    codonToAA ⟨Base.G, Base.C, Base.T⟩ = some AminoAcid.Ala ∧
    codonToAA ⟨Base.A, Base.A, Base.A⟩ = some AminoAcid.Lys ∧
    codonToAA ⟨Base.G, Base.G, Base.G⟩ = some AminoAcid.Gly ∧
    codonToAA ⟨Base.T, Base.G, Base.G⟩ = some AminoAcid.Trp := by
  decide

/-! ============================================================
  ## 4. Protein & GC Metrics
  ============================================================ -/

/-- Functional classification of synthesized proteins. -/
inductive ProteinRole : Type
  | Structural | Enzyme | Transcription | Signal
  deriving Repr, DecidableEq, Inhabited

/-- Amino acid sequence tagged with its functional role. -/
structure Protein where
  seq : List AminoAcid
  role : ProteinRole
  deriving Repr, DecidableEq, Inhabited

/-- Number of G/C bases in a single codon (`0..3`). -/
def gcOfCodon (c : Codon) : Nat :=
  (if c.b1 = Base.G ∨ c.b1 = Base.C then 1 else 0) +
  (if c.b2 = Base.G ∨ c.b2 = Base.C then 1 else 0) +
  (if c.b3 = Base.G ∨ c.b3 = Base.C then 1 else 0)

theorem gcOfCodon_le_three (c : Codon) : gcOfCodon c ≤ 3 := by
  unfold gcOfCodon
  by_cases h1 : c.b1 = Base.G ∨ c.b1 = Base.C <;>
  by_cases h2 : c.b2 = Base.G ∨ c.b2 = Base.C <;>
  by_cases h3 : c.b3 = Base.G ∨ c.b3 = Base.C <;>
  simp [h1, h2, h3]

/-- Total G/C base count across a list of codons. -/
def countGC : List Codon → Nat
  | [] => 0
  | c :: rest => gcOfCodon c + countGC rest

theorem countGC_le (codons : List Codon) : countGC codons ≤ codons.length * 3 := by
  induction codons with
  | nil => simp [countGC]
  | cons c rest ih =>
    simp only [countGC, List.length_cons]
    have h := gcOfCodon_le_three c
    omega

/-- GC content expressed in per-mille (`0..1000`). -/
def gcContentPerMille (codons : List Codon) : Nat :=
  if codons.length = 0 then 0 else countGC codons * 1000 / (codons.length * 3)

theorem gcContent_bounded (codons : List Codon) :
    gcContentPerMille codons ≤ 1000 := by
  unfold gcContentPerMille
  split
  · simp
  · rename_i h
    have hle := countGC_le codons
    have hpos : 0 < codons.length * 3 := by
      have hlen : 0 < codons.length := Nat.pos_of_ne_zero h
      omega
    calc countGC codons * 1000 / (codons.length * 3)
        ≤ (codons.length * 3) * 1000 / (codons.length * 3) := by
          apply Nat.div_le_div_right
          exact Nat.mul_le_mul_right 1000 hle
      _ = 1000 := by
          rw [Nat.mul_comm, Nat.mul_div_cancel _ hpos]

def isOptimalCodonFor (target : AminoAcid) (c : Codon) : Prop :=
  codonToAA c = some target ∧
  ∀ c', codonToAA c' = some target → gcContentPerMille [c'] ≤ gcContentPerMille [c]

/-! ============================================================
  ## 5. Cell & Protocols
  ============================================================ -/

inductive CellState : Type
  | Stem | IPS | Direct | Differentiated
  deriving Repr, DecidableEq, Inhabited

structure Cell where
  proteins : List Protein
  state : CellState
  deriving Repr, Inhabited

/-- Any cell in `CellState.IPS` must express at least one `Transcription` factor. -/
def CellInvariant (c : Cell) : Prop :=
  c.state = CellState.IPS → ∃ pr ∈ c.proteins, pr.role = ProteinRole.Transcription

instance : Spec Cell where
  invariant := CellInvariant
  decidableInvariant := fun c => by
    unfold CellInvariant
    infer_instance

structure Protocol where
  name : String
  requiredRoles : List ProteinRole
  targetState : CellState
  deriving Repr

/-- Checks whether a cell contains all protein roles required by a protocol. -/
def CanApply (p : Protocol) (c : Cell) : Prop :=
  ∀ r ∈ p.requiredRoles, ∃ pr ∈ c.proteins, pr.role = r

def canApplyB (p : Protocol) (c : Cell) : Bool :=
  p.requiredRoles.all fun r => c.proteins.any fun pr => decide (pr.role = r)

theorem canApplyB_iff (p : Protocol) (c : Cell) :
    canApplyB p c = true ↔ CanApply p c := by
  simp [canApplyB, CanApply]

instance (p : Protocol) (c : Cell) : Decidable (CanApply p c) :=
  decidable_of_iff _ (canApplyB_iff p c)

def IPSProtocol : Protocol :=
  { name := "iPS Induction", requiredRoles := [ProteinRole.Transcription], targetState := CellState.IPS }

def DirectProtocol : Protocol :=
  { name := "Direct Conversion", requiredRoles := [ProteinRole.Signal], targetState := CellState.Direct }

theorem canApply_of_no_roles (p : Protocol) (c : Cell) (h : p.requiredRoles = []) :
    CanApply p c := by
  intro r hr; rw [h] at hr; cases hr

theorem canApply_of_subset {p q : Protocol} {c : Cell}
    (hsub : p.requiredRoles ⊆ q.requiredRoles) (h : CanApply q c) : CanApply p c := by
  intro r hr; exact h r (hsub hr)

theorem canApply_mono {p : Protocol} {c c' : Cell}
    (hsub : c.proteins ⊆ c'.proteins) (h : CanApply p c) : CanApply p c' := by
  intro r hr
  obtain ⟨pr, hpr, hrole⟩ := h r hr
  exact ⟨pr, hsub hpr, hrole⟩

theorem canApply_IPS_iff (c : Cell) :
    CanApply IPSProtocol c ↔ ∃ pr ∈ c.proteins, pr.role = ProteinRole.Transcription := by
  constructor
  · intro h; exact h ProteinRole.Transcription (by simp [IPSProtocol])
  · rintro ⟨pr, hpr, hrole⟩ r hr
    have hr' : r = ProteinRole.Transcription := by simpa [IPSProtocol] using hr
    subst hr'; exact ⟨pr, hpr, hrole⟩

theorem canApply_Direct_iff (c : Cell) :
    CanApply DirectProtocol c ↔ ∃ pr ∈ c.proteins, pr.role = ProteinRole.Signal := by
  constructor
  · intro h; exact h ProteinRole.Signal (by simp [DirectProtocol])
  · rintro ⟨pr, hpr, hrole⟩ r hr
    have hr' : r = ProteinRole.Signal := by simpa [DirectProtocol] using hr
    subst hr'; exact ⟨pr, hpr, hrole⟩

theorem not_canApply_IPS_of_empty (s : CellState) :
    ¬ CanApply IPSProtocol ⟨[], s⟩ := by
  intro h
  obtain ⟨pr, hpr, _⟩ := h ProteinRole.Transcription (by simp [IPSProtocol])
  simp at hpr

theorem IPS_ne_Direct_target : IPSProtocol.targetState ≠ DirectProtocol.targetState := by decide

/-- Transitions a cell's state under a verified applicable protocol. -/
def applyProtocol (p : Protocol) (c : Cell) (_h : CanApply p c) : Cell :=
  { proteins := c.proteins, state := p.targetState }

theorem applyProtocol_IPS_preserves (c : Cell) (h : CanApply IPSProtocol c) :
    Cel
