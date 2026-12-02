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
    CellInvariant (applyProtocol IPSProtocol c h) := by
  intro _
  exact (canApply_IPS_iff c).mp h

theorem applyProtocol_Direct_preserves (c : Cell) (h : CanApply DirectProtocol c) :
    CellInvariant (applyProtocol DirectProtocol c h) := by
  intro hstate
  simp [applyProtocol] at hstate

theorem applyProtocol_state (p : Protocol) (c : Cell) (h : CanApply p c) :
    (applyProtocol p c h).state = p.targetState := rfl

theorem applyProtocol_proteins (p : Protocol) (c : Cell) (h : CanApply p c) :
    (applyProtocol p c h).proteins = c.proteins := rfl

theorem canApply_applyProtocol (p q : Protocol) (c : Cell) (h : CanApply p c)
    (hq : CanApply q c) : CanApply q (applyProtocol p c h) := hq

theorem applyProtocol_idempotent (p : Protocol) (c : Cell) (h : CanApply p c)
    (h' : CanApply p (applyProtocol p c h)) :
    applyProtocol p (applyProtocol p c h) h' = applyProtocol p c h := rfl

theorem applyProtocol_comp_state (p q : Protocol) (c : Cell) (hp : CanApply p c)
    (hq : CanApply q (applyProtocol p c hp)) :
    (applyProtocol q (applyProtocol p c hp) hq).state = q.targetState := rfl

def oct4 : Protein := { seq := [], role := ProteinRole.Transcription }
def somaticCell : Cell := { proteins := [oct4], state := CellState.Differentiated }

theorem somatic_canApply_IPS : CanApply IPSProtocol somaticCell :=
  (canApplyB_iff _ _).mp (by decide)

theorem somatic_to_IPS :
    (applyProtocol IPSProtocol somaticCell somatic_canApply_IPS).state = CellState.IPS := rfl

theorem somatic_IPS_invariant :
    CellInvariant (applyProtocol IPSProtocol somaticCell somatic_canApply_IPS) :=
  applyProtocol_IPS_preserves somaticCell somatic_canApply_IPS

/-! ============================================================
  ## 6. Transcription & Protein Synthesis
  ============================================================ -/

inductive RNABase : Type
  | A | U | G | C
  deriving Repr, DecidableEq, Inhabited

def dnaToRNA : Base → RNABase
  | Base.A => RNABase.A
  | Base.T => RNABase.U
  | Base.G => RNABase.G
  | Base.C => RNABase.C

def rnaToDNA : RNABase → Base
  | RNABase.A => Base.A
  | RNABase.U => Base.T
  | RNABase.G => Base.G
  | RNABase.C => Base.C

/-- Transcribes DNA bases (`T -> U`) while preserving non-DNA characters. -/
def transcribe (s : String) : String :=
  String.ofList <| s.toList.map fun c =>
    match charToBase c with
    | some b =>
        match dnaToRNA b with
        | RNABase.A => 'A'
        | RNABase.U => 'U'
        | RNABase.G => 'G'
        | RNABase.C => 'C'
    | none => c

structure RNACodon where
  b1 : RNABase
  b2 : RNABase
  b3 : RNABase
  deriving Repr, DecidableEq

def codonTranscribe (c : Codon) : RNACodon :=
  ⟨dnaToRNA c.b1, dnaToRNA c.b2, dnaToRNA c.b3⟩

def codonReverseTranscribe (c : RNACodon) : Codon :=
  ⟨rnaToDNA c.b1, rnaToDNA c.b2, rnaToDNA c.b3⟩

def rnaCodonToAA (c : RNACodon) : Option AminoAcid :=
  codonToAA (codonReverseTranscribe c)

structure TranslationResult where
  seq : List AminoAcid
  terminated : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Translates codons up to the first stop codon (`terminated = true` on stop). -/
def translateCodons : List Codon → TranslationResult
  | [] => { seq := [], terminated := false }
  | c :: rest =>
      match codonToAA c with
      | none => { seq := [], terminated := true }
      | some aa =>
          let r := translateCodons rest
          { seq := aa :: r.seq, terminated := r.terminated }

/-- Materializes a `Protein` only when translation terminated cleanly. -/
def synthesizeProtein (r : TranslationResult) (role : ProteinRole) : Option Protein :=
  if r.terminated then some { seq := r.seq, role := role } else none

def dnaToProtein (codons : List Codon) (role : ProteinRole) : Option Protein :=
  synthesizeProtein (translateCodons codons) role

def mRNAStability (codons : List Codon) : Nat := gcContentPerMille codons

theorem mRNAStability_eq_gc (codons : List Codon) :
    mRNAStability codons = gcContentPerMille codons := rfl

theorem mRNAStability_bounded (codons : List Codon) :
    mRNAStability codons ≤ 1000 := gcContent_bounded codons

def isEfficient (codons : List Codon) : Prop :=
  codons ≠ [] ∧ (translateCodons codons).terminated = true

theorem dnaToRNA_roundtrip (b : Base) : rnaToDNA (dnaToRNA b) = b := by
  cases b <;> rfl

theorem transcribe_T_to_U : dnaToRNA Base.T = RNABase.U := rfl

theorem codonTranscribe_roundtrip (c : Codon) :
    codonReverseTranscribe (codonTranscribe c) = c := by
  cases c with
  | mk b1 b2 b3 =>
    simp [codonTranscribe, codonReverseTranscribe, dnaToRNA_roundtrip]

theorem rnaCodonToAA_eq (c : Codon) :
    rnaCodonToAA (codonTranscribe c) = codonToAA c := rfl

theorem translate_nil : translateCodons [] = { seq := [], terminated := false } := rfl

theorem translate_stop_single :
    translateCodons [stopCodon] = { seq := [], terminated := true } := rfl

theorem translate_stop_head (rest : List Codon) :
    (translateCodons (stopCodon :: rest)).terminated = true := rfl

theorem translate_stop_head_seq (rest : List Codon) :
    (translateCodons (stopCodon :: rest)).seq = [] := rfl

theorem translate_not_terminated_of_no_stop (codons : List Codon)
    (h : ∀ c ∈ codons, ¬ IsStopCodon c) :
    (translateCodons codons).terminated = false := by
  induction codons with
  | nil => rfl
  | cons c rest ih =>
      have hc : ¬ IsStopCodon c := h c (by simp)
      have hrest : ∀ c' ∈ rest, ¬ IsStopCodon c' := fun c' hc' => h c' (by simp [hc'])
      have hAA : codonToAA c ≠ none := by
        intro hnone
        exact hc ((codonToAA_eq_none_iff c).mp hnone)
      simp [translateCodons, hAA, ih hrest]

theorem translate_length_le (codons : List Codon) :
    (translateCodons codons).seq.length ≤ codons.length := by
  induction codons with
  | nil => simp [translateCodons]
  | cons c rest ih =>
      cases hc : codonToAA c with
      | none => simp [translateCodons, hc]
      | some aa =>
          simp [translateCodons, hc]
          exact Nat.le_succ_of_le ih

theorem synthesize_none_of_not_terminated (r : TranslationResult)
    (h : r.terminated = false) (role : ProteinRole) :
    synthesizeProtein r role = none := by
  simp [synthesizeProtein, h]

theorem synthesize_some_of_terminated (r : TranslationResult)
    (h : r.terminated = true) (role : ProteinRole) :
    synthesizeProtein r role = some { seq := r.seq, role := role } := by
  simp [synthesizeProtein, h]

theorem dnaToProtein_some_of_stop (codons : List Codon) (role : ProteinRole)
    (h : codons ≠ [] ∧ (translateCodons codons).terminated = true) :
    ∃ p, dnaToProtein codons role = some p := by
  simp [dnaToProtein, synthesizeProtein, h.2]

theorem synthesize_seq (r : TranslationResult) (role : ProteinRole)
    (h : r.terminated = true) :
    (synthesizeProtein r role).map (fun p => p.seq) = some r.seq := by
  simp [synthesizeProtein, h]

theorem synthesize_role (r : TranslationResult) (role : ProteinRole)
    (h : r.terminated = true) :
    (synthesizeProtein r role).map (fun p => p.role) = some role := by
  simp [synthesizeProtein, h]

theorem pipeline_sound (codons : List Codon) (role : ProteinRole) (p : Protein)
    (h : dnaToProtein codons role = some p) :
    p.seq = (translateCodons codons).seq ∧ p.role = role ∧ (translateCodons codons).terminated = true := by
  unfold dnaToProtein synthesizeProtein at h
  split at h
  · injection h with hseq hrole
    exact ⟨hseq, hrole, by assumption⟩
  · simp at h

theorem pipeline_complete (codons : List Codon) (role : ProteinRole)
    (h : (translateCodons codons).terminated = true) :
    ∃ p, dnaToProtein codons role = some p ∧ p.seq = (translateCodons codons).seq := by
  exact ⟨{ seq := (translateCodons codons).seq, role := role }, by simp [dnaToProtein, synthesizeProtein, h], rfl⟩

theorem dnaToProtein_decidable (codons : List Codon) (role : ProteinRole) :
    (dnaToProtein codons role).isSome ↔ (translateCodons codons).terminated = true := by
  constructor
  · intro h
    unfold dnaToProtein synthesizeProtein at h
    split at h
    · assumption
    · simp at h
  · intro h
    unfold dnaToProtein synthesizeProtein
    simp [h]

def exampleCodons : List Codon :=
  [⟨Base.A, Base.T, Base.G⟩, ⟨Base.G, Base.C, Base.T⟩, ⟨Base.T, Base.A, Base.A⟩]

theorem example_translate :
    translateCodons exampleCodons =
      { seq := [AminoAcid.Met, AminoAcid.Ala], terminated := true } := rfl

theorem example_synthesize :
    dnaToProtein exampleCodons ProteinRole.Enzyme =
      some { seq := [AminoAcid.Met, AminoAcid.Ala], role := ProteinRole.Enzyme } := rfl

theorem example_transcribe :
    transcribe "ATGGCTTAA" = "AUGGCUUAA" := by decide

theorem example_gc_content :
    gcContentPerMille exampleCodons = 444 := by decide

theorem example_stability :
    mRNAStability exampleCodons = 444 := by decide

theorem example_pipeline_sound :
    ∀ p, dnaToProtein exampleCodons ProteinRole.Enzyme = some p →
      p.seq = [AminoAcid.Met, AminoAcid.Ala] := by
  intro p h
  exact (pipeline_sound exampleCodons ProteinRole.Enzyme p h).1

/-! ============================================================
  ## 7. Reverse Translation & mRNA Vaccine Design
  ============================================================ -/

/-- All codons encoding a given amino acid. -/
def codonsFor (a : AminoAcid) : List Codon :=
  allCodons.filter fun c => codonToAA c = some a

theorem codonsFor_nonempty (a : AminoAcid) : (codonsFor a).length > 0 := by
  unfold codonsFor
  obtain ⟨c, hc⟩ := allAminoAcids_covered a
  have hcIn : c ∈ allCodons.filter (fun c => codonToAA c = some a) := by
    simp [hc, allCodons_complete c]
  exact List.length_pos_of_mem hcIn

/-- Selects a codon with maximum single-codon GC content from a non-empty list. -/
def maxGCCodon : List Codon → Option Codon
  | [] => none
  | [c] => some c
  | c :: r :: rest =>
      match maxGCCodon (r :: rest) with
      | none => some c
      | some m => if gcContentPerMille [c] ≥ gcContentPerMille [m] then some c else some m

theorem maxGCCodon_mem {l : List Codon} {m : Codon}
    (h : maxGCCodon l = some m) : m ∈ l := by
  induction l generalizing m with
  | nil => simp [maxGCCodon] at h
  | cons c rest ih =>
      cases rest with
      | nil =>
          simp [maxGCCodon] at h
          subst h
          simp
      | cons r rest' =>
          simp only [maxGCCodon] at h
          cases hrec : maxGCCodon (r :: rest') with
          | none =>
              rw [hrec] at h
              simp at h
              subst h
              simp
          | some m' =>
              rw [hrec] at h
              by_cases hge : gcContentPerMille [c] ≥ gcContentPerMille [m']
              · simp [hge] at h
                subst h
                simp
              · simp [hge] at h
                subst h
                exact List.mem_cons_of_mem c (ih hrec)

theorem maxGCCodon_is_max {l : List Codon} {m : Codon} {x : Codon}
    (hm : maxGCCodon l = some m) (hx : x ∈ l) :
    gcContentPerMille [x] ≤ gcContentPerMille [m] := by
  induction l generalizing m with
  | nil => simp at hx
  | cons c rest ih =>
      cases rest with
      | nil =>
          simp [maxGCCodon] at hm
          simp at hx
          subst hm hx
          omega
      | cons r rest' =>
          simp only [maxGCCodon] at hm
          cases hrec : maxGCCodon (r :: rest') with
          | none =>
              rw [hrec] at hm
              simp at hm
              subst hm
              simp at hx
              cases hx with
              | inl hxc => subst hxc; omega
              | inr hxr =>
                  have hmem := maxGCCodon_mem hrec
                  simp at hmem
          | some m' =>
              rw [hrec] at hm
              simp at hx
              by_cases hge : gcContentPerMille [c] ≥ gcContentPerMille [m']
              · simp [hge] at hm
                subst hm
                cases hx with
                | inl hxc => subst hxc; omega
                | inr hxr =>
                    have hle := ih hrec hxr
                    omega
              · simp [hge] at hm
                subst hm
                cases hx with
                | inl hxc => subst hxc; omega
                | inr hxr => exact ih hrec hxr

/-- Deterministic optimal codon selector for an amino acid. -/
def bestCodonFor (a : AminoAcid) : Codon :=
  match maxGCCodon (codonsFor a) with
  | none => startCodon
  | some c => c

theorem bestCodonFor_mem (a : AminoAcid) :
    bestCodonFor a ∈ codonsFor a ∨ codonsFor a = [] := by
  unfold bestCodonFor
  cases h : maxGCCodon (codonsFor a) with
  | none =>
      right
      by_contra hne
      have hpos := codonsFor_nonempty a
      have hne_cons : ∃ x xs, codonsFor a = x :: xs := by
        cases hc : codonsFor a with
        | nil => exact absurd hc hne
        | cons x xs => exact ⟨x, xs, rfl⟩
      obtain ⟨x, xs, hxs⟩ := hne_cons
      cases xs with
      | nil =>
          rw [hxs] at h
          simp [maxGCCodon] at h
      | cons y ys =>
          rw [hxs] at h
          simp only [maxGCCodon] at h
          cases h2 : maxGCCodon (y :: ys) <;> rw [h2] at h <;> split at h <;> simp at h
  | some c => left; exact maxGCCodon_mem h

theorem bestCodonFor_correct (a : AminoAcid) :
    codonToAA (bestCodonFor a) = some a := by
  have hne : codonsFor a ≠ [] := by
    have hpos := codonsFor_nonempty a
    cases h : codonsFor a with
    | nil => simp [h] at hpos
    | cons _ _ => simp
  have hmem : bestCodonFor a ∈ codonsFor a := by
    cases bestCodonFor_mem a with
    | inl hm => exact hm
    | inr hempty => exact absurd hempty hne
  unfold codonsFor at hmem
  simp at hmem
  exact hmem.2

theorem bestCodonFor_is_max (a : AminoAcid) (x : Codon)
    (hx : codonToAA x = some a) :
    gcContentPerMille [x] ≤ gcContentPerMille [bestCodonFor a] := by
  have hxIn : x ∈ codonsFor a := by
    unfold codonsFor
    simp [hx, allCodons_complete x]
  unfold bestCodonFor
  cases h : maxGCCodon (codonsFor a) with
  | none =>
      have hne : codonsFor a ≠ [] := by
        have hpos := codonsFor_nonempty a
        cases hc : codonsFor a with
        | nil => simp [hc] at hpos
        | cons _ _ => simp
      cases hc : codonsFor a with
      | nil => exact absurd hc hne
      | cons y ys =>
          cases ys with
          | nil =>
              rw [hc] at h
              simp [maxGCCodon] at h
          | cons z zs =>
              rw [hc] at h
              simp only [maxGCCodon] at h
              cases h2 : maxGCCodon (z :: zs) <;> rw [h2] at h <;> split at h <;> simp at h
  | some m =>
      exact maxGCCodon_is_max h hxIn

def chooseCodonFor (a : AminoAcid) : Codon := bestCodonFor a

theorem chooseCodonFor_correct (a : AminoAcid) :
    codonToAA (chooseCodonFor a) = some a :=
  bestCodonFor_correct a

/-- Reverse-translates a peptide sequence into a sense codon sequence. -/
def reverseTranslate : List AminoAcid → List Codon
  | [] => []
  | a :: rest => chooseCodonFor a :: reverseTranslate rest

/-- Specification witness for `reverseTranslate`. -/
def reverseTranslateSpec : PipelineSpec (List AminoAcid) (List Codon) :=
  PipelineSpec.ofFun reverseTranslate

theorem reverseTranslate_length (aas : List AminoAcid) :
    (reverseTranslate aas).length = aas.length := by
  induction aas with
  | nil => rfl
  | cons a rest ih => simp [reverseTranslate, ih]

theorem reverseTranslate_correct (aas : List AminoAcid) :
    (reverseTranslate aas).map codonToAA = aas.map some := by
  induction aas with
  | nil => rfl
  | cons a rest ih =>
      simp [reverseTranslate, chooseCodonFor_correct a, ih]

theorem reverseTranslate_all_sense (aas : List AminoAcid) :
    ∀ c ∈ reverseTranslate aas, ¬ IsStopCodon c := by
  intro c hc
  induction aas with
  | nil => simp [reverseTranslate] at hc
  | cons a rest ih =>
      simp [reverseTranslate] at hc
      cases hc with
      | inl hceq =>
          subst hceq
          intro hstop
          have hAA := chooseCodonFor_correct a
          rw [(codonToAA_eq_none_iff _).mpr hstop] at hAA
          simp at hAA
      | inr hcrest =>
          exact ih hcrest

theorem translate_append_stop_terminates (codons : List Codon)
    (h : ∀ c ∈ codons, ¬ IsStopCodon c) :
    (translateCodons (codons ++ [stopCodon])).terminated = true := by
  induction codons with
  | nil => rfl
  | cons c rest ih =>
      have hc : ¬ IsStopCodon c := h c (by simp)
      have hrest : ∀ c' ∈ rest, ¬ IsStopCodon c' := fun c' hc' => h c' (by simp [hc'])
      have hAA : codonToAA c ≠ none := by
        intro hnone
        exact hc ((codonToAA_eq_none_iff c).mp hnone)
      simp [List.cons_append, translateCodons, hAA, ih hrest]

def codonsToMRNA (codons : List Codon) : String :=
  (codons.map fun c => codonToString (codonTranscribe c)).foldl (· ++ ·) ""

def designVaccineMRNA (aas : List AminoAcid) : String :=
  let codons := reverseTranslate aas ++ [stopCodon]
  codonsToMRNA codons

theorem designVaccine_ends_with_stop (aas : List AminoAcid) :
    (reverseTranslate aas ++ [stopCodon]).getLast? = some stopCodon := by
  simp

theorem designVaccine_terminates (aas : List AminoAcid) :
    (translateCodons (reverseTranslate aas ++ [stopCodon])).terminated = true :=
  translate_append_stop_terminates _ (reverseTranslate_all_sense aas)

theorem designVaccine_synthesizes (aas : List AminoAcid) :
    ∃ p, dnaToProtein (reverseTranslate aas ++ [stopCodon]) ProteinRole.Enzyme = some p := by
  apply dnaToProtein_some_of_stop
  constructor
  · cases aas with
    | nil => simp
    | cons _ _ => simp [reverseTranslate]
  · exact designVaccine_terminates aas

def vaccineGC (aas : List AminoAcid) : Nat :=
  gcContentPerMille (reverseTranslate aas ++ [stopCodon])

theorem vaccineGC_bounded (aas : List AminoAcid) : vaccineGC aas ≤ 1000 :=
  gcContent_bounded _

def vaccineStability (aas : List AminoAcid) : Nat :=
  mRNAStability (reverseTranslate aas ++ [stopCodon])

theorem vaccineStability_bounded (aas : List AminoAcid) : vaccineStability aas ≤ 1000 :=
  mRNAStability_bounded _

theorem translate_seq_append_stop (codons : List Codon)
    (h : ∀ c ∈ codons, ¬ IsStopCodon c) :
    (translateCodons (codons ++ [stopCodon])).seq =
      codons.filterMap codonToAA := by
  induction codons with
  | nil => rfl
  | cons c rest ih =>
      have hc : ¬ IsStopCodon c := h c (by simp)
      have hrest : ∀ c' ∈ rest, ¬ IsStopCodon c' := fun c' hc' => h c' (by simp [hc'])
      obtain ⟨aa, haa⟩ := codonToAA_isSome hc
      simp [List.cons_append, translateCodons, haa, ih hrest]

theorem designVaccine_roundtrip_clean (aas : List AminoAcid) :
    (translateCodons (reverseTranslate aas ++ [stopCodon])).seq = aas := by
  rw [translate_seq_append_stop _ (reverseTranslate_all_sense aas)]
  induction aas with
  | nil => rfl
  | cons a rest ih =>
      simp [reverseTranslate, chooseCodonFor_correct a, ih]

def exampleAAs : List AminoAcid := [AminoAcid.Met, AminoAcid.Ala]

theorem example_reverseTranslate :
    reverseTranslate exampleAAs =
      [chooseCodonFor AminoAcid.Met, chooseCodonFor AminoAcid.Ala] := rfl

theorem example_designVaccine :
    designVaccineMRNA exampleAAs =
      codonsToMRNA (reverseTranslate exampleAAs ++ [stopCodon]) := rfl

def exampleVaccineGC : Nat :=
  gcContentPerMille (reverseTranslate exampleAAs ++ [stopCodon])

theorem exampleVaccineGC_bounded : exampleVaccineGC ≤ 1000 :=
  gcContent_bounded _

def exampleVaccineStability : Nat :=
  mRNAStability (reverseTranslate exampleAAs ++ [stopCodon])

theorem exampleVaccineStability_bounded : exampleVaccineStability ≤ 1000 :=
  mRNAStability_bounded _

theorem exampleVaccine_roundtrip :
    (translateCodons (reverseTranslate exampleAAs ++ [stopCodon])).seq = exampleAAs :=
  designVaccine_roundtrip_clean exampleAAs

theorem exampleVaccine_terminates :
    (translateCodons (reverseTranslate exampleAAs ++ [stopCodon])).terminated = true :=
  designVaccine_terminates exampleAAs

/-! ============================================================
  ## 8. Personalized Vaccine Pipeline, Structure & Evasion
  ============================================================ -/

inductive HLA : Type
  | A0201 | A2402 | B0702 | C0702 | Other
  deriving Repr, DecidableEq, Inhabited

structure Patient where
  hla : List HLA
  mutations : List AminoAcid
  deriving Repr

structure Neoantigen where
  seq : List AminoAcid
  isMutated : Bool
  deriving Repr

def isValidNeoantigen (n : Neoantigen) : Prop :=
  n.isMutated = true ∧ n.seq ≠ []

structure Epitope where
  seq : List AminoAcid
  hla : HLA
  deriving Repr, DecidableEq

def isEpitopeLength (e : Epitope) : Prop :=
  8 ≤ e.seq.length ∧ e.seq.length ≤ 11

/-- Heuristic HLA binding score (`0..900`) for epitope prioritization. -/
def hlaBindingScore (e : Epitope) : Nat :=
  let base := if e.seq.length = 9 then 800 else 500
  let bonus := if e.hla = HLA.A0201 then 100 else 0
  base + bonus

theorem hlaBindingScore_bounded (e : Epitope) :
    hlaBindingScore e ≤ 1000 := by
  unfold hlaBindingScore
  by_cases h1 : e.seq.length = 9 <;> by_cases h2 : e.hla = HLA.A0201 <;> simp [h1, h2]

def isImmunogenic (e : Epitope) : Prop :=
  hlaBindingScore e ≥ 700

instance (e : Epitope) : Decidable (isImmunogenic e) := by
  unfold isImmunogenic
  infer_instance

def linkerGPGPG : List AminoAcid :=
  [AminoAcid.Gly, AminoAcid.Pro, AminoAcid.Gly, AminoAcid.Pro, AminoAcid.Gly]

def linkerAAY : List AminoAcid :=
  [AminoAcid.Ala, AminoAcid.Ala, AminoAcid.Tyr]

/-- Concatenates candidate epitopes separated by `GPGPG` linkers. -/
def buildMultiEpitope : List Epitope → List AminoAcid
  | [] => []
  | [e] => e.seq
  | e :: rest => e.seq ++ linkerGPGPG ++ buildMultiEpitope rest

theorem buildMultiEpitope_nil : buildMultiEpitope [] = [] := rfl

theorem buildMultiEpitope_single (e : Epitope) :
    buildMultiEpitope [e] = e.seq := rfl

theorem buildMultiEpitope_contains (epis : List Epitope) (e : Epitope)
    (h : e ∈ epis) : ∃ pre post, buildMultiEpitope epis = pre ++ e.seq ++ post := by
  induction epis with
  | nil => simp at h
  | cons e' rest ih =>
      cases rest with
      | nil =>
          simp at h
          subst h
          exact ⟨[], [], by simp [buildMultiEpitope]⟩
      | cons r rest' =>
          simp only [buildMultiEpitope]
          by_cases heq : e = e'
          · subst heq
            exact ⟨[], linkerGPGPG ++ buildMultiEpitope (r :: rest'), by simp⟩
          · have hIn : e ∈ (r :: rest') := by
              simp at h
              cases h with
              | inl hl => exact absurd hl heq
              | inr hr => exact hr
            obtain ⟨pre, post, hEq⟩ := ih hIn
            exact ⟨e'.seq ++ linkerGPGPG ++ pre, post, by simp [hEq, List.append_assoc]⟩

structure UTR where
  seq : List Codon
  efficiency : Nat
  deriving Repr

def utrEfficiency_bounded (u : UTR) : Prop := u.efficiency ≤ 1000

def optimalUTR : UTR :=
  { seq := [⟨Base.G, Base.C, Base.A⟩, ⟨Base.G, Base.C, Base.A⟩],
    efficiency := 900 }

theorem optimalUTR_efficiency : optimalUTR.efficiency = 900 := rfl

theorem optimalUTR_bounded : utrEfficiency_bounded optimalUTR := by
  simp [utrEfficiency_bounded, optimalUTR]

def polyATail (n : Nat) : List Codon :=
  List.replicate n ⟨Base.A, Base.A, Base.A⟩

theorem polyATail_length (n : Nat) : (polyATail n).length = n := by
  simp [polyATail]

inductive Cap : Type
  | Cap0 | Cap1 | Cap2
  deriving Repr, DecidableEq

def capStability (c : Cap) : Nat :=
  match c with
  | Cap.Cap0 => 500
  | Cap.Cap1 => 800
  | Cap.Cap2 => 900

theorem capStability_bounded (c : Cap) : capStability c ≤ 1000 := by
  cases c <;> decide

structure VaccineMRNA where
  cap : Cap
  utr5 : UTR
  coding : List Codon
  utr3 : UTR
  polyA : Nat
  deriving Repr

def vaccineTotalStability (v : VaccineMRNA) : Nat :=
  (capStability v.cap + v.utr5.efficiency + mRNAStability v.coding) / 3

theorem vaccineTotalStability_bounded (v : VaccineMRNA)
    (hUTR : v.utr5.efficiency ≤ 1000) :
    vaccineTotalStability v ≤ 1000 := by
  unfold vaccineTotalStability
  have h1 := capStability_bounded v.cap
  have h2 := mRNAStability_bounded v.coding
  omega

def extractNeoantigens (p : Patient) : List Neoantigen :=
  match p.mutations with
  | [] => []
  | _ => [{ seq := p.mutations, isMutated := true }]

def neoantigenToEpitope (n : Neoantigen) (hla : HLA) : Epitope :=
  { seq := n.seq, hla := hla }

/-- Filters epitopes matching both patient HLA alleles and immunogenicity threshold. -/
def selectEpitopesForPatient (p : Patient) (epis : List Epitope) : List Epitope :=
  epis.filter fun e => decide (e.hla ∈ p.hla) && decide (isImmunogenic e)

theorem selectEpitopes_immunogenic (p : Patient) (epis : List Epitope) :
    ∀ e ∈ selectEpitopesForPatient p epis, isImmunogenic e := by
  intro e he
  unfold selectEpitopesForPatient at he
  simp at he
  exact he.2

theorem selectEpitopes_hla (p : Patient) (epis : List Epitope) :
    ∀ e ∈ selectEpitopesForPatient p epis, e.hla ∈ p.hla := by
  intro e he
  unfold selectEpitopesForPatient at he
  simp at he
  exact he.1

/-- Builds a structured `VaccineMRNA` construct for a patient and candidate epitopes. -/
def designPersonalizedVaccine (p : Patient) (epis : List Epitope) : VaccineMRNA :=
  let selected := selectEpitopesForPatient p epis
  let multi := buildMultiEpitope selected
  let codons := reverseTranslate multi
  { cap := Cap.Cap1,
    utr5 := optimalUTR,
    coding := codons ++ [stopCodon],
    utr3 := optimalUTR,
    polyA := 120 }

theorem personalizedVaccine_terminates (p : Patient) (epis : List Epitope) :
    (translateCodons (designPersonalizedVaccine p epis).coding).terminated = true := by
  unfold designPersonalizedVaccine
  simp
  exact designVaccine_terminates _

theorem personalizedVaccine_synthesizes (p : Patient) (epis : List Epitope) :
    ∃ prot, dnaToProtein (designPersonalizedVaccine p epis).coding ProteinRole.Enzyme = some prot := by
  apply dnaToProtein_some_of_stop
  constructor
  · unfold designPersonalizedVaccine
    simp
    cases h : reverseTranslate (buildMultiEpitope (selectEpitopesForPatient p epis)) with
    | nil => simp
    | cons _ _ => simp
  · exact personalizedVaccine_terminates p epis

/-- Deviation-based immune evasion score centered at `500` per-mille GC content (`0..1000`). -/
def immuneEvasionScore (codons : List Codon) : Nat :=
  let gc := gcContentPerMille codons
  if gc ≤ 500 then 1000 - (500 - gc) else 1000 - (gc - 500)

theorem immuneEvasionScore_bounded (codons : List Codon) :
    immuneEvasionScore codons ≤ 1000 := by
  unfold immuneEvasionScore
  split <;> omega

theorem immuneEvasion_max_at_500 (codons : List Codon)
    (h : gcContentPerMille codons = 500) :
    immuneEvasionScore codons = 1000 := by
  unfold immuneEvasionScore
  simp [h]

def personalizedVaccine_evasion (p : Patient) (epis : List Epitope) : Nat :=
  immuneEvasionScore (designPersonalizedVaccine p epis).coding

/-! ============================================================
  ## 9. Reference Scenario: Patient A
  ============================================================ -/

def patientA : Patient :=
  { hla := [HLA.A0201, HLA.A2402], mutations := [AminoAcid.Met, AminoAcid.Ala, AminoAcid.Gly] }

def epitopeA1 : Epitope :=
  { seq := [AminoAcid.Met, AminoAcid.Ala, AminoAcid.Gly, AminoAcid.Ser, AminoAcid.Thr, AminoAcid.Val, AminoAcid.Leu, AminoAcid.Ile, AminoAcid.Phe],
    hla := HLA.A0201 }

def epitopeA2 : Epitope :=
  { seq := [AminoAcid.Ala, AminoAcid.Gly, AminoAcid.Ser, AminoAcid.Thr, AminoAcid.Val, AminoAcid.Leu, AminoAcid.Ile, AminoAcid.Phe, AminoAcid.Tyr],
    hla := HLA.A2402 }

def allEpitopesA : List Epitope := [epitopeA1, epitopeA2]

theorem epitopeA1_immunogenic : isImmunogenic epitopeA1 := by
  unfold isImmunogenic, hlaBindingScore
  simp [epitopeA1]

theorem epitopeA2_immunogenic : isImmunogenic epitopeA2 := by
  unfold isImmunogenic, hlaBindingScore
  simp [epitopeA2]

theorem patientA_vaccine_terminates :
    (translateCodons (designPersonalizedVaccine patientA allEpitopesA).coding).terminated = true :=
  personalizedVaccine_terminates patientA allEpitopesA

theorem patientA_vaccine_synthesizes :
    ∃ prot, dnaToProtein (designPersonalizedVaccine patientA allEpitopesA).coding ProteinRole.Enzyme = some prot :=
  personalizedVaccine_synthesizes patientA allEpitopesA

theorem patientA_vaccine_stability_bounded :
    vaccineTotalStability (designPersonalizedVaccine patientA allEpitopesA) ≤ 1000 := by
  apply vaccineTotalStability_bounded
  unfold designPersonalizedVaccine
  simp [optimalUTR]

def patientA_vaccineMRNA : VaccineMRNA :=
  designPersonalizedVaccine patientA allEpitopesA

theorem patientA_vaccine_cap : patientA_vaccineMRNA.cap = Cap.Cap1 := rfl
theorem patientA_vaccine_polyA : patientA_vaccineMRNA.polyA = 120 := rfl

end Bio

