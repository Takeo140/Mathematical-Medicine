/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Digital Biology - Lean 4 Core (sorry = 0)
  Discrete symbolic encoding and deterministic round-trip recovery.
  Lean 4 core only (no Mathlib dependency).
-/

namespace BioDigitalCore

inductive Base : Type
  | A | T | G | C
  deriving Repr, DecidableEq, Inhabited

def allBases : List Base := [Base.A, Base.T, Base.G, Base.C]

def complement : Base → Base
  | Base.A => Base.T
  | Base.T => Base.A
  | Base.G => Base.C
  | Base.C => Base.G

theorem complement_involutive (b : Base) : complement (complement b) = b := by
  cases b <;> rfl

structure Codon where
  b1 : Base
  b2 : Base
  b3 : Base
  deriving Repr, DecidableEq, Inhabited

def allCodons : List Codon :=
  allBases.flatMap fun b1 =>
    allBases.flatMap fun b2 =>
      allBases.map fun b3 => ⟨b1, b2, b3⟩

theorem allCodons_length : allCodons.length = 64 := by decide
theorem allCodons_complete (c : Codon) : c ∈ allCodons := by
  cases c with | mk b1 b2 b3 => cases b1 <;> cases b2 <;> cases b3 <;> decide

inductive AminoAcid : Type
  | Ala | Arg | Asn | Asp | Cys
  | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro
  | Ser | Thr | Trp | Tyr | Val
  deriving Repr, DecidableEq, Inhabited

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

def stopCodon : Codon := ⟨Base.T, Base.A, Base.A⟩

theorem codonToAA_stopCodon : codonToAA stopCodon = none := rfl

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

inductive ProteinRole : Type
  | Structural | Enzyme | Transcription | Signal
  deriving Repr, DecidableEq, Inhabited

structure Protein where
  seq : List AminoAcid
  role : ProteinRole
  deriving Repr, DecidableEq, Inhabited

def gcOfCodon (c : Codon) : Nat :=
  (if c.b1 = Base.G ∨ c.b1 = Base.C then 1 else 0) +
  (if c.b2 = Base.G ∨ c.b2 = Base.C then 1 else 0) +
  (if c.b3 = Base.G ∨ c.b3 = Base.C then 1 else 0)

def countGC : List Codon → Nat
  | [] => 0
  | c :: rest => gcOfCodon c + countGC rest

def gcContentPerMille (codons : List Codon) : Nat :=
  if codons.length = 0 then 0 else countGC codons * 1000 / (codons.length * 3)

structure TranslationResult where
  seq : List AminoAcid
  terminated : Bool
  deriving Repr, DecidableEq, Inhabited

def translateCodons : List Codon → TranslationResult
  | [] => { seq := [], terminated := false }
  | c :: rest =>
      match codonToAA c with
      | none => { seq := [], terminated := true }
      | some aa =>
          let r := translateCodons rest
          { seq := aa :: r.seq, terminated := r.terminated }

def synthesizeProtein (r : TranslationResult) (role : ProteinRole) : Option Protein :=
  if r.terminated then some { seq := r.seq, role := role } else none

def dnaToProtein (codons : List Codon) (role : ProteinRole) : Option Protein :=
  synthesizeProtein (translateCodons codons) role

def codonsFor (a : AminoAcid) : List Codon :=
  allCodons.filter fun c => codonToAA c = some a

theorem codonsFor_nonempty (a : AminoAcid) : (codonsFor a).length > 0 := by
  unfold codonsFor
  obtain ⟨c, hc⟩ := allAminoAcids_covered a
  have hcIn : c ∈ allCodons.filter (fun c => codonToAA c = some a) := by
    simp [hc, allCodons_complete c]
  exact List.length_pos_of_mem hcIn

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

theorem maxGCCodon_codonsFor_spec (a : AminoAcid) :
    ∃ c, maxGCCodon (codonsFor a) = some c ∧ codonToAA c = some a := by
  have hpos := codonsFor_nonempty a
  cases hcons : codonsFor a with
  | nil => simp [hcons] at hpos
  | cons x xs =>
      have hmax : ∃ m, maxGCCodon (x :: xs) = some m := by
        induction xs generalizing x with
        | nil => exact ⟨x, rfl⟩
        | cons y ys ih =>
            obtain ⟨m', hm'⟩ := ih y
            simp only [maxGCCodon, hm']
            by_cases hge : gcContentPerMille [x] ≥ gcContentPerMille [m']
            · exact ⟨x, by simp [hge]⟩
            · exact ⟨m', by simp [hge]⟩
      obtain ⟨m, hm⟩ := hmax
      have hmem : m ∈ x :: xs := maxGCCodon_mem hm
      rw [← hcons] at hmem
      unfold codonsFor at hmem
      have hfilt := (List.mem_filter.mp hmem).2
      exact ⟨m, by rw [hcons]; exact hm, hfilt⟩

/-- Encodes each amino acid to its selected high-GC codon. -/
def encodeAA (a : AminoAcid) : Codon :=
  match maxGCCodon (codonsFor a) with
  | some c => c
  | none   => stopCodon

theorem codonToAA_encodeAA (a : AminoAcid) : codonToAA (encodeAA a) = some a := by
  unfold encodeAA
  obtain ⟨c, hm, haa⟩ := maxGCCodon_codonsFor_spec a
  rw [hm]
  exact haa

/-- Reverse-translates an amino acid sequence and appends a canonical stop codon. -/
def reverseTranslateGC (aas : List AminoAcid) : List Codon :=
  aas.map encodeAA ++ [stopCodon]

def designMRNACodons (antigenSeq : List AminoAcid) : List Codon :=
  reverseTranslateGC antigenSeq

theorem translateCodons_map_encodeAA_append_stop (aas : List AminoAcid) :
    translateCodons (aas.map encodeAA ++ [stopCodon]) =
      { seq := aas, terminated := true } := by
  induction aas with
  | nil =>
      simp [translateCodons, stopCodon, codonToAA]
  | cons a rest ih =>
      simp only [List.map_cons, List.cons_append, translateCodons, codonToAA_encodeAA, ih]

/-- Core digital round-trip theorem: reverse-translating an amino acid sequence
    and running `dnaToProtein` deterministically recovers the exact sequence and role. -/
theorem designMRNACodons_recovers_sequence
    (antigenSeq : List AminoAcid) (role : ProteinRole) :
    dnaToProtein (designMRNACodons antigenSeq) role =
      some { seq := antigenSeq, role := role } := by
  unfold designMRNACodons reverseTranslateGC dnaToProtein synthesizeProtein
  rw [translateCodons_map_encodeAA_append_stop]
  rfl

end BioDigitalCore
