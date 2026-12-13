License Apache-2.0  Takeo Yamamoto
import Mathlib

namespace BioDigital64Mathlib

inductive Base : Type
  | A | T | G | C
  deriving Repr, DecidableEq, Inhabited, Fintype

inductive AminoAcid : Type
  | Ala | Arg | Asn | Asp | Cys
  | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro
  | Ser | Thr | Trp | Tyr | Val
  deriving Repr, DecidableEq, Inhabited, Fintype

structure Codon where
  b1 : Base
  b2 : Base
  b3 : Base
  deriving Repr, DecidableEq, Inhabited, Fintype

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

def senseCodons : Finset Codon :=
  Finset.univ.filter fun c => (codonToAA c).isSome

def stopCodons : Finset Codon :=
  Finset.univ.filter fun c => (codonToAA c).isNone

theorem card_all_codons : (Finset.univ : Finset Codon).card = 64 := by decide
theorem card_sense_codons : senseCodons.card = 61 := by decide
theorem card_stop_codons : stopCodons.card = 3 := by decide

theorem disjoint_sense_stop : Disjoint senseCodons stopCodons := by
  rw [Finset.disjoint_left]
  intro c hs ht
  simp only [senseCodons, stopCodons, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
  cases codonToAA c <;> simp at hs ht

theorem union_sense_stop : senseCodons ∪ stopCodons = Finset.univ := by
  ext c
  simp only [senseCodons, stopCodons, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and, iff_true]
  cases codonToAA c <;> simp

theorem card_sense_plus_stop : senseCodons.card + stopCodons.card = 64 := by
  rw [card_sense_codons, card_stop_codons]

end BioDigital64Mathlib
