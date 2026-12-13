import Mathlib

namespace BioDigitalMathlib

inductive Base : Type
  | A | T | G | C
  deriving Repr, DecidableEq, Inhabited, Fintype

inductive RNABase : Type
  | A | U | G | C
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

/-- 離散アルファベット・コドン空間の濃度定理 -/
theorem card_base : Fintype.card Base = 4 := by decide
theorem card_rnaBase : Fintype.card RNABase = 4 := by decide
theorem card_aminoAcid : Fintype.card AminoAcid = 20 := by decide
theorem card_codon : Fintype.card Codon = 64 := by decide

def complement : Base → Base
  | Base.A => Base.T
  | Base.T => Base.A
  | Base.G => Base.C
  | Base.C => Base.G

theorem complement_bijective : Function.Bijective complement := by
  constructor
  · intro x y h
    cases x <;> cases y <;> simp [complement] at h ⊢
  · intro y
    cases y with
    | A => exact ⟨Base.T, rfl⟩
    | T => exact ⟨Base.A, rfl⟩
    | G => exact ⟨Base.C, rfl⟩
    | C => exact ⟨Base.G, rfl⟩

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

/-- DNA塩基とRNA塩基の1対1対応（同値 `≃`） -/
def baseEquivRNA : Base ≃ RNABase where
  toFun := dnaToRNA
  invFun := rnaToDNA
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro y; cases y <;> rfl

theorem baseEquivRNA_bijective : Function.Bijective baseEquivRNA :=
  baseEquivRNA.bijective

end BioDigitalMathlib
