import Mathlib

/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Digital Biology - Medical Edition (Mathlib)
  Combines finite discrete set/cardinality/bijection theorems from Mathlib
  with clinical variant classification, mRNA vaccine codon design & recovery,
  and cellular therapy protocol invariants.
-/

namespace BioMedicalDigitalMathlib

/-! ============================================================
  ## 1. Discrete Biological Alphabets & Cardinality Theorems
  ============================================================ -/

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

theorem card_base : Fintype.card Base = 4 := by decide
theorem card_aminoAcid : Fintype.card AminoAcid = 20 := by decide
theorem card_codon : Fintype.card Codon = 64 := by decide

def complement : Base → Base
  | Base.A => Base.T
  | Base.T => Base.A
  | Base.G => Base.C
  | Base.C => Base.G

theorem complement_involutive (b : Base) : complement (complement b) = b := by
  cases b <;> rfl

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

def senseCodons : Finset Codon :=
  Finset.univ.filter fun c => (codonToAA c).isSome

def stopCodons : Finset Codon :=
  Finset.univ.filter fun c => (codonToAA c).isNone

theorem card_senseCodons : senseCodons.card = 61 := by decide
theorem card_stopCodons : stopCodons.card = 3 := by decide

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
  rw [card_senseCodons, card_stopCodons]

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

/-! ============================================================
  ## 2. Clinical Variant Classification
  ============================================================ -/

inductive CodonPos : Type
  | pos1 | pos2 | pos3
  deriving Repr, DecidableEq, Inhabited, Fintype

def mutateCodonPos (c : Codon) (pos : CodonPos) (newBase : Base) : Codon :=
  match pos with
  | CodonPos.pos1 => ⟨newBase, c.b2, c.b3⟩
  | CodonPos.pos2 => ⟨c.b1, newBase, c.b3⟩
  | CodonPos.pos3 => ⟨c.b1, c.b2, newBase⟩

inductive VariantEffect : Type
  | Synonymous
  | Missense (fromAA toAA : AminoAcid)
  | Nonsense (fromAA : AminoAcid)
  | StopLoss (toAA : AminoAcid)
  | SilentStop
  deriving Repr, DecidableEq, Inhabited

def classifyVariant (orig mut : Codon) : Option VariantEffect :=
  match codonToAA orig, codonToAA mut with
  | some a1, some a2 =>
      if a1 = a2 then some VariantEffect.Synonymous
      else some (VariantEffect.Missense a1 a2)
  | some a1, none =>
      some (VariantEffect.Nonsense a1)
  | none, some a2 =>
      some (VariantEffect.StopLoss a2)
  | none, none =>
      some VariantEffect.SilentStop

theorem classifyVariant_self_sense (c : Codon) (a : AminoAcid) (h : codonToAA c = some a) :
    classifyVariant c c = some VariantEffect.Synonymous := by
  simp [classifyVariant, h]

theorem classifyVariant_nonsense_of_stop (orig mut : Codon) (a : AminoAcid)
    (h1 : codonToAA orig = some a) (h2 : codonToAA mut = none) :
    classifyVariant orig mut = some (VariantEffect.Nonsense a) := by
  simp [classifyVariant, h1, h2]

/-! ============================================================
  ## 3. Translation, mRNA Vaccine Design & Sequence Recovery
  ============================================================ -/

inductive ProteinRole : Type
  | Antigen | Neoantigen | Enzyme | Structural | Transcription | Signal
  deriving Repr, DecidableEq, Inhabited, Fintype

structure Protein where
  seq : List AminoAcid
  role : ProteinRole
  deriving Repr, DecidableEq, Inhabited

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

def gcOfCodon (c : Codon) : Nat :=
  (if c.b1 = Base.G ∨ c.b1 = Base.C then 1 else 0) +
  (if c.b2 = Base.G ∨ c.b2 = Base.C then 1 else 0) +
  (if c.b3 = Base.G ∨ c.b3 = Base.C then 1 else 0)

def countGC : List Codon → Nat
  | [] => 0
  | c :: rest => gcOfCodon c + countGC rest

def gcContentPerMille (codons : List Codon) : Nat :=
  if codons.length = 0 then 0 else countGC codons * 1000 / (codons.length * 3)

def codonsForList (a : AminoAcid) : List Codon :=
  (Finset.univ.filter fun c => codonToAA c = some a).toList

theorem codonsForList_nonempty (a : AminoAcid) : (codonsForList a).length > 0 := by
  unfold codonsForList
  obtain ⟨c, hc⟩ := allAminoAcids_covered a
  have hcMem : c ∈ (Finset.univ.filter fun x => codonToAA x = some a).toList := by
    simp [hc]
  exact List.length_pos_of_mem hcMem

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

theorem maxGCCodon_codonsForList_spec (a : AminoAcid) :
    ∃ c, maxGCCodon (codonsForList a) = some c ∧ codonToAA c = some a := by
  have hpos := codonsForList_nonempty a
  cases hcons : codonsForList a with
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
      unfold codonsForList at hmem
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact ⟨m, by rw [hcons]; exact hm, hmem⟩

def encodeAA (a : AminoAcid) : Codon :=
  match maxGCCodon (codonsForList a) with
  | some c => c
  | none   => stopCodon

theorem codonToAA_encodeAA (a : AminoAcid) : codonToAA (encodeAA a) = some a := by
  unfold encodeAA
  obtain ⟨c, hm, haa⟩ := maxGCCodon_codonsForList_spec a
  rw [hm]
  exact haa

def designVaccineCodons (targetPeptide : List AminoAcid) : List Codon :=
  targetPeptide.map encodeAA ++ [stopCodon]

theorem translateCodons_vaccine (targetPeptide : List AminoAcid) :
    translateCodons (designVaccineCodons targetPeptide) =
      { seq := targetPeptide, terminated := true } := by
  unfold designVaccineCodons
  induction targetPeptide with
  | nil => simp [translateCodons, stopCodon, codonToAA]
  | cons a rest ih =>
      simp only [List.map_cons, List.cons_append, translateCodons, codonToAA_encodeAA, ih]

theorem designVaccineCodons_synthesizes_target
    (targetPeptide : List AminoAcid) (role : ProteinRole) :
    dnaToProtein (designVaccineCodons targetPeptide) role =
      some { seq := targetPeptide, role := role } := by
  unfold dnaToProtein synthesizeProtein
  rw [translateCodons_vaccine]
  rfl

/-! ============================================================
  ## 4. Cellular Therapy State & Protocol Safety
  ============================================================ -/

inductive ClinicalCellState : Type
  | Baseline | Reprogrammed | TargetedEffector | Exhausted
  deriving Repr, DecidableEq, Inhabited, Fintype

structure ClinicalCell where
  proteins : List Protein
  state : ClinicalCellState
  deriving Repr, Inhabited

def ClinicalCellInvariant (c : ClinicalCell) : Prop :=
  c.state = ClinicalCellState.Reprogrammed →
    ∃ pr ∈ c.proteins, pr.role = ProteinRole.Transcription

structure TherapyProtocol where
  name : String
  requiredRoles : List ProteinRole
  targetState : ClinicalCellState
  deriving Repr

def CanApplyTherapy (p : TherapyProtocol) (c : ClinicalCell) : Prop :=
  ∀ r ∈ p.requiredRoles, ∃ pr ∈ c.proteins, pr.role = r

def applyTherapy (p : TherapyProtocol) (c : ClinicalCell) (_h : CanApplyTherapy p c) :
    ClinicalCell :=
  { proteins := c.proteins, state := p.targetState }

def reprogrammingProtocol : TherapyProtocol :=
  { name := "Cellular Reprogramming",
    requiredRoles := [ProteinRole.Transcription],
    targetState := ClinicalCellState.Reprogrammed }

theorem applyTherapy_reprogramming_preserves (c : ClinicalCell)
    (h : CanApplyTherapy reprogrammingProtocol c) :
    ClinicalCellInvariant (applyTherapy reprogrammingProtocol c h) := by
  intro _
  obtain ⟨pr, hpr, hrole⟩ := h ProteinRole.Transcription (by simp [reprogrammingProtocol])
  exact ⟨pr, hpr, hrole⟩

end BioMedicalDigitalMathlib
