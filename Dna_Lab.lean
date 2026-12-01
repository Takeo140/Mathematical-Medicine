/-
  License: Apache 2.0 / CC BY 4.0
  Author: Takeo Yamamoto

  Verified Mathematical Medicine - Complete Version (sorry = 0)
  DNA -> Codon -> AminoAcid -> Protein -> Cell -> Protocol -> Protein Synthesis
    + Specification / Refinement / Optimization / Stability / Verified Pipeline

  Lean 4 core only (Mathlib不要). Single-file verified prototype.
-/

namespace Bio

/-! ============================================================
  ## 0. 仕様層 (Specification Layer)
  ============================================================ -/

class Spec (α : Type) where
  invariant : α → Prop
  decidableInvariant : ∀ a, Decidable (invariant a)

structure PipelineSpec (In Out : Type) where
  relation : In → Out → Prop
  total : ∀ i, ∃ o, relation i o
  deterministic : ∀ i o₁ o₂, relation i o₁ → relation i o₂ → o₁ = o₂

/-! ============================================================
  ## 1. DNA塩基
  ============================================================ -/

inductive Base : Type
  | A | T | G | C
  deriving Repr, DecidableEq, Inhabited

def allBases : List Base := [Base.A, Base.T, Base.G, Base.C]

theorem allBases_length : allBases.length = 4 := rfl
theorem allBases_nodup : allBases.Nodup := by decide
theorem allBases_complete (b : Base) : b ∈ allBases := by cases b <;> decide

def char_to_base : Char → Option Base
  | 'A' => some Base.A
  | 'T' => some Base.T
  | 'G' => some Base.G
  | 'C' => some Base.C
  | _   => none

def base_to_char : Base → Char
  | Base.A => 'A'
  | Base.T => 'T'
  | Base.G => 'G'
  | Base.C => 'C'

def complement : Base → Base
  | Base.A => Base.T
  | Base.T => Base.A
  | Base.G => Base.C
  | Base.C => Base.G

def complement_char (c : Char) : Char :=
  match char_to_base c with
  | some b => base_to_char (complement b)
  | none   => c

def rcList (l : List Char) : List Char :=
  l.reverse.map complement_char

def reverse_complement (s : String) : String :=
  (rcList s.toList).asString

def IsDNAChar (c : Char) : Prop := ∃ b, char_to_base c = some b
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

theorem char_to_base_base_to_char (b : Base) :
    char_to_base (base_to_char b) = some b := by
  cases b <;> rfl

theorem eq_base_to_char_of_char_to_base {c : Char} {b : Base}
    (h : char_to_base c = some b) : c = base_to_char b := by
  unfold char_to_base at h
  split at h <;> simp_all [base_to_char]

theorem complement_char_base_to_char (b : Base) :
    complement_char (base_to_char b) = base_to_char (complement b) := by
  simp [complement_char, char_to_base_base_to_char]

theorem complement_char_of_not_dna {c : Char} (h : char_to_base c = none) :
    complement_char c = c := by
  simp [complement_char, h]

theorem complement_char_involutive {c : Char} (hc : IsDNAChar c) :
    complement_char (complement_char c) = c := by
  obtain ⟨b, hb⟩ := hc
  have hc' : c = base_to_char b := eq_base_to_char_of_char_to_base hb
  subst hc'
  rw [complement_char_base_to_char, complement_char_base_to_char, complement_involutive]

theorem rcList_length (l : List Char) : (rcList l).length = l.length := by
  simp [rcList]

theorem rcList_involutive (l : List Char) (h : ∀ c ∈ l, IsDNAChar c) :
    rcList (rcList l) = l := by
  have key : l.map (fun c => complement_char (complement_char c)) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : complement_char (complement_char x) = x :=
        complement_char_involutive (h x (by simp))
      have hxs := ih (fun c hc => h c (by simp [hc]))
      simp [hx, hxs]
  unfold rcList
  simpa [List.map_map, Function.comp_def] using key

theorem reverse_complement_involutive (s : String) (h : IsDNAString s) :
    reverse_complement (reverse_complement s) = s := by
  have key := rcList_involutive s.toList h
  calc reverse_complement (reverse_complement s)
      = (rcList (rcList s.toList)).asString := rfl
    _ = s.toList.asString := by rw [key]
    _ = s := by cases s; rfl

theorem reverse_complement_length (s : String) :
    (reverse_complement s).length = s.length := by
  simp [reverse_complement, rcList]

/-! ============================================================
  ## 2. Codon
  ============================================================ -/

structure Codon where
  b1 : Base
  b2 : Base
  b3 : Base
  deriving Repr, DecidableEq, Inhabited

def string_to_codon (s : String) : Option Codon :=
  match s.toList.map char_to_base with
  | [some b1, some b2, some b3] => some ⟨b1, b2, b3⟩
  | _ => none

def codon_to_string (c : Codon) : String :=
  String.mk [base_to_char c.b1, base_to_char c.b2, base_to_char c.b3]

def codonRC (c : Codon) : Codon :=
  ⟨complement c.b3, complement c.b2, complement c.b1⟩

def allCodons : List Codon :=
  allBases.flatMap fun b1 =>
    allBases.flatMap fun b2 =>
      allBases.map fun b3 => ⟨b1, b2, b3⟩

theorem allCodons_length : allCodons.length = 64 := by decide
theorem allCodons_nodup : allCodons.Nodup := by decide
theorem allCodons_complete (c : Codon) : c ∈ allCodons := by
  cases c with | mk b1 b2 b3 => cases b1 <;> cases b2 <;> cases b3 <;> decide

theorem string_to_codon_codon_to_string (c : Codon) :
    string_to_codon (codon_to_string c) = some c := by
  cases c with
  | mk b1 b2 b3 =>
    cases b1 <;> cases b2 <;> cases b3 <;>
      first | rfl | simp [string_to_codon, codon_to_string, char_to_base_base_to_char]

theorem string_to_codon_none_of_length {s : String} (h : s.toList.length ≠ 3) :
    string_to_codon s = none := by
  unfold string_to_codon
  have hlen : (s.toList.map char_to_base).length ≠ 3 := by simpa using h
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
  ## 3. AminoAcid - 標準遺伝暗号表 64完全版
  ============================================================ -/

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

def startCodon : Codon := ⟨Base.A, Base.T, Base.G⟩

def IsStopCodon (c : Codon) : Prop :=
  c = ⟨Base.T, Base.A, Base.A⟩ ∨
  c = ⟨Base.T, Base.A, Base.G⟩ ∨
  c = ⟨Base.T, Base.G, Base.A⟩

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
  · exact ⟨⟨Base.G, Base.C, Base.T⟩, rfl⟩ -- Ala
  · exact ⟨⟨Base.C, Base.G, Base.T⟩, rfl⟩ -- Arg
  · exact ⟨⟨Base.A, Base.A, Base.T⟩, rfl⟩ -- Asn
  · exact ⟨⟨Base.G, Base.A, Base.T⟩, rfl⟩ -- Asp
  · exact ⟨⟨Base.T, Base.G, Base.T⟩, rfl⟩ -- Cys
  · exact ⟨⟨Base.C, Base.A, Base.A⟩, rfl⟩ -- Gln
  · exact ⟨⟨Base.G, Base.A, Base.A⟩, rfl⟩ -- Glu
  · exact ⟨⟨Base.G, Base.G, Base.T⟩, rfl⟩ -- Gly
  · exact ⟨⟨Base.C, Base.A, Base.T⟩, rfl⟩ -- His
  · exact ⟨⟨Base.A, Base.T, Base.T⟩, rfl⟩ -- Ile
  · exact ⟨⟨Base.C, Base.T, Base.T⟩, rfl⟩ -- Leu
  · exact ⟨⟨Base.A, Base.A, Base.A⟩, rfl⟩ -- Lys
  · exact ⟨⟨Base.A, Base.T, Base.G⟩, rfl⟩ -- Met
  · exact ⟨⟨Base.T, Base.T, Base.T⟩, rfl⟩ -- Phe
  · exact ⟨⟨Base.C, Base.C, Base.T⟩, rfl⟩ -- Pro
  · exact ⟨⟨Base.T, Base.C, Base.T⟩, rfl⟩ -- Ser
  · exact ⟨⟨Base.A, Base.C, Base.T⟩, rfl⟩ -- Thr
  · exact ⟨⟨Base.T, Base.G, Base.G⟩, rfl⟩ -- Trp
  · exact ⟨⟨Base.T, Base.A, Base.T⟩, rfl⟩ -- Tyr
  · exact ⟨⟨Base.G, Base.T, Base.T⟩, rfl⟩ -- Val

theorem codonToAA_spot_checks :
    codonToAA ⟨Base.T, Base.T, Base.T⟩ = some AminoAcid.Phe ∧
    codonToAA ⟨Base.G, Base.C, Base.T⟩ = some AminoAcid.Ala ∧
    codonToAA ⟨Base.A, Base.A, Base.A⟩ = some AminoAcid.Lys ∧
    codonToAA ⟨Base.G, Base.G, Base.G⟩ = some AminoAcid.Gly ∧
    codonToAA ⟨Base.T, Base.G, Base.G⟩ = some AminoAcid.Trp := by
  decide

/-! ============================================================
  ## 4. Protein + Quality Metrics
  ============================================================ -/

inductive ProteinRole : Type
  | Structural | Enzyme | Transcription | Signal
  deriving Repr, DecidableEq, Inhabited

structure Protein where
  seq : List AminoAcid
  role : ProteinRole
  deriving Repr, Inhabited

/-- 1コドンのGC数 (0..3) -/
def gcOfCodon (c : Codon) : Nat :=
  (if c.b1 = Base.G ∨ c.b1 = Base.C then 1 else 0) +
  (if c.b2 = Base.G ∨ c.b2 = Base.C then 1 else 0) +
  (if c.b3 = Base.G ∨ c.b3 = Base.C then 1 else 0)

theorem gcOfCodon_le_three (c : Codon) : gcOfCodon c ≤ 3 := by
  unfold gcOfCodon
  by_cases h1 : c.b1 = Base.G ∨ c.b1 = Base.C <;> by_cases h2 : c.b2 = Base.G ∨ c.b2 = Base.C <;> by_cases h3 : c.b3 = Base.G ∨ c.b3 = Base.C <;> simp [h1, h2, h3]

/-- コドン列のGC総数 -/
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

/-- GC含量: 0..1000 (パーミル) -/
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
  ## 5. Cell
  ============================================================ -/

inductive CellState : Type
  | Stem | IPS | Direct | Differentiated
  deriving Repr, DecidableEq, Inhabited

structure Cell where
  proteins : List Protein
  state : CellState
  deriving Repr, Inhabited

def CellInvariant (c : Cell) : Prop :=
  c.state = CellState.IPS → ∃ pr ∈ c.proteins, pr.role = ProteinRole.Transcription

instance : Spec Cell where
  invariant := CellInvariant
  decidableInvariant := fun c => by
    unfold CellInvariant
    infer_instance

/-! ============================================================
  ## 6. Protocol - 検証付きプロトコル
  ============================================================ -/

structure Protocol where
  name : String
  requiredRoles : List ProteinRole
  targetState : CellState
  deriving Repr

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

/-! ============================================================
  ## 7. 細胞状態遷移 - Verified Transition
  ============================================================ -/

def applyProtocol (p : Protocol) (c : Cell) (h : CanApply p c) : Cell :=
  { proteins := c.proteins, state := p.targetState }

/-- 遷移先が IPS の場合、不変条件が保存される (IPSProtocolの場合) -/
theorem applyProtocol_IPS_preserves (c : Cell) (h : CanApply IPSProtocol c) :
    CellInvariant (applyProtocol IPSProtocol c h) := by
  intro _
  exact (canApply_IPS_iff c).mp h

/-- 遷移先が Direct の場合、不変条件は自明に保存される (IPSでないから) -/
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

/-! ============================================================
  ## 8. 具体例: 体細胞 -> iPS
  ============================================================ -/

def oct4 : Protein := { seq := [], role := ProteinRole.Transcription }

def somaticCell : Cell := { proteins := , state := CellState.Differentiated }

theorem somatic_canApply_IPS : CanApply IPSProtocol somaticCell :=
  (canApplyB_iff _ _).mp (by decide)

theorem somatic_to_IPS :
    (applyProtocol IPSProtocol somaticCell somatic_canApply_IPS).state = CellState.IPS := rfl

theorem somatic_IPS_invariant :
    CellInvariant (applyProtocol IPSProtocol somaticCell somatic_canApply_IPS) :=
  applyProtocol_IPS_preserves somaticCell somatic_canApply_IPS

/-! ============================================================
  ## 9. タンパク質合成 - Transcription -> Translation -> Synthesis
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

def transcribe (s : String) : String :=
  (s.toList.map fun c =>
    match char_to_base c with
    | some b =>
        match dnaToRNA b with
        | RNABase.A => 'A'
        | RNABase.U => 'U'
        | RNABase.G => 'G'
        | RNABase.C => 'C'
    | none => c).asString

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
  deriving Repr, Inhabited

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

/-- mRNA安定性スコア: GC含量と一致する抽象モデル -/
def mRNAStability (codons : List Codon) : Nat := gcContentPerMille codons

theorem mRNAStability_eq_gc (codons : List Codon) :
    mRNAStability codons = gcContentPerMille codons := rfl

theorem mRNAStability_bounded (codons : List Codon) :
    mRNAStability codons ≤ 1000 := gcContent_bounded codons

def isEfficient (codons : List Codon) : Prop :=
  codons ≠ [] ∧ (translateCodons codons).terminated = true

/-! ### 転写の定理 -/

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

/-! ### 翻訳の定理 -/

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

/-! ### 合成の定理 -/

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

/-! ### MIT核心: パイプライン健全性 + 完全性 -/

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

/-! ### 具体例: ATG - GCT - TAA -/

def exampleCodons : List Codon :=
  [⟨Base.A, Base.T, Base.G⟩, ⟨Base.G, Base.C, Base.T⟩, ⟨Base.T, Base.A, Base.A⟩]

theorem example_translate :
    translateCodons exampleCodons =
      { seq := [AminoAcid.Met, AminoAcid.Ala], terminated := true } := rfl

theorem example_synthesize :
    dnaToProtein exampleCodons ProteinRole.Enzyme =
      some { seq := [AminoAcid.Met, AminoAcid.Ala], role := ProteinRole.Enzyme } := rfl

theorem example_transcribe :
    transcribe "ATGGCTTAA" = "AUGGCUUAA" := rfl

theorem example_gc_content :
    gcContentPerMille exampleCodons = 444 := by decide

theorem example_stability :
    mRNAStability exampleCodons = 444 := by decide

theorem example_pipeline_sound :
    ∀ p, dnaToProtein exampleCodons ProteinRole.Enzyme = some p →
      p.seq = [AminoAcid.Met, AminoAcid.Ala] := by
  intro p h
  exact (pipeline_sound exampleCodons ProteinRole.Enzyme p h).1

end Bio
