/-
  License: Apache 2.0 / CC BY 4.0
  Author: Takeo Yamamoto

  細胞構造に合わせて DNA → Codon → AminoAcid → Protein → Cell → Protocol
  → タンパク質合成 までを一つに統合した抽象モデル。（定理化版・標準遺伝暗号表64完全版）

  Lean 4 core のみで動作（Mathlib 不要）。
-/

namespace Bio

/-! ## 1. DNA塩基 -/

/-- DNA塩基（Takeoの4bit構造と同型） -/
inductive Base : Type
  | A | T | G | C
  deriving Repr, DecidableEq

/-- Char → Base の安全変換 -/
def char_to_base : Char → Option Base
  | 'A' => some Base.A
  | 'T' => some Base.T
  | 'G' => some Base.G
  | 'C' => some Base.C
  | _   => none

/-- Base → Char（char_to_base の逆） -/
def base_to_char : Base → Char
  | Base.A => 'A'
  | Base.T => 'T'
  | Base.G => 'G'
  | Base.C => 'C'

/-- 相補的塩基 -/
def complement : Base → Base
  | Base.A => Base.T
  | Base.T => Base.A
  | Base.G => Base.C
  | Base.C => Base.G

/-- 1文字の相補（塩基でない文字はそのまま） -/
def complement_char (c : Char) : Char :=
  match char_to_base c with
  | some b => base_to_char (complement b)
  | none   => c

/-- リスト版 reverse_complement -/
def rcList (l : List Char) : List Char :=
  l.reverse.map complement_char

/-- reverse_complement（元の定義と同じ計算内容） -/
def reverse_complement (s : String) : String :=
  (rcList s.toList).asString

/-- 文字が DNA 塩基文字（A/T/G/C）であること -/
def IsDNAChar (c : Char) : Prop := ∃ b, char_to_base c = some b

/-- 文字列がすべて DNA 塩基文字からなること -/
def IsDNAString (s : String) : Prop := ∀ c ∈ s.toList, IsDNAChar c

/-! ### 塩基に関する定理 -/

/-- 相補は対合 -/
theorem complement_involutive (b : Base) : complement (complement b) = b := by
  cases b <;> rfl

/-- 相補は自分自身にならない -/
theorem complement_ne_self (b : Base) : complement b ≠ b := by
  cases b <;> decide

/-- 相補は単射 -/
theorem complement_injective {a b : Base} (h : complement a = complement b) : a = b := by
  have := congrArg complement h
  rwa [complement_involutive, complement_involutive] at this

/-- 相補は全射（対合から従う） -/
theorem complement_surjective (b : Base) : ∃ a, complement a = b :=
  ⟨complement b, complement_involutive b⟩

/-- Char → Base → Char のラウンドトリップ（Base 起点） -/
theorem char_to_base_base_to_char (b : Base) :
    char_to_base (base_to_char b) = some b := by
  cases b <;> first | rfl | decide | simp [char_to_base, base_to_char]

/-- char_to_base が成功するなら、その文字は base_to_char の像 -/
theorem eq_base_to_char_of_char_to_base {c : Char} {b : Base}
    (h : char_to_base c = some b) : c = base_to_char b := by
  unfold char_to_base at h
  split at h <;> simp_all [base_to_char]

/-- 文字レベルの相補は塩基レベルの相補と整合 -/
theorem complement_char_base_to_char (b : Base) :
    complement_char (base_to_char b) = base_to_char (complement b) := by
  simp [complement_char, char_to_base_base_to_char]

/-- 塩基でない文字は相補で不変 -/
theorem complement_char_of_not_dna {c : Char} (h : char_to_base c = none) :
    complement_char c = c := by
  simp [complement_char, h]

/-- DNA文字に対して complement_char は対合 -/
theorem complement_char_involutive {c : Char} (hc : IsDNAChar c) :
    complement_char (complement_char c) = c := by
  obtain ⟨b, hb⟩ := hc
  have hc' : c = base_to_char b := eq_base_to_char_of_char_to_base hb
  subst hc'
  rw [complement_char_base_to_char, complement_char_base_to_char, complement_involutive]

/-! ### reverse_complement の定理 -/

/-- 長さ保存 -/
theorem rcList_length (l : List Char) : (rcList l).length = l.length := by
  simp [rcList]

/-- DNA 列に対して reverse_complement（リスト版）は対合 -/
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

/-- DNA 文字列に対して reverse_complement は対合：rc (rc s) = s -/
theorem reverse_complement_involutive (s : String) (h : IsDNAString s) :
    reverse_complement (reverse_complement s) = s := by
  have key := rcList_involutive s.toList h
  calc reverse_complement (reverse_complement s)
      = (rcList (rcList s.toList)).asString := rfl
    _ = s.toList.asString := by rw [key]
    _ = s := by cases s; rfl

/-! ## 2. Codon（3塩基） -/

structure Codon where
  b1 : Base
  b2 : Base
  b3 : Base
  deriving Repr, DecidableEq

/-- String → Codon の安全変換 -/
def string_to_codon (s : String) : Option Codon :=
  match s.toList.map char_to_base with
  | [some b1, some b2, some b3] => some ⟨b1, b2, b3⟩
  | _ => none

/-- Codon → String -/
def codon_to_string (c : Codon) : String :=
  String.mk [base_to_char c.b1, base_to_char c.b2, base_to_char c.b3]

/-- コドンの逆相補 -/
def codonRC (c : Codon) : Codon :=
  ⟨complement c.b3, complement c.b2, complement c.b1⟩

/-- String ↔ Codon のラウンドトリップ -/
theorem string_to_codon_codon_to_string (c : Codon) :
    string_to_codon (codon_to_string c) = some c := by
  cases c with
  | mk b1 b2 b3 =>
    cases b1 <;> cases b2 <;> cases b3 <;>
      first | rfl | simp [string_to_codon, codon_to_string, char_to_base_base_to_char]

/-- 長さが 3 でない文字列は Codon にならない -/
theorem string_to_codon_none_of_length {s : String} (h : s.toList.length ≠ 3) :
    string_to_codon s = none := by
  unfold string_to_codon
  have hlen : (s.toList.map char_to_base).length ≠ 3 := by simpa using h
  split
  · rename_i b1 b2 b3 heq
    rw [heq] at hlen
    exact absurd rfl hlen
  · rfl

/-- 逆相補は対合 -/
theorem codonRC_involutive (c : Codon) : codonRC (codonRC c) = c := by
  cases c with
  | mk b1 b2 b3 =>
    simp [codonRC, complement_involutive]

/-- 開始コドン ATG の逆相補は CAT -/
theorem codonRC_ATG : codonRC ⟨Base.A, Base.T, Base.G⟩ = ⟨Base.C, Base.A, Base.T⟩ := rfl

/-! ## 3. アミノ酸（20種類・標準遺伝暗号表・64完全版） -/

inductive AminoAcid : Type
  | Ala | Arg | Asn | Asp | Cys
  | Gln | Glu | Gly | His | Ile
  | Leu | Lys | Met | Phe | Pro
  | Ser | Thr | Trp | Tyr | Val
  deriving Repr, DecidableEq

/-- Codon → AminoAcid（標準遺伝暗号表・64コドン完全版） -/
def codonToAA : Codon → Option AminoAcid
  | ⟨Base.T, Base.T, Base.T⟩ => some AminoAcid.Phe  -- TTT
  | ⟨Base.T, Base.T, Base.C⟩ => some AminoAcid.Phe  -- TTC
  | ⟨Base.T, Base.T, Base.A⟩ => some AminoAcid.Leu  -- TTA
  | ⟨Base.T, Base.T, Base.G⟩ => some AminoAcid.Leu  -- TTG
  | ⟨Base.T, Base.C, Base.T⟩ => some AminoAcid.Ser  -- TCT
  | ⟨Base.T, Base.C, Base.C⟩ => some AminoAcid.Ser  -- TCC
  | ⟨Base.T, Base.C, Base.A⟩ => some AminoAcid.Ser  -- TCA
  | ⟨Base.T, Base.C, Base.G⟩ => some AminoAcid.Ser  -- TCG
  | ⟨Base.T, Base.A, Base.T⟩ => some AminoAcid.Tyr  -- TAT
  | ⟨Base.T, Base.A, Base.C⟩ => some AminoAcid.Tyr  -- TAC
  | ⟨Base.T, Base.A, Base.A⟩ => none                 -- TAA 終止
  | ⟨Base.T, Base.A, Base.G⟩ => none                 -- TAG 終止
  | ⟨Base.T, Base.G, Base.T⟩ => some AminoAcid.Cys  -- TGT
  | ⟨Base.T, Base.G, Base.C⟩ => some AminoAcid.Cys  -- TGC
  | ⟨Base.T, Base.G, Base.A⟩ => none                 -- TGA 終止
  | ⟨Base.T, Base.G, Base.G⟩ => some AminoAcid.Trp  -- TGG
  | ⟨Base.C, Base.T, Base.T⟩ => some AminoAcid.Leu  -- CTT
  | ⟨Base.C, Base.T, Base.C⟩ => some AminoAcid.Leu  -- CTC
  | ⟨Base.C, Base.T, Base.A⟩ => some AminoAcid.Leu  -- CTA
  | ⟨Base.C, Base.T, Base.G⟩ => some AminoAcid.Leu  -- CTG
  | ⟨Base.C, Base.C, Base.T⟩ => some AminoAcid.Pro  -- CCT
  | ⟨Base.C, Base.C, Base.C⟩ => some AminoAcid.Pro  -- CCC
  | ⟨Base.C, Base.C, Base.A⟩ => some AminoAcid.Pro  -- CCA
  | ⟨Base.C, Base.C, Base.G⟩ => some AminoAcid.Pro  -- CCG
  | ⟨Base.C, Base.A, Base.T⟩ => some AminoAcid.His  -- CAT
  | ⟨Base.C, Base.A, Base.C⟩ => some AminoAcid.His  -- CAC
  | ⟨Base.C, Base.A, Base.A⟩ => some AminoAcid.Gln  -- CAA
  | ⟨Base.C, Base.A, Base.G⟩ => some AminoAcid.Gln  -- CAG
  | ⟨Base.C, Base.G, Base.T⟩ => some AminoAcid.Arg  -- CGT
  | ⟨Base.C, Base.G, Base.C⟩ => some AminoAcid.Arg  -- CGC
  | ⟨Base.C, Base.G, Base.A⟩ => some AminoAcid.Arg  -- CGA
  | ⟨Base.C, Base.G, Base.G⟩ => some AminoAcid.Arg  -- CGG
  | ⟨Base.A, Base.T, Base.T⟩ => some AminoAcid.Ile  -- ATT
  | ⟨Base.A, Base.T, Base.C⟩ => some AminoAcid.Ile  -- ATC
  | ⟨Base.A, Base.T, Base.A⟩ => some AminoAcid.Ile  -- ATA
  | ⟨Base.A, Base.T, Base.G⟩ => some AminoAcid.Met  -- ATG 開始
  | ⟨Base.A, Base.C, Base.T⟩ => some AminoAcid.Thr  -- ACT
  | ⟨Base.A, Base.C, Base.C⟩ => some AminoAcid.Thr  -- ACC
  | ⟨Base.A, Base.C, Base.A⟩ => some AminoAcid.Thr  -- ACA
  | ⟨Base.A, Base.C, Base.G⟩ => some AminoAcid.Thr  -- ACG
  | ⟨Base.A, Base.A, Base.T⟩ => some AminoAcid.Asn  -- AAT
  | ⟨Base.A, Base.A, Base.C⟩ => some AminoAcid.Asn  -- AAC
  | ⟨Base.A, Base.A, Base.A⟩ => some AminoAcid.Lys  -- AAA
  | ⟨Base.A, Base.A, Base.G⟩ => some AminoAcid.Lys  -- AAG
  | ⟨Base.A, Base.G, Base.T⟩ => some AminoAcid.Ser  -- AGT
  | ⟨Base.A, Base.G, Base.C⟩ => some AminoAcid.Ser  -- AGC
  | ⟨Base.A, Base.G, Base.A⟩ => some AminoAcid.Arg  -- AGA
  | ⟨Base.A, Base.G, Base.G⟩ => some AminoAcid.Arg  -- AGG
  | ⟨Base.G, Base.T, Base.T⟩ => some AminoAcid.Val  -- GTT
  | ⟨Base.G, Base.T, Base.C⟩ => some AminoAcid.Val  -- GTC
  | ⟨Base.G, Base.T, Base.A⟩ => some AminoAcid.Val  -- GTA
  | ⟨Base.G, Base.T, Base.G⟩ => some AminoAcid.Val  -- GTG
  | ⟨Base.G, Base.C, Base.T⟩ => some AminoAcid.Ala  -- GCT
  | ⟨Base.G, Base.C, Base.C⟩ => some AminoAcid.Ala  -- GCC
  | ⟨Base.G, Base.C, Base.A⟩ => some AminoAcid.Ala  -- GCA
  | ⟨Base.G, Base.C, Base.G⟩ => some AminoAcid.Ala  -- GCG
  | ⟨Base.G, Base.A, Base.T⟩ => some AminoAcid.Asp  -- GAT
  | ⟨Base.G, Base.A, Base.C⟩ => some AminoAcid.Asp  -- GAC
  | ⟨Base.G, Base.A, Base.A⟩ => some AminoAcid.Glu  -- GAA
  | ⟨Base.G, Base.A, Base.G⟩ => some AminoAcid.Glu  -- GAG
  | ⟨Base.G, Base.G, Base.T⟩ => some AminoAcid.Gly  -- GGT
  | ⟨Base.G, Base.G, Base.C⟩ => some AminoAcid.Gly  -- GGC
  | ⟨Base.G, Base.G, Base.A⟩ => some AminoAcid.Gly  -- GGA
  | ⟨Base.G, Base.G, Base.G⟩ => some AminoAcid.Gly  -- GGG

/-- 開始コドン -/
def startCodon : Codon := ⟨Base.A, Base.T, Base.G⟩

/-- 終止コドンであること -/
def IsStopCodon (c : Codon) : Prop :=
  c = ⟨Base.T, Base.A, Base.A⟩ ∨
  c = ⟨Base.T, Base.A, Base.G⟩ ∨
  c = ⟨Base.T, Base.G, Base.A⟩

/-- 旧互換：終止コドンの代表（TAA） -/
def stopCodon : Codon := ⟨Base.T, Base.A, Base.A⟩

theorem codonToAA_start : codonToAA startCodon = some AminoAcid.Met := rfl

theorem codonToAA_stop_TAA : codonToAA ⟨Base.T, Base.A, Base.A⟩ = none := rfl
theorem codonToAA_stop_TAG : codonToAA ⟨Base.T, Base.A, Base.G⟩ = none := rfl
theorem codonToAA_stop_TGA : codonToAA ⟨Base.T, Base.G, Base.A⟩ = none := rfl

/-- 終止コドンだけが「アミノ酸なし」になる（完全版） -/
theorem codonToAA_eq_none_iff (c : Codon) : codonToAA c = none ↔ IsStopCodon c := by
  cases c with
  | mk b1 b2 b3 =>
    cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- 終止コドン以外は必ずアミノ酸に翻訳される -/
theorem codonToAA_isSome {c : Codon} (h : ¬ IsStopCodon c) :
    ∃ a, codonToAA c = some a := by
  cases hc : codonToAA c with
  | none => exact absurd ((codonToAA_eq_none_iff c).mp hc) h
  | some a => exact ⟨a, rfl⟩

/-- Met を与えるのは開始コドンのみ -/
theorem codonToAA_eq_Met_iff (c : Codon) :
    codonToAA c = some AminoAcid.Met ↔ c = startCodon := by
  cases c with
  | mk b1 b2 b3 =>
    cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- 縮重（非単射）：異なるコドンが同じアミノ酸になる -/
theorem codonToAA_not_injective :
    ∃ c₁ c₂ : Codon, c₁ ≠ c₂ ∧ codonToAA c₁ = codonToAA c₂ :=
  ⟨⟨Base.T, Base.T, Base.T⟩, ⟨Base.T, Base.T, Base.C⟩, by decide, by decide⟩

/-- 完全版のスポットチェック -/
theorem codonToAA_spot_checks :
    codonToAA ⟨Base.T, Base.T, Base.T⟩ = some AminoAcid.Phe ∧
    codonToAA ⟨Base.G, Base.C, Base.T⟩ = some AminoAcid.Ala ∧
    codonToAA ⟨Base.A, Base.A, Base.A⟩ = some AminoAcid.Lys ∧
    codonToAA ⟨Base.G, Base.G, Base.G⟩ = some AminoAcid.Gly ∧
    codonToAA ⟨Base.T, Base.G, Base.G⟩ = some AminoAcid.Trp := by
  decide

/-! ## 4. タンパク質 -/

inductive ProteinRole : Type
  | Structural      -- 細胞骨格
  | Enzyme          -- 代謝酵素
  | Transcription   -- 転写因子
  | Signal          -- シグナル伝達
  deriving Repr, DecidableEq

structure Protein where
  seq : List AminoAcid
  role : ProteinRole
  deriving Repr

/-! ## 5. 細胞 -/

inductive CellState : Type
  | Stem
  | IPS
  | Direct
  | Differentiated
  deriving Repr, DecidableEq

structure Cell where
  proteins : List Protein
  state : CellState
  deriving Repr

/-! ## 6. プロトコル -/

structure Protocol where
  name : String
  requiredRoles : List ProteinRole
  targetState : CellState

def IPSProtocol : Protocol :=
  { name := "iPS Induction",
    requiredRoles := [ProteinRole.Transcription],
    targetState := CellState.IPS }

def DirectProtocol : Protocol :=
  { name := "Direct Conversion",
    requiredRoles := [ProteinRole.Signal],
    targetState := CellState.Direct }

/-- プロトコル適用可能性（命題レベル） -/
def CanApply (p : Protocol) (c : Cell) : Prop :=
  ∀ r ∈ p.requiredRoles, ∃ pr ∈ c.proteins, pr.role = r

/-- 適用可能性の計算版（Bool） -/
def canApplyB (p : Protocol) (c : Cell) : Bool :=
  p.requiredRoles.all fun r => c.proteins.any fun pr => decide (pr.role = r)

theorem canApplyB_iff (p : Protocol) (c : Cell) :
    canApplyB p c = true ↔ CanApply p c := by
  simp [canApplyB, CanApply]

/-- CanApply は決定可能 -/
instance (p : Protocol) (c : Cell) : Decidable (CanApply p c) :=
  decidable_of_iff _ (canApplyB_iff p c)

/-! ### 適用可能性の定理 -/

/-- 必要な役割が無ければ常に適用可能 -/
theorem canApply_of_no_roles (p : Protocol) (c : Cell) (h : p.requiredRoles = []) :
    CanApply p c := by
  intro r hr
  rw [h] at hr
  cases hr

/-- 必要役割の部分集合に対する適用可能性は、より強い要求から従う -/
theorem canApply_of_subset {p q : Protocol} {c : Cell}
    (hsub : p.requiredRoles ⊆ q.requiredRoles) (h : CanApply q c) : CanApply p c := by
  unfold CanApply at h ⊢
  intro r hr
  exact h r (hsub hr)

/-- タンパク質を増やしても適用可能性は保たれる（単調性） -/
theorem canApply_mono {p : Protocol} {c c' : Cell}
    (hsub : c.proteins ⊆ c'.proteins) (h : CanApply p c) : CanApply p c' := by
  unfold CanApply at h ⊢
  intro r hr
  obtain ⟨pr, hpr, hrole⟩ := h r hr
  exact ⟨pr, hsub hpr, hrole⟩

/-- iPS 誘導が可能 ⇔ 転写因子を 1 つ以上持つ -/
theorem canApply_IPS_iff (c : Cell) :
    CanApply IPSProtocol c ↔ ∃ pr ∈ c.proteins, pr.role = ProteinRole.Transcription := by
  unfold CanApply
  constructor
  · intro h
    exact h ProteinRole.Transcription (by simp [IPSProtocol])
  · rintro ⟨pr, hpr, hrole⟩ r hr
    have hr' : r = ProteinRole.Transcription := by simpa [IPSProtocol] using hr
    subst hr'
    exact ⟨pr, hpr, hrole⟩

/-- Direct 分化が可能 ⇔ シグナル伝達タンパク質を 1 つ以上持つ -/
theorem canApply_Direct_iff (c : Cell) :
    CanApply DirectProtocol c ↔ ∃ pr ∈ c.proteins, pr.role = ProteinRole.Signal := by
  unfold CanApply
  constructor
  · intro h
    exact h ProteinRole.Signal (by simp [DirectProtocol])
  · rintro ⟨pr, hpr, hrole⟩ r hr
    have hr' : r = ProteinRole.Signal := by simpa [DirectProtocol] using hr
    subst hr'
    exact ⟨pr, hpr, hrole⟩

/-- タンパク質を持たない細胞には iPS 誘導を適用できない -/
theorem not_canApply_IPS_of_empty (s : CellState) :
    ¬ CanApply IPSProtocol ⟨[], s⟩ := by
  intro h
  obtain ⟨pr, hpr, _⟩ := h ProteinRole.Transcription (by simp [IPSProtocol])
  simp at hpr

/-- iPS と Direct の目標状態は異なる -/
theorem IPS_ne_Direct_target : IPSProtocol.targetState ≠ DirectProtocol.targetState := by
  decide

/-! ## 7. 細胞状態遷移 -/

def applyProtocol (p : Protocol) (c : Cell) (h : CanApply p c) : Cell :=
  { proteins := c.proteins, state := p.targetState }

/-- 遷移後の状態は目標状態 -/
theorem applyProtocol_state (p : Protocol) (c : Cell) (h : CanApply p c) :
    (applyProtocol p c h).state = p.targetState := rfl

/-- 遷移はタンパク質構成を変えない -/
theorem applyProtocol_proteins (p : Protocol) (c : Cell) (h : CanApply p c) :
    (applyProtocol p c h).proteins = c.proteins := rfl

/-- 遷移後も同じプロトコルは適用可能（適用可能性は保存される） -/
theorem canApply_applyProtocol (p q : Protocol) (c : Cell) (h : CanApply p c)
    (hq : CanApply q c) : CanApply q (applyProtocol p c h) := hq

/-- 冪等性：同じプロトコルを 2 回適用しても 1 回と同じ -/
theorem applyProtocol_idempotent (p : Protocol) (c : Cell) (h : CanApply p c)
    (h' : CanApply p (applyProtocol p c h)) :
    applyProtocol p (applyProtocol p c h) h' = applyProtocol p c h := rfl

/-- 合成：後に適用したプロトコルの目標状態が最終状態になる -/
theorem applyProtocol_comp_state (p q : Protocol) (c : Cell) (hp : CanApply p c)
    (hq : CanApply q (applyProtocol p c hp)) :
    (applyProtocol q (applyProtocol p c hp) hq).state = q.targetState := rfl

/-- 遷移後の細胞が目標状態にあることと、プロトコルの目標状態は一致 -/
theorem applyProtocol_state_eq_iff (p : Protocol) (c : Cell) (h : CanApply p c)
    (s : CellState) : (applyProtocol p c h).state = s ↔ p.targetState = s :=
  Iff.rfl

/-! ## 8. 具体例：体細胞 → iPS -/

def oct4 : Protein := { seq := [], role := ProteinRole.Transcription }

def somaticCell : Cell := { proteins := , state := CellState.Differentiated }

theorem somatic_canApply_IPS : CanApply IPSProtocol somaticCell :=
  (canApplyB_iff _ _).mp (by decide)

theorem somatic_to_IPS :
    (applyProtocol IPSProtocol somaticCell somatic_canApply_IPS).state = CellState.IPS := rfl

/-! ## 9. タンパク質合成モデル（転写 → 翻訳 → 合成） -/

/-- RNA塩基：DNAの T が U に置き換わる -/
inductive RNABase : Type
  | A | U | G | C
  deriving Repr, DecidableEq

/-- DNA塩基 → RNA塩基（転写の対応：T → U） -/
def dnaToRNA : Base → RNABase
  | Base.A => RNABase.A
  | Base.T => RNABase.U
  | Base.G => RNABase.G
  | Base.C => RNABase.C

/-- RNA塩基 → DNA塩基（逆対応） -/
def rnaToDNA : RNABase → Base
  | RNABase.A => Base.A
  | RNABase.U => Base.T
  | RNABase.G => Base.G
  | RNABase.C => Base.C

/-- DNA文字列 → mRNA文字列（転写：各塩基を置換） -/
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

/-- RNAコドン：RNA塩基3つ -/
structure RNACodon where
  b1 : RNABase
  b2 : RNABase
  b3 : RNABase
  deriving Repr, DecidableEq

/-- DNAコドン → RNAコドン（転写） -/
def codonTranscribe (c : Codon) : RNACodon :=
  ⟨dnaToRNA c.b1, dnaToRNA c.b2, dnaToRNA c.b3⟩

/-- RNAコドン → DNAコドン（逆転写の対応） -/
def codonReverseTranscribe (c : RNACodon) : Codon :=
  ⟨rnaToDNA c.b1, rnaToDNA c.b2, rnaToDNA c.b3⟩

/-- RNAコドン → アミノ酸（DNAコドン経由で定義） -/
def rnaCodonToAA (c : RNACodon) : Option AminoAcid :=
  codonToAA (codonReverseTranscribe c)

/-- 翻訳の結果：タンパク質の配列 + 終止したか -/
structure TranslationResult where
  seq : List AminoAcid
  terminated : Bool
  deriving Repr

/-- コドン列の翻訳：終止コドンで止まる -/
def translateCodons : List Codon → TranslationResult
  | [] => { seq := [], terminated := false }
  | c :: rest =>
      match codonToAA c with
      | none => { seq := [], terminated := true }
      | some aa =>
          let r := translateCodons rest
          { seq := aa :: r.seq, terminated := r.terminated }

/-- 翻訳結果からタンパク質を合成する -/
def synthesizeProtein (r : TranslationResult) (role : ProteinRole) : Option Protein :=
  if r.terminated then some { seq := r.seq, role := role } else none

/-- DNAコドン列 → タンパク質合成までの一括パイプライン -/
def dnaToProtein (codons : List Codon) (role : ProteinRole) : Option Protein :=
  synthesizeProtein (translateCodons codons) role

/-! ### 転写の定理 -/

/-- DNA → RNA → DNA で元に戻る -/
theorem dnaToRNA_roundtrip (b : Base) : rnaToDNA (dnaToRNA b) = b := by
  cases b <;> rfl

/-- 転写は T を U にする -/
theorem transcribe_T_to_U : dnaToRNA Base.T = RNABase.U := rfl

/-- コドン転写も往復する -/
theorem codonTranscribe_roundtrip (c : Codon) :
    codonReverseTranscribe (codonTranscribe c) = c := by
  cases c with
  | mk b1 b2 b3 =>
    simp [codonTranscribe, codonReverseTranscribe, dnaToRNA_roundtrip]

/-- RNAコドンの翻訳は、DNAコドンの翻訳と一致する -/
theorem rnaCodonToAA_eq (c : Codon) :
    rnaCodonToAA (codonTranscribe c) = codonToAA c := rfl

/-! ### 翻訳の定理 -/

/-- 空のコドン列は終止しない -/
theorem translate_nil : translateCodons [] = { seq := [], terminated := false } := rfl

/-- 終止コドン単独では、配列は空で、終止する -/
theorem translate_stop_single :
    translateCodons [stopCodon] = { seq := [], terminated := true } := rfl

/-- 終止コドンが先頭なら、後ろは読まれない -/
theorem translate_stop_head (rest : List Codon) :
    (translateCodons (stopCodon :: rest)).terminated = true := rfl

/-- 終止コドンが先頭なら、配列は空 -/
theorem translate_stop_head_seq (rest : List Codon) :
    (translateCodons (stopCodon :: rest)).seq = [] := rfl

/-- 終止コドンを含まない列は、終止しない -/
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

/-- 翻訳された配列の長さは、終止までのコドン数と一致（終止コドンを除く） -/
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

/-- 終止しなければ、タンパク質は合成されない -/
theorem synthesize_none_of_not_terminated (r : TranslationResult)
    (h : r.terminated = false) (role : ProteinRole) :
    synthesizeProtein r role = none := by
  simp [synthesizeProtein, h]

/-- 終止すれば、タンパク質が合成される -/
theorem synthesize_some_of_terminated (r : TranslationResult)
    (h : r.terminated = true) (role : ProteinRole) :
    synthesizeProtein r role = some { seq := r.seq, role := role } := by
  simp [synthesizeProtein, h]

/-- DNAコドン列が終止コドンで終われば、タンパク質が合成される -/
theorem dnaToProtein_some_of_stop (codons : List Codon) (role : ProteinRole)
    (h : codons ≠ [] ∧ (translateCodons codons).terminated = true) :
    ∃ p, dnaToProtein codons role = some p := by
  simp [dnaToProtein, synthesizeProtein, h.2]

/-- タンパク質合成は、翻訳結果の配列をそのまま保持する -/
theorem synthesize_seq (r : TranslationResult) (role : ProteinRole)
    (h : r.terminated = true) :
    (synthesizeProtein r role).map (fun p => p.seq) = some r.seq := by
  simp [synthesizeProtein, h]

/-- 合成されたタンパク質の役割は、指定した役割になる -/
theorem synthesize_role (r : TranslationResult) (role : ProteinRole)
    (h : r.terminated = true) :
    (synthesizeProtein r role).map (fun p => p.role) = some role := by
  simp [synthesizeProtein, h]

/-! ### 具体例：ATG - GCT - TAA → Alaを含むタンパク質 -/

/-- ATG（Met） - GCT（Ala） - TAA（終止） -/
def exampleCodons : List Codon :=
  [⟨Base.A, Base.T, Base.G⟩, ⟨Base.G, Base.C, Base.T⟩, ⟨Base.T, Base.A, Base.A⟩]

theorem example_translate :
    translateCodons exampleCodons =
      { seq := [AminoAcid.Met, AminoAcid.Ala], terminated := true } := rfl

theorem example_synthesize :
    dnaToProtein exampleCodons ProteinRole.Enzyme =
      some { seq := [AminoAcid.Met, AminoAcid.Ala], role := ProteinRole.Enzyme } := rfl

/-- 具体例の転写：ATG GCT TAA → AUG GCU UAA -/
theorem example_transcribe :
    transcribe "ATGGCTTAA" = "AUGGCUUAA" := rfl

end Bio
