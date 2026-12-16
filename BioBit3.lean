/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Bit-Encoded DNA Replication (Antiparallel Complementary Synthesis)
  & DNA Repair (Bitwise Mismatch Detection, Template-Guided Repair, Codon Parity)
  with Core Verification Theorems (sorry = 0).

  Lean 4 core only (no Mathlib dependency).
-/

namespace BioBitReplicationAndRepair

/-! ============================================================
  ## 1. 2-bit Base & 6-bit Codon Primitives
  ============================================================ -/

/-- 2-bit nucleotide encoding:
    0b00 = A, 0b01 = T, 0b10 = G, 0b11 = C -/
abbrev Nuc2 := BitVec 2

def bA : Nuc2 := 0b00#2
def bT : Nuc2 := 0b01#2
def bG : Nuc2 := 0b10#2
def bC : Nuc2 := 0b11#2

/-- 6-bit codon word: bits [5:4] = b1, bits [3:2] = b2, bits [1:0] = b3 -/
abbrev Codon6 := BitVec 6

def packCodon6 (b1 b2 b3 : Nuc2) : Codon6 :=
  (b1.zeroExtend 6 <<< 4) ||| (b2.zeroExtend 6 <<< 2) ||| b3.zeroExtend 6

def unpackCodon6 (c : Codon6) : Nuc2 × Nuc2 × Nuc2 :=
  ((c >>> 4).truncate 2, (c >>> 2).truncate 2, c.truncate 2)

theorem pack_unpack_codon6 (b1 b2 b3 : Nuc2) :
    unpackCodon6 (packCodon6 b1 b2 b3) = (b1, b2, b3) := by
  bv_decide

theorem unpack_pack_codon6 (c : Codon6) :
    let (b1, b2, b3) := unpackCodon6 c
    packCodon6 b1 b2 b3 = c := by
  bv_decide

/-! ============================================================
  ## 2. DNA Replication (Bitwise Complement & Antiparallel Copy)
  ============================================================ -/

/-- Watson-Crick complement via bit-0 XOR:
    0b00 (A) <-> 0b01 (T), 0b10 (G) <-> 0b11 (C). -/
def complementNuc2 (b : Nuc2) : Nuc2 :=
  b ^^^ 0b01#2

theorem complementNuc2_involutive (b : Nuc2) :
    complementNuc2 (complementNuc2 b) = b := by
  bv_decide

theorem complementNuc2_ne_self (b : Nuc2) :
    complementNuc2 b ≠ b := by
  bv_decide

/-- Complementary base sequence (same orientation). -/
def complementStrand2 (s : List Nuc2) : List Nuc2 :=
  s.map complementNuc2

/-- Antiparallel reverse-complement strand (5' -> 3' synthesized from 3' -> 5' template). -/
def replicateStrand2 (template : List Nuc2) : List Nuc2 :=
  (complementStrand2 template).reverse

/-- Reverse-complement replication of a single 6-bit codon. -/
def replicateCodon6 (c : Codon6) : Codon6 :=
  let (b1, b2, b3) := unpackCodon6 c
  packCodon6 (complementNuc2 b3) (complementNuc2 b2) (complementNuc2 b1)

/-- Antiparallel replication of a 6-bit codon list. -/
def replicateCodonStream6 (cs : List Codon6) : List Codon6 :=
  (cs.map replicateCodon6).reverse

structure Duplex2 where
  template : List Nuc2
  nascent  : List Nuc2
  deriving Repr, DecidableEq, Inhabited

/-- Replicates a template strand into a matched DNA duplex (aligned in template orientation). -/
def synthesizeDuplex2 (template : List Nuc2) : Duplex2 :=
  { template := template, nascent := complementStrand2 template }

/-! --- Replication Theorems --- -/

theorem complementStrand2_involutive (s : List Nuc2) :
    complementStrand2 (complementStrand2 s) = s := by
  induction s with
  | nil => rfl
  | cons b rest ih =>
      simp [complementStrand2, complementNuc2_involutive, ih]

theorem replicateStrand2_involutive (s : List Nuc2) :
    replicateStrand2 (replicateStrand2 s) = s := by
  unfold replicateStrand2 complementStrand2
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    complementNuc2_involutive]

theorem replicateStrand2_length (s : List Nuc2) :
    (replicateStrand2 s).length = s.length := by
  simp [replicateStrand2, complementStrand2]

theorem replicateCodon6_involutive (c : Codon6) :
    replicateCodon6 (replicateCodon6 c) = c := by
  bv_decide

theorem replicateCodonStream6_involutive (cs : List Codon6) :
    replicateCodonStream6 (replicateCodonStream6 cs) = cs := by
  unfold replicateCodonStream6
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    replicateCodon6_involutive]

/-! ============================================================
  ## 3. DNA Repair (Mismatch Detection, Repair & Codon Parity)
  ============================================================ -/

/-- Bitwise base-pair check: valid pairs satisfy `b1 ^^^ b2 == 0b01#2`. -/
def isBasePairMatch2 (b1 b2 : Nuc2) : Bool :=
  (b1 ^^^ b2) == 0b01#2

theorem isBasePairMatch2_complement (b : Nuc2) :
    isBasePairMatch2 b (complementNuc2 b) = true := by
  bv_decide

theorem isBasePairMatch2_eq_iff (b1 b2 : Nuc2) :
    isBasePairMatch2 b1 b2 = true ↔ b2 = complementNuc2 b1 := by
  revert b1 b2
  decide

/-- Checks whether every aligned base pair in a duplex is intact. -/
def isDuplexIntact2 : List Nuc2 → List Nuc2 → Bool
  | [], [] => true
  | t :: ts, n :: ns => isBasePairMatch2 t n && isDuplexIntact2 ts ns
  | _, _ => false

/-- Counts mismatched base positions between a template and a damaged nascent strand. -/
def countMismatches2 : List Nuc2 → List Nuc2 → Nat
  | [], [] => 0
  | t :: ts, n :: ns =>
      (if isBasePairMatch2 t n then 0 else 1) + countMismatches2 ts ns
  | ts, ns => ts.length + ns.length

/-- Template-guided DNA mismatch repair on aligned 2-bit strands:
    preserves intact pairs and overwrites mismatched bits using `complementNuc2 t`. -/
def repairStrand2 : List Nuc2 → List Nuc2 → List Nuc2
  | [], _ => []
  | _ :: _, [] => []
  | t :: ts, n :: ns =>
      let fixed := if isBasePairMatch2 t n then n else complementNuc2 t
      fixed :: repairStrand2 ts ns

def repairDuplex2 (d : Duplex2) : Duplex2 :=
  { template := d.template, nascent := repairStrand2 d.template d.nascent }

/-- 6-bit codon mismatch mask: non-zero 2-bit lanes indicate mutated base positions. -/
def codonMismatchMask6 (templateC nascentC : Codon6) : Codon6 :=
  (templateC ^^^ nascentC) ^^^ 0b010101#6

/-- Template-guided 6-bit codon repair: restores exact complementary 6-bit codon. -/
def repairCodon6 (templateC nascentC : Codon6) : Codon6 :=
  if codonMismatchMask6 templateC nascentC == 0b000000#6 then
    nascentC
  else
    templateC ^^^ 0b010101#6

/-- 2-bit longitudinal parity across the 3 bases of a 6-bit codon (`b1 ^^^ b2 ^^^ b3`). -/
def codonParity2 (c : Codon6) : Nuc2 :=
  let (b1, b2, b3) := unpackCodon6 c
  b1 ^^^ b2 ^^^ b3

def verifyCodonParity (c : Codon6) (expectedParity : Nuc2) : Bool :=
  codonParity2 c == expectedParity

/-! --- Repair & Error-Detection Theorems --- -/

theorem synthesizeDuplex2_intact (template : List Nuc2) :
    isDuplexIntact2 (synthesizeDuplex2 template).template (synthesizeDuplex2 template).nascent = true := by
  induction template with
  | nil => rfl
  | cons b rest ih =>
      simp [synthesizeDuplex2, complementStrand2, isDuplexIntact2,
        isBasePairMatch2_complement, ih]

theorem repairStrand2_restores_complement (template nascent : List Nuc2)
    (hlen : template.length = nascent.length) :
    repairStrand2 template nascent = complementStrand2 template := by
  induction template generalizing nascent with
  | nil =>
      cases nascent <;> simp at hlen ⊢
  | cons t ts ih =>
      cases nascent with
      | nil => simp at hlen
      | cons n ns =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [repairStrand2, complementStrand2, List.map_cons, List.cons.injEq]
          refine ⟨?_, ih ns hlen⟩
          cases hmatch : isBasePairMatch2 t n with
          | true =>
              exact (isBasePairMatch2_eq_iff t n).mp hmatch
          | false =>
              rfl

theorem repairDuplex2_sound (d : Duplex2) (hlen : d.template.length = d.nascent.length) :
    isDuplexIntact2 (repairDuplex2 d).template (repairDuplex2 d).nascent = true := by
  have hrep : repairStrand2 d.template d.nascent = complementStrand2 d.template :=
    repairStrand2_restores_complement d.template d.nascent hlen
  simpa [repairDuplex2, hrep] using synthesizeDuplex2_intact d.template

theorem repairDuplex2_zero_mismatches (d : Duplex2) (hlen : d.template.length = d.nascent.length) :
    countMismatches2 (repairDuplex2 d).template (repairDuplex2 d).nascent = 0 := by
  have hrep : repairStrand2 d.template d.nascent = complementStrand2 d.template :=
    repairStrand2_restores_complement d.template d.nascent hlen
  simp only [repairDuplex2, hrep]
  induction d.template with
  | nil => rfl
  | cons t ts ih =>
      simp [complementStrand2, countMismatches2, isBasePairMatch2_complement, ih]

theorem repairCodon6_sound (templateC nascentC : Codon6) :
    repairCodon6 templateC nascentC = templateC ^^^ 0b010101#6 := by
  bv_decide

theorem single_base_mutation_detected_by_parity
    (b1 b2 b3 b1' : Nuc2) (hmut : b1' ≠ b1) :
    verifyCodonParity (packCodon6 b1' b2 b3) (codonParity2 (packCodon6 b1 b2 b3)) = false := by
  revert b1 b2 b3 b1' hmut
  decide

/-! --- Concrete Verification Examples --- -/

def sampleTemplate : List Nuc2 := [bA, bT, bG, bC]
def damagedNascent : List Nuc2 := [bT, bG, bC, bG] -- position 1 mutated (A -> G)

theorem sample_mismatch_count :
    countMismatches2 sampleTemplate damagedNascent = 1 := by
  decide

theorem sample_repaired_nascent :
    repairStrand2 sampleTemplate damagedNascent = [bT, bA, bC, bG] := by
  decide

theorem sample_repaired_intact :
    isDuplexIntact2 sampleTemplate (repairStrand2 sampleTemplate damagedNascent) = true := by
  decide

end BioBitReplicationAndRepair
