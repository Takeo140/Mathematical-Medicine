/-
  License: Apache 2.0 
  Author: Takeo Yamamoto

  Unified Bit-Encoded Biological & Cellular Verification Suite:
    1. BioBitCore      : 2-bit Base / 6-bit Codon / 5-bit AminoAcid Synthesis & BitStream
    2. BioBitMRNA      : GC-Biased Reverse Translation & mRNA Construct Verification
    3. BioBitDupRepair : Antiparallel Replication & Bitwise Mismatch Repair / Parity
    4. BioBitIPS       : Factor Bitmasks, Multi-Stage Reprogramming & Risk Bit Control

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
-/

/-! ============================================================
  ## Layer 1: 2-bit Base / 6-bit Codon / 5-bit AminoAcid Core
  ============================================================ -/
namespace BioBitCore

/-- 2-bit nucleotide code: 0b00 = A, 0b01 = T (DNA) / U (RNA), 0b10 = G, 0b11 = C -/
abbrev Nuc2 := BitVec 2

def bA : Nuc2 := 0b00#2
def bT : Nuc2 := 0b01#2
def bU : Nuc2 := 0b01#2
def bG : Nuc2 := 0b10#2
def bC : Nuc2 := 0b11#2

/-- 6-bit codon word: [5:4] = b1, [3:2] = b2, [1:0] = b3 -/
abbrev Codon6 := BitVec 6

def packCodon6 (b1 b2 b3 : Nuc2) : Codon6 :=
  (b1.zeroExtend 6 <<< 4) ||| (b2.zeroExtend 6 <<< 2) ||| b3.zeroExtend 6

def unpackCodon6 (c : Codon6) : Nuc2 × Nuc2 × Nuc2 :=
  ((c >>> 4).truncate 2, (c >>> 2).truncate 2, c.truncate 2)

/-- 5-bit amino acid code (1..20; `none` denotes stop codons) -/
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

def stopUAA6 : Codon6 := 0b010000#6

def transcribeCodon6 (dna : Codon6) : Codon6 :=
  dna &&& 0b111111#6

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
  let bitAt (k : Nat) : Bool := ((c >>> k).truncate 1) == 0b1#1
  [bitAt 5, bitAt 4, bitAt 3, bitAt 2, bitAt 1, bitAt 0]

def codon6ListToBitStream : List Codon6 → List Bool
  | [] => []
  | c :: rest => codon6ToBitStream c ++ codon6ListToBitStream rest

def bitStreamToCodon6List : List Bool → Option (List Codon6)
  | [] => some []
  | b5 :: b4 :: b3 :: b2 :: b1 :: b0 :: rest =>
      let f (b : Bool) : BitVec 6 := if b then 0b000001#6 else 0b000000#6
      let c : Codon6 :=
        (f b5 <<< 5) ||| (f b4 <<< 4) ||| (f b3 <<< 3) |||
        (f b2 <<< 2) ||| (f b1 <<< 1) ||| f b0
      match bitStreamToCodon6List rest with
      | some cs => some (c :: cs)
      | none    => none
  | _ => none

theorem pack_unpack_codon6 (b1 b2 b3 : Nuc2) :
    unpackCodon6 (packCodon6 b1 b2 b3) = (b1, b2, b3) := by
  bv_decide

theorem synthesis_terminated_iff_exists_stop (cs : List Codon6) :
    (synthesizeAA5FromDNA cs).terminated = true ↔
      ∃ c ∈ cs, codon6ToAA5 (transcribeCodon6 c) = none := by
  induction cs with
  | nil => simp [synthesizeAA5FromDNA]
  | cons c rest ih =>
      simp only [synthesizeAA5FromDNA, List.mem_cons]
      cases h : codon6ToAA5 (transcribeCodon6 c) with
      | none => simp
      | some _ => simp [ih]

theorem synthesis_chain_length_le (cs : List Codon6) :
    (synthesizeAA5FromDNA cs).chain.length ≤ cs.length := by
  induction cs with
  | nil => simp [synthesizeAA5FromDNA]
  | cons c rest ih =>
      simp only [synthesizeAA5FromDNA]
      cases h : codon6ToAA5 (transcribeCodon6 c) with
      | none => simp
      | some _ =>
          simp only [List.length_cons]
          exact Nat.le_succ_of_le ih

theorem bitStreamToCodon6List_append_exact (bits1 bits2 : List Bool) (cs1 cs2 : List Codon6)
    (h1 : bitStreamToCodon6List bits1 = some cs1)
    (h2 : bitStreamToCodon6List bits2 = some cs2) :
    bitStreamToCodon6List (bits1 ++ bits2) = some (cs1 ++ cs2) := by
  induction bits1 generalizing cs1 with
  | nil =>
      simp [bitStreamToCodon6List] at h1
      subst h1
      simpa [bitStreamToCodon6List] using h2
  | cons b0 rest0 ih =>
      cases rest0 with
      | nil => simp [bitStreamToCodon6List] at h1
      | cons b1 rest1 =>
          cases rest1 with
          | nil => simp [bitStreamToCodon6List] at h1
          | cons b2 rest2 =>
              cases rest2 with
              | nil => simp [bitStreamToCodon6List] at h1
              | cons b3 rest3 =>
                  cases rest3 with
                  | nil => simp [bitStreamToCodon6List] at h1
                  | cons b4 rest4 =>
                      cases rest4 with
                      | nil => simp [bitStreamToCodon6List] at h1
                      | cons b5 tailBits =>
                          unfold bitStreamToCodon6List at h1 ⊢
                          cases hrec : bitStreamToCodon6List tailBits with
                          | none => simp [hrec] at h1
                          | some subCs =>
                              simp only [hrec, Option.some.injEq] at h1
                              subst h1
                              have ihApplied := ih subCs hrec
                              simp [ihApplied]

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

end BioBitCore

/-! ============================================================
  ## Layer 2: mRNA Vaccine Sequence Design & Verification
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

theorem selectHighGCCodonForAA5_sound (aa : AA5) (c : Codon6)
    (h : selectHighGCCodonForAA5 aa = some c) :
    codon6ToAA5 c = some aa := by
  revert aa c
  decide

theorem designMRNACodons_nonempty (antigen : List AA5) (cs : List Codon6)
    (h : designMRNACodons antigen = some cs) :
    cs ≠ [] := by
  induction antigen generalizing cs with
  | nil =>
      simp [designMRNACodons, designGo] at h
      subst h
      simp
  | cons a rest _ =>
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

end BioBitMRNA

/-! ============================================================
  ## Layer 3: DNA Replication & Bitwise Repair / Parity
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
  bv_decide

theorem replicateStrand2_involutive (s : List Nuc2) :
    replicateStrand2 (replicateStrand2 s) = s := by
  unfold replicateStrand2 complementStrand2
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def,
    complementNuc2_involutive]

theorem replicateCodonStream6_involutive (cs : List Codon6) :
    replicateCodonStream6 (replicateCodonStream6 cs) = cs := by
  unfold replicateCodonStream6
  simp [List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]
  revert cs
  decide

theorem isBasePairMatch2_complement (b : Nuc2) :
    isBasePairMatch2 b (complementNuc2 b) = true := by
  bv_decide

theorem isBasePairMatch2_eq_iff (b1 b2 : Nuc2) :
    isBasePairMatch2 b1 b2 = true ↔ b2 = complementNuc2 b1 := by
  revert b1 b2
  decide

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
  | nil => cases nascent <;> simp at hlen ⊢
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

theorem repairDuplex2_zero_mismatches (d : Duplex2) (hlen : d.template.length = d.nascent.length) :
    countMismatches2 (repairDuplex2 d).template (repairDuplex2 d).nascent = 0 := by
  have hrep : repairStrand2 d.template d.nascent = complementStrand2 d.template :=
    repairStrand2_restores_complement d.template d.nascent hlen
  simp only [repairDuplex2, hrep]
  induction d.template with
  | nil => rfl
  | cons t ts ih =>
      simp [complementStrand2, countMismatches2, isBasePairMatch2_complement, ih]

theorem single_base_mutation_detected_by_parity
    (b1 b2 b3 b1' : Nuc2) (hmut : b1' ≠ b1) :
    verifyCodonParity (packCodon6 b1' b2 b3) (codonParity2 (packCodon6 b1 b2 b3)) = false := by
  revert b1 b2 b3 b1' hmut
  decide

end BioBitDupRepair

/-! ============================================================
  ## Layer 4: iPS Cell Reprogramming Bit Transitions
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

theorem deliverFactors8_monotone_bits (cell : BitCell) (m : FactorBits8) :
    (cell.factors &&& (deliverFactors8 cell m).factors) = cell.factors := by
  unfold deliverFactors8
  bv_decide

theorem clearMycBit_removes_risk (f : FactorBits8) :
    hasMycRiskBit (clearMycBit f) = false := by
  unfold hasMycRiskBit clearMycBit
  bv_decide

theorem clearMycBit_preserves_osk (f : FactorBits8) :
    hasAllBits8 (clearMycBit f) coreOSKMask = hasAllBits8 f coreOSKMask := by
  unfold hasAllBits8 clearMycBit coreOSKMask bitOct4 bitSox2 bitKlf4 bitMyc
  bv_decide

def initialSomatic : BitCell :=
  { factors := 0b00000000#8, phase := phaseSomatic }

theorem sample_oskm_reaches_ips :
    (induceIPSFromSomatic initialSomatic oskmMask).phase = phaseIPS := by
  decide

theorem missing_factor_blocks_ips :
    (induceIPSFromSomatic initialSomatic (bitOct4 ||| bitSox2)).phase = phaseSomatic := by
  decide

end BioBitIPS


/-! ============================================================
  ## Layer 5: Cross-layer refinement lemmas

  The declarations above are unchanged.  This layer records the
  specification-level consequences that clients of Layers 1-4
  most often need: injectivity of codon packing, an exact
  characterisation of stop codons and of the valid amino-acid
  codes, length accounting for synthesis / bit streams / GC
  content / designed constructs, an end-to-end correctness
  statement for `manufactureMRNAVaccine`, the equivalence of
  "zero mismatches" and "intact duplex", repair length and
  idempotence, parity detection at every codon position, and a
  general (not just sampled) characterisation of when iPS
  induction succeeds or is blocked.  Core Lean only; no `sorry`
  and no new axioms.
  ============================================================ -/
namespace BioBitRefinements

open BioBitCore BioBitMRNA BioBitDupRepair BioBitIPS

/-- Codon packing is injective in each of the three positions. -/
theorem packCodon6_inj {b1 b2 b3 c1 c2 c3 : Nuc2}
    (h : packCodon6 b1 b2 b3 = packCodon6 c1 c2 c3) :
    b1 = c1 ∧ b2 = c2 ∧ b3 = c3 := by
  have h2 := congrArg unpackCodon6 h
  simp [pack_unpack_codon6] at h2
  exact h2

/-- Packing the three fields of a codon reconstructs the codon,
    so `packCodon6` and `unpackCodon6` are inverse operations. -/
theorem pack_unpackCodon6 (c : Codon6) :
    packCodon6 (unpackCodon6 c).1 (unpackCodon6 c).2.1 (unpackCodon6 c).2.2 = c := by
  revert c
  decide

/-- In this 2-bit encoding T and U share a code, so transcription
    is the identity on codon words. -/
theorem transcribeCodon6_id (c : Codon6) : transcribeCodon6 c = c := by
  unfold transcribeCodon6
  bv_decide

/-- Exactly three codons are stops: UAA, UAG and UGA. -/
theorem codon6ToAA5_eq_none_iff (c : Codon6) :
    codon6ToAA5 c = none ↔
      c = 0b010000#6 ∨ c = 0b010010#6 ∨ c = 0b011000#6 := by
  revert c
  decide

/-- Every amino acid produced by translation has a valid code
    in the range 1 to 20. -/
theorem codon6ToAA5_some_code_range (c : Codon6) (aa : AA5)
    (h : codon6ToAA5 c = some aa) :
    1 ≤ aa.toNat ∧ aa.toNat ≤ 20 := by
  revert c aa
  decide

/-- A codon list with no stop codon synthesises one amino acid
    per codon and does not terminate early. -/
theorem synthesizeAA5FromDNA_no_stop (cs : List Codon6)
    (h : ∀ c ∈ cs, codon6ToAA5 (transcribeCodon6 c) ≠ none) :
    (synthesizeAA5FromDNA cs).chain.length = cs.length ∧
      (synthesizeAA5FromDNA cs).terminated = false := by
  induction cs with
  | nil => simp [synthesizeAA5FromDNA]
  | cons c rest ih =>
      have hc := h c (by simp)
      have hrest := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
      cases hcod : codon6ToAA5 (transcribeCodon6 c) with
      | none => exact absurd hcod hc
      | some _ => simp [synthesizeAA5FromDNA, hcod, hrest]

theorem codon6ToBitStream_length (c : Codon6) :
    (codon6ToBitStream c).length = 6 := by
  simp [codon6ToBitStream]

theorem codon6ListToBitStream_length (cs : List Codon6) :
    (codon6ListToBitStream cs).length = 6 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp [codon6ListToBitStream, codon6ToBitStream_length, ih]
      omega

/-- A codon contributes at most three GC bases. -/
theorem gcCountCodon6_le (c : Codon6) : gcCountCodon6 c ≤ 3 := by
  revert c
  decide

theorem countGC6List_le (cs : List Codon6) :
    countGC6List cs ≤ 3 * cs.length := by
  induction cs with
  | nil => simp [countGC6List]
  | cons c rest ih =>
      simp only [countGC6List, List.length_cons]
      have hc := gcCountCodon6_le c
      omega

/-- Reverse translation fails exactly for codes outside 1..20,
    so it succeeds for every genuine amino-acid code. -/
theorem selectHighGCCodonForAA5_eq_none_iff (aa : AA5) :
    selectHighGCCodonForAA5 aa = none ↔ aa.toNat = 0 ∨ 20 < aa.toNat := by
  revert aa
  decide

/-- Every codon chosen by reverse translation contains at least
    one GC base (the GC bias is never vacuous). -/
theorem selectHighGCCodonForAA5_gc_pos (aa : AA5) (c : Codon6)
    (h : selectHighGCCodonForAA5 aa = some c) :
    1 ≤ gcCountCodon6 c := by
  revert aa c
  decide

/-- A designed construct has one codon per antigen residue plus
    the terminal stop codon. -/
theorem designGo_length (antigen : List AA5) (cs : List Codon6)
    (h : designGo antigen = some cs) :
    cs.length = antigen.length + 1 := by
  induction antigen generalizing cs with
  | nil =>
      simp [designGo] at h
      subst h
      rfl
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
              simp [ih subCs hrest]

/-- End-to-end correctness of manufacture: the construct stores
    the requested antigen, its codons translate back to exactly
    that antigen followed by a stop, its bit stream decodes back
    to its codons, and its length is antigen length plus stop. -/
theorem manufactureMRNAVaccine_spec (antigen : List AA5)
    (v : VaccineConstruct) (h : manufactureMRNAVaccine antigen = some v) :
    v.antigenSeq = antigen ∧
      translateMRNACodons v.codonSeq = (antigen, true) ∧
      bitStreamToCodon6List v.mrnaBits = some v.codonSeq ∧
      v.codonSeq.length = antigen.length + 1 := by
  unfold manufactureMRNAVaccine designMRNACodons at h
  cases hd : designGo antigen with
  | none => simp [hd] at h
  | some cs =>
      simp only [hd, Option.some.injEq] at h
      subst h
      exact ⟨rfl, translateMRNACodons_designGo antigen cs hd,
        codon6List_bitStream_roundtrip cs, designGo_length antigen cs hd⟩

/-- Complementation has no fixed point: a base never pairs
    with itself. -/
theorem complementNuc2_ne_self (b : Nuc2) : complementNuc2 b ≠ b := by
  revert b
  decide

/-- "Zero mismatches" and "intact duplex" are the same
    predicate, including for strands of different lengths. -/
theorem countMismatches2_eq_zero_iff (ts ns : List Nuc2) :
    countMismatches2 ts ns = 0 ↔ isDuplexIntact2 ts ns = true := by
  induction ts generalizing ns with
  | nil => cases ns <;> simp [countMismatches2, isDuplexIntact2]
  | cons t ts ih =>
      cases ns with
      | nil => simp [countMismatches2, isDuplexIntact2]
      | cons n ns =>
          by_cases hm : isBasePairMatch2 t n = true <;>
            simp [countMismatches2, isDuplexIntact2, hm, ih]

/-- Repair never invents or drops positions beyond the shorter
    of the two strands. -/
theorem repairStrand2_length (ts ns : List Nuc2) :
    (repairStrand2 ts ns).length = min ts.length ns.length := by
  induction ts generalizing ns with
  | nil => simp [repairStrand2]
  | cons t ts ih =>
      cases ns with
      | nil => simp [repairStrand2]
      | cons n ns =>
          simp only [repairStrand2, List.length_cons, ih]
          omega

/-- Repairing an already repaired duplex changes nothing. -/
theorem repairDuplex2_idempotent (d : Duplex2)
    (hlen : d.template.length = d.nascent.length) :
    repairDuplex2 (repairDuplex2 d) = repairDuplex2 d := by
  have h1 : repairStrand2 d.template d.nascent =
      complementStrand2 d.template :=
    repairStrand2_restores_complement d.template d.nascent hlen
  have hlen2 : d.template.length = (complementStrand2 d.template).length := by
    simp [complementStrand2]
  have h2 : repairStrand2 d.template (complementStrand2 d.template) =
      complementStrand2 d.template :=
    repairStrand2_restores_complement d.template _ hlen2
  simp [repairDuplex2, h1, h2]

/-- Parity detects a single-base mutation at the second codon
    position (the first position is `single_base_mutation_detected_by_parity`). -/
theorem single_base_mutation_detected_by_parity_mid
    (b1 b2 b3 b2' : Nuc2) (hmut : b2' ≠ b2) :
    verifyCodonParity (packCodon6 b1 b2' b3)
      (codonParity2 (packCodon6 b1 b2 b3)) = false := by
  revert b1 b2 b3 b2' hmut
  decide

/-- Parity detects a single-base mutation at the third codon position. -/
theorem single_base_mutation_detected_by_parity_last
    (b1 b2 b3 b3' : Nuc2) (hmut : b3' ≠ b3) :
    verifyCodonParity (packCodon6 b1 b2 b3')
      (codonParity2 (packCodon6 b1 b2 b3)) = false := by
  revert b1 b2 b3 b3' hmut
  decide

/-- Delivering factors can only add required bits, never remove them. -/
theorem deliverFactors8_preserves_hasAllBits8 (cell : BitCell)
    (deliveryMask mask : FactorBits8)
    (h : hasAllBits8 cell.factors mask = true) :
    hasAllBits8 (deliverFactors8 cell deliveryMask).factors mask = true := by
  unfold deliverFactors8 hasAllBits8 at h ⊢
  bv_decide

theorem clearMycBit_idempotent (f : FactorBits8) :
    clearMycBit (clearMycBit f) = clearMycBit f := by
  unfold clearMycBit
  bv_decide

/-- General success criterion for iPS induction: any somatic cell
    whose combined factors contain the OSK core reaches the iPS
    phase, with the pluripotent and somatic-unlock bits set. -/
theorem induceIPSFromSomatic_reaches_ips (cell : BitCell)
    (deliveryMask : FactorBits8)
    (hphase : cell.phase = phaseSomatic)
    (hOSK : hasAllBits8 (cell.factors ||| deliveryMask) coreOSKMask = true) :
    (induceIPSFromSomatic cell deliveryMask).phase = phaseIPS ∧
      hasAllBits8 (induceIPSFromSomatic cell deliveryMask).factors
        bitPluripotent = true ∧
      hasAllBits8 (induceIPSFromSomatic cell deliveryMask).factors
        bitSomaticUnlock = true := by
  have hUnlocked :
      hasAllBits8 ((cell.factors ||| deliveryMask) ||| bitSomaticUnlock)
        coreOSKMask = true := by
    unfold hasAllBits8 coreOSKMask bitOct4 bitSox2 bitKlf4 bitSomaticUnlock at hOSK ⊢
    bv_decide
  have key : induceIPSFromSomatic cell deliveryMask =
      { factors := ((cell.factors ||| deliveryMask) ||| bitSomaticUnlock)
          ||| bitPluripotent,
        phase := phaseIPS } := by
    simp [induceIPSFromSomatic, deliverFactors8, stepToReprogramming,
      stepToIPS, hphase, hUnlocked]
  rw [key]
  refine ⟨rfl, ?_, ?_⟩ <;>
    unfold hasAllBits8 bitPluripotent bitSomaticUnlock <;> bv_decide

/-- General blocking criterion: a somatic cell whose combined
    factors lack part of the OSK core stays somatic, so the
    sampled `missing_factor_blocks_ips` is an instance of a
    complete characterisation together with the theorem above. -/
theorem induceIPSFromSomatic_blocked (cell : BitCell)
    (deliveryMask : FactorBits8)
    (hphase : cell.phase = phaseSomatic)
    (hOSK : hasAllBits8 (cell.factors ||| deliveryMask) coreOSKMask = false) :
    (induceIPSFromSomatic cell deliveryMask).phase = phaseSomatic := by
  have hUnlocked :
      hasAllBits8 ((cell.factors ||| deliveryMask) ||| bitSomaticUnlock)
        coreOSKMask = false := by
    unfold hasAllBits8 coreOSKMask bitOct4 bitSox2 bitKlf4 bitSomaticUnlock at hOSK ⊢
    bv_decide
  simp [induceIPSFromSomatic, deliverFactors8, stepToReprogramming,
    stepToIPS, hphase, hUnlocked, phaseSomatic, phaseReprogramming]

end BioBitRefinements
