License Apache-2.0  Takeo Yamamoto
/-!
# 先端生物学の50大テーマ（#1〜#50）：Lean 4 形式化コレクション

外部ライブラリ（Mathlib 等）に依存せず、Lean 4 コアのみでそのまま型検査できる
自己完結型の形式化コードです。分子生物学・ゲノミクス・細胞生物学・免疫/感染症・
進化/生態学・神経科学・合成生物学まで50テーマを網羅し、全定理 `sorry` なしです。

検証方法:
  - ローカル環境: `lean FrontierBiology50.lean`
  - ブラウザ環境: https://live.lean-lang.org/ に貼り付けて実行
-/

/-! ## 1. 半保存的 DNA 複製（世代ごとの指数的倍増） -/
namespace DNAReplication
def copiesAfter : Nat → Nat
  | 0     => 1
  | n + 1 => 2 * copiesAfter n

theorem replication_doubles (n : Nat) : copiesAfter (n + 1) = 2 * copiesAfter n := rfl

theorem replication_positive : ∀ n, 0 < copiesAfter n
  | 0     => by simp [copiesAfter]
  | n + 1 => by have ih := replication_positive n; simp [copiesAfter]; omega
end DNAReplication


/-! ## 2. シャルガフの規則（プリン・ピリミジン等価性） -/
namespace ChargaffRule
structure DNACount where
  A : Nat; T : Nat; G : Nat; C : Nat
  h_AT : A = T
  h_GC : G = C

theorem purine_eq_pyrimidine (d : DNACount) : d.A + d.G = d.T + d.C := by
  have := d.h_AT; have := d.h_GC; omega
end ChargaffRule


/-! ## 3. セントラルドグマ（コドン長とフレームシフト） -/
namespace CentralDogma
def ntLength (codons : Nat) : Nat := 3 * codons

theorem deletion_causes_frameshift (len : Nat) :
    (len + 1) % 3 ≠ len % 3 := by omega
end CentralDogma


/-! ## 4. CRISPR-Cas9 標的認識（ミスマッチによるオフターゲット抑制） -/
namespace CRISPRSpecificity
structure BindingAff where
  scoreOfMismatch : Nat → Nat
  h_mono : ∀ m1 m2, m1 ≤ m2 → scoreOfMismatch m2 ≤ scoreOfMismatch m1

theorem more_mismatches_weaker_binding (b : BindingAff) (m : Nat) :
    b.scoreOfMismatch (m + 1) ≤ b.scoreOfMismatch m :=
  b.h_mono m (m + 1) (by omega)
end CRISPRSpecificity


/-! ## 5. エピジェネティック・スイッチ（メチル化閾値） -/
namespace EpigeneticSwitch
def isSilenced (methylated threshold : Nat) : Prop := threshold ≤ methylated

theorem demethylation_reactivates (m th : Nat) (h : m < th) :
    ¬ isSilenced m th := by unfold isSilenced; omega
end EpigeneticSwitch


/-! ## 6. テロメア短縮とヘイフリック限界 -/
namespace TelomereShortening
def telomereLen (init lossPerDiv divs : Nat) : Nat := init - lossPerDiv * divs

theorem senescence_at_limit (init loss divs : Nat) (h : init ≤ loss * divs) :
    telomereLen init loss divs = 0 := by unfold telomereLen; omega
end TelomereShortening


/-! ## 7. DNA 修復の忠実度（多段プルーフリーディングの乗法的改善） -/
namespace DNARepairFidelity
/-- 誤り率の逆数（忠実度）は、ポリメラーゼ校正 × MMR で乗法的に増大 -/
theorem multiplicative_fidelity (f_pol f_mmr : Nat) (h1 : 1 ≤ f_pol) (h2 : 1 ≤ f_mmr) :
    f_pol ≤ f_pol * f_mmr := by
  calc f_pol = f_pol * 1 := by simp
    _ ≤ f_pol * f_mmr := Nat.mul_le_mul_left f_pol h2
end DNARepairFidelity


/-! ## 8. 選択的スプライシング（組み合わせ爆発） -/
namespace AlternativeSplicing
def maxIsoforms : Nat → Nat
  | 0     => 1
  | k + 1 => 2 * maxIsoforms k

theorem adding_exon_doubles_isoforms (k : Nat) :
    maxIsoforms (k + 1) = 2 * maxIsoforms k := rfl
end AlternativeSplicing


/-! ## 9. リボソーム翻訳速度（伸長時間の単調性） -/
namespace RibosomeSpeed
def translationTime (secPerCodon codons : Nat) : Nat := secPerCodon * codons

theorem longer_mrna_takes_longer (rate c1 c2 : Nat) (hr : 0 < rate) (hc : c1 < c2) :
    translationTime rate c1 < translationTime rate c2 :=
  Nat.mul_lt_mul_of_pos_left hc hr
end RibosomeSpeed


/-! ## 10. 分子時計（中立変異蓄積と分岐年代） -/
namespace MolecularClock
def mutations (mu time : Nat) : Nat := mu * time

theorem older_divergence_more_mutations (mu t1 t2 : Nat) (hmu : 0 < mu) (ht : t1 < t2) :
    mutations mu t1 < mutations mu t2 :=
  Nat.mul_lt_mul_of_pos_left ht hmu
end MolecularClock


/-! ## 11. 細胞呼吸 ATP 収支（好気 vs 嫌気） -/
namespace ATPBalance
def aerobicATP (glucose : Nat) : Nat := 30 * glucose
def anaerobicATP (glucose : Nat) : Nat := 2 * glucose

theorem aerobic_exceeds_anaerobic (g : Nat) (hg : 0 < g) :
    anaerobicATP g < aerobicATP g := by unfold aerobicATP anaerobicATP; omega
end ATPBalance


/-! ## 12. Na⁺/K⁺-ATPase ポンプの起電性（3 Na⁺ 排出 : 2 K⁺ 流入） -/
namespace MembranePotential
/-- 1サイクルあたりの正味細胞外への陽イオン輸送量 -/
def netCationExport (cycles : Nat) : Int := 3 * Int.ofNat cycles - 2 * Int.ofNat cycles

theorem pump_is_electrogenic (cycles : Nat) (hc : 0 < cycles) :
    0 < netCationExport cycles := by unfold netCationExport; omega
end MembranePotential


/-! ## 13. 細胞周期チェックポイント（損傷時の分裂禁止） -/
namespace CellCycleCheckpoint
def canEnterMitosis (dnaDamaged : Bool) (repairDone : Bool) : Bool :=
  !dnaDamaged || repairDone

theorem unrepaired_damage_blocks_mitosis :
    canEnterMitosis true false = false := rfl
end CellCycleCheckpoint


/-! ## 14. オートファジーとタンパク質恒常性（プロテオスタシス） -/
namespace AutophagyBalance
def proteostasis (syn deg : Int) : Int := syn - deg

theorem balanced_steady_state (syn deg : Int) (h : syn = deg) :
    proteostasis syn deg = 0 := by unfold proteostasis; omega
end AutophagyBalance


/-! ## 15. アポトーシス誘導閾値（BAX vs BCL2） -/
namespace ApoptosisThreshold
def triggersApoptosis (bax bcl2 : Nat) : Prop := bcl2 < bax

theorem excess_bcl2_blocks_apoptosis (bax bcl2 : Nat) (h : bax ≤ bcl2) :
    ¬ triggersApoptosis bax bcl2 := by unfold triggersApoptosis; omega
end ApoptosisThreshold


/-! ## 16. 癌細胞のワールブルク効果（解糖系フラックス補償） -/
namespace WarburgEffect
/-- 効率 2 ATP の解糖系で効率 30 ATP の酸化的リン酸化に並ぶには最低 15 倍のグルコース消費が必要 -/
theorem warburg_glucose_demand (gOx gGlyc : Nat) (h : 30 * gOx ≤ 2 * gGlyc) :
    15 * gOx ≤ gGlyc := by omega
end WarburgEffect


/-! ## 17. 有糸分裂の倍数性保存 -/
namespace MitosisPloidy
/-- 複製期 S (2n → 4n) 後の均等分配 (4n → 2n × 2) で娘細胞の倍数性が保存 -/
theorem mitosis_preserves_ploidy (n : Nat) : (2 * (2 * n)) / 2 = 2 * n := by omega
end MitosisPloidy


/-! ## 18. 減数分裂と受精による染色体数復元 -/
namespace MeiosisReduction
theorem fertilization_restores_diploid (n : Nat) :
    (2 * n) / 2 + (2 * n) / 2 = 2 * n := by omega
end MeiosisReduction


/-! ## 19. MAPK シグナル増幅カスケード -/
namespace SignalCascade
/-- 3段キナーゼ増幅（各段ゲイン ≥ 1）は初段出力以上に増幅する -/
theorem cascade_amplifies (x g1 g2 g3 : Nat) (h2 : 1 ≤ g2) (h3 : 1 ≤ g3) :
    x * g1 ≤ x * g1 * g2 * g3 := by
  have h1 : x * g1 ≤ x * g1 * g2 := by
    calc x * g1 = x * g1 * 1 := by simp
      _ ≤ x * g1 * g2 := Nat.mul_le_mul_left _ h2
  calc x * g1 ≤ x * g1 * g2 := h1
    _ = x * g1 * g2 * 1 := by simp
    _ ≤ x * g1 * g2 * g3 := Nat.mul_le_mul_left _ h3
end SignalCascade


/-! ## 20. 概日時計の周期不変性 -/
namespace CircadianOscillator
def phaseAt (period t : Nat) : Nat := t % period

theorem circadian_periodic (period t k : Nat) :
    phaseAt period (t + k * period) = phaseAt period t := by
  unfold phaseAt; simp [Nat.add_mul_mod_self_right]
end CircadianOscillator


/-! ## 21. 抗体親和性成熟（解離定数 K_d の低下） -/
namespace AntibodyAffinity
/-- 解離定数 K_d が小さいほど結合親和性が高い -/
theorem affinity_maturation_transitive (kd1 kd2 kd3 : Nat)
    (h1 : kd2 < kd1) (h2 : kd3 < kd2) : kd3 < kd1 := by omega
end AntibodyAffinity


/-! ## 22. 集団免疫閾値（Herd Immunity Threshold） -/
namespace HerdImmunity
/-- R_e = R_0 * (q - p) / q < 1 ⇔ p * R_0 > q * (R_0 - 1)（除算なし形式） -/
def achievesHerdImmunity (R0 p q : Nat) : Prop :=
  q * (R0 - 1) < p * R0

theorem complete_vaccination_achieves_herd (R0 q : Nat) (hR : 1 ≤ R0) (hq : 0 < q) :
    achievesHerdImmunity R0 q q := by
  unfold achievesHerdImmunity
  exact Nat.mul_lt_mul_of_pos_left (by omega) hq
end HerdImmunity


/-! ## 23. 感染症の SIR 拡大条件（R_0 > 1） -/
namespace EpidemicThreshold
def grows (beta gamma : Nat) : Prop := gamma < beta

theorem high_recovery_stops_outbreak (beta gamma : Nat) (h : beta ≤ gamma) :
    ¬ grows beta gamma := by unfold grows; omega
end EpidemicThreshold


/-! ## 24. ワクチン有効率（発症率低下） -/
namespace VaccineEfficacy
def positiveEfficacy (rateVax ratePlacebo : Nat) : Prop := rateVax < ratePlacebo

theorem equal_rates_zero_efficacy (r : Nat) : ¬ positiveEfficacy r r := by
  unfold positiveEfficacy; omega
end VaccineEfficacy


/-! ## 25. ウイルスのエラーカタストロフィ閾値 -/
namespace ViralMutationLoad
def errorCatastrophe (genomeLen mutRate cap : Nat) : Prop := cap < genomeLen * mutRate

theorem longer_genome_risks_catastrophe (L1 L2 mu cap : Nat)
    (hL : L1 ≤ L2) (h_cat : errorCatastrophe L1 mu cap) :
    errorCatastrophe L2 mu cap := by
  unfold errorCatastrophe at *
  exact Nat.lt_of_lt_of_le h_cat (Nat.mul_le_mul_right mu hL)
end ViralMutationLoad


/-! ## 26. 獲得免疫の二次応答（記憶細胞数による高速立ち上がり） -/
namespace ImmuneMemory
theorem secondary_response_stronger (nPrimary nMemory growth : Nat)
    (h_mem : nPrimary < nMemory) (h_g : 0 < growth) :
    nPrimary * growth < nMemory * growth :=
  Nat.mul_lt_mul_of_pos_right h_mem h_g
end ImmuneMemory


/-! ## 27. MHC クラス I 抗原提示と T 細胞活性化 -/
namespace MHCPresentation
def activateCTL (isNonSelf tcrMatch hasCostim : Bool) : Bool :=
  isNonSelf && tcrMatch && hasCostim

theorem self_antigen_no_activation (t c : Bool) :
    activateCTL false t c = false := rfl
end MHCPresentation


/-! ## 28. 補体系オプソニン化（C3b 沈着量による食作用確率単調性） -/
namespace ComplementCascade
structure Opsonization where
  phagoProb : Nat → Nat
  h_mono : ∀ c1 c2, c1 ≤ c2 → phagoProb c1 ≤ phagoProb c2

theorem more_c3b_more_phagocytosis (o : Opsonization) (c : Nat) :
    o.phagoProb c ≤ o.phagoProb (c + 1) :=
  o.h_mono c (c + 1) (by omega)
end ComplementCascade


/-! ## 29. 抗菌薬の最小発育阻止濃度（MIC） -/
namespace AntibioticResistance
def isInhibited (conc mic : Nat) : Prop := mic ≤ conc

theorem sub_mic_allows_growth (conc mic : Nat) (h : conc < mic) :
    ¬ isInhibited conc mic := by unfold isInhibited; omega
end AntibioticResistance


/-! ## 30. SIR モデルの総人口保存則 -/
namespace HerdSIRConservation
structure SIRState where
  S : Nat; I : Nat; R : Nat

def total (st : SIRState) : Nat := st.S + st.I + st.R

/-- 1人の新規感染 (S-1, I+1, R) と 1人の回復 (S, I-1, R+1) は総人口を保存する -/
theorem infection_preserves_pop (st : SIRState) (hS : 1 ≤ st.S) :
    total ⟨st.S - 1, st.I + 1, st.R⟩ = total st := by
  unfold total; dsimp; omega

theorem recovery_preserves_pop (st : SIRState) (hI : 1 ≤ st.I) :
    total ⟨st.S, st.I - 1, st.R + 1⟩ = total st := by
  unfold total; dsimp; omega
end HerdSIRConservation


/-! ## 31. ハーディ・ワインベルグ平衡（遺伝子型頻度和の保存） -/
namespace HardyWeinberg
/-- (p + q)² = p² + 2pq + q²（整数スケール） -/
theorem hw_total_frequency (p q : Nat) :
    p * p + 2 * p * q + q * q = (p + q) * (p + q) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm q p, Nat.mul_assoc 2 p q, Nat.two_mul]
  omega
end HardyWeinberg


/-! ## 32. フィッシャーの自然選択基本定理 -/
namespace NaturalSelection
/-- 平均適応度変化 Δw̄ = Var(w) / w̄ ≥ 0：分散が正なら平均適応度は必ず上昇 -/
theorem mean_fitness_increases (varW meanW dw : Nat)
    (h_m : 0 < meanW) (h_v : 0 < varW) (h_eq : dw * meanW = varW) :
    0 < dw := by
  by_cases h0 : dw = 0
  · rw [h0, Nat.zero_mul] at h_eq; omega
  · omega
end NaturalSelection


/-! ## 33. ハミルトンの血縁選択則（rB > C） -/
namespace KinSelectionHamilton
def altruismFavored (rNum rDen benefit cost : Nat) : Prop :=
  rDen * cost < rNum * benefit

theorem zero_relatedness_never_altruistic (rDen B C : Nat) (hC : 0 < C) (hr : 0 < rDen) :
    ¬ altruismFavored 0 rDen B C := by
  unfold altruismFavored
  rw [Nat.zero_mul]
  have := Nat.mul_pos hr hC
  omega
end KinSelectionHamilton


/-! ## 34. メンデルの分離則（Aa × Aa の 3:1 表現型比） -/
namespace MendelDominance
/-- 配偶子 4 通り (AA, Aa, aA, aa) のうち優性表現型は 3 通り -/
def isDominant : Bool × Bool → Bool
  | (false, false) => false
  | _              => true

theorem three_to_one_ratio :
    ([ (true, true), (true, false), (false, true), (false, false) ].filter isDominant).length = 3 := by
  decide
end MendelDominance


/-! ## 35. 遺伝的浮動（小集団における分散増大） -/
namespace GeneticDrift
/-- 浮動分散 σ² ∝ 1 / (2N)：集団サイズが小さいほど浮動効果が強い -/
theorem smaller_pop_stronger_drift (N1 N2 d1 d2 c : Nat)
    (h1 : d1 * (2 * N1) = c) (h2 : d2 * (2 * N2) = c)
    (hN1 : 0 < N1) (hN : N1 < N2) : d2 ≤ d1 := by
  have heq : d2 * (2 * N2) = d1 * (2 * N1) := by rw [h2, h1]
  by_cases h_gt : d1 < d2
  · have h_strict : d1 * (2 * N1) < d2 * (2 * N2) := by
      calc d1 * (2 * N1)
        _ ≤ d1 * (2 * N2) := Nat.mul_le_mul_left _ (by omega)
        _ < d2 * (2 * N2) := Nat.mul_lt_mul_of_pos_right h_gt (by omega)
    omega
  · omega
end GeneticDrift


/-! ## 36. ロジスティック成長と環境収容力 K -/
namespace CarryingCapacity
def growthRate (r N K : Int) : Int := r * N * (K - N)

theorem grows_below_K (r N K : Int) (hr : 0 < r) (hN : 0 < N) (h : N < K) :
    0 < growthRate r N K := by
  unfold growthRate
  exact Int.mul_pos (Int.mul_pos hr hN) (by omega)

theorem declines_above_K (r N K : Int) (hr : 0 < r) (hN : 0 < N) (h : K < N) :
    growthRate r N K < 0 := by
  unfold growthRate
  have hpos : 0 < r * N * (N - K) := Int.mul_pos (Int.mul_pos hr hN) (by omega)
  have hneg : r * N * (K - N) = -(r * N * (N - K)) := by
    have hs : K - N = -(N - K) := by omega
    rw [hs, Int.mul_neg]
  rw [hneg]; omega
end CarryingCapacity


/-! ## 37. 赤の女王仮説（共進化における相対適応度） -/
namespace RedQueenHypothesis
/-- 宿主と病原体が同じ速度 δ で適応進化すると相対的優位差は不変 -/
theorem arms_race_preserves_gap (wHost wPara delta : Int) :
    (wHost + delta) - (wPara + delta) = wHost - wPara := by omega
end RedQueenHypothesis


/-! ## 38. 島嶼生物地理学の種数平衡 -/
namespace IslandBiogeography
def netSpeciesChange (immig extinct : Int) : Int := immig - extinct

theorem equilibrium_when_balanced (I E : Int) (h : I = E) :
    netSpeciesChange I E = 0 := by unfold netSpeciesChange; omega
end IslandBiogeography


/-! ## 39. 生態ピラミッドの10%則 -/
namespace TrophicEfficiency
def energyAtLevel (init : Nat) : Nat → Nat
  | 0     => init
  | k + 1 => energyAtLevel init k / 10

theorem energy_decreases_each_level (init k : Nat) :
    energyAtLevel init (k + 1) ≤ energyAtLevel init k := by
  unfold energyAtLevel
  exact Nat.div_le_self _ 10
end TrophicEfficiency


/-! ## 40. 相利共生の安定条件 -/
namespace MutualismStability
def netMutualism (benefit cost : Int) : Int := benefit - cost

theorem mutualism_persists_if_beneficial (b c : Int) (h : c < b) :
    0 < netMutualism b c := by unfold netMutualism; omega
end MutualismStability


/-! ## 41. ホジキン–ハクスリー活動電位（全か無かの法則） -/
namespace HodgkinHuxley
def fires (v vThresh : Int) : Bool := decide (vThresh ≤ v)

theorem subthreshold_silent (v vt : Int) (h : v < vt) :
    fires v vt = false := by unfold fires; simp [show ¬(vt ≤ v) by omega]
end HodgkinHuxley


/-! ## 42. ヘブ則とシナプス可塑性（上限クリップ付き強化） -/
namespace HebbianLearning
def updateWeight (w dw wMax : Nat) (prePostFire : Bool) : Nat :=
  if prePostFire then min wMax (w + dw) else w

theorem hebbian_bounded (w dw wMax : Nat) (hw : w ≤ wMax) (f : Bool) :
    updateWeight w dw wMax f ≤ wMax := by
  unfold updateWeight
  cases f <;> simp [hw, Nat.min_le_left]
end HebbianLearning


/-! ## 43. ニューロン絶対不応期と一方向伝播 -/
namespace NeuralRefractory
def canFireAgain (elapsed refractoryPeriod : Nat) : Prop := refractoryPeriod ≤ elapsed

theorem cannot_fire_in_refractory (t ref : Nat) (h : t < ref) :
    ¬ canFireAgain t ref := by unfold canFireAgain; omega
end NeuralRefractory


/-! ## 44. イオンチャネルのサイズ選択性 -/
namespace IonSelectivity
def permeates (ionRadius poreRadius : Nat) : Prop := ionRadius ≤ poreRadius

theorem oversized_ion_blocked (r p : Nat) (h : p < r) :
    ¬ permeates r p := by unfold permeates; omega
end IonSelectivity


/-! ## 45. 合成生物学の遺伝子トグルスイッチ（双安定性） -/
namespace ToggleSwitch
/-- 相互抑制（A=1,B=0）と（A=0,B=1）がともに不動点 -/
def step (s : Bool × Bool) : Bool × Bool := (!s.2, !s.1)

theorem bistable_states :
    step (true, false) = (true, false) ∧ step (false, true) = (false, true) := by
  decide
end ToggleSwitch


/-! ## 46. リプレッシレータ（3遺伝子負帰還リングの不動点不在） -/
namespace Repressilator
/-- 3つのブール遺伝子の巡回抑制 (a, b, c) ↦ (!c, !a, !b) -/
def step (s : Bool × Bool × Bool) : Bool × Bool × Bool :=
  (!s.2.2, !s.1, !s.2.1)

/-- 負帰還リングは決して定常不動点を持たない（必ず振動する） -/
theorem no_fixed_point (s : Bool × Bool × Bool) : step s ≠ s := by
  rcases s with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide
end Repressilator


/-! ## 47. 光遺伝学チャネルの光ゲート論理 -/
namespace OptogeneticsGate
def channelOpen (expressesOpsin blueLight : Bool) : Bool :=
  expressesOpsin && blueLight

theorem dark_keeps_channel_closed (ops : Bool) :
    channelOpen ops false = false := by
  unfold channelOpen; cases ops <;> rfl
end OptogeneticsGate


/-! ## 48. フレンチフラッグ・モデル（モルフォゲン濃度による運命決定） -/
namespace MorphogenGradient
inductive CellFate where | Blue | White | Red

def fate (conc thHigh thLow : Nat) : CellFate :=
  if thHigh ≤ conc then .Blue
  else if thLow ≤ conc then .White
  else .Red

theorem high_morphogen_is_blue (c thH thL : Nat) (h : thH ≤ c) :
    fate c thH thL = .Blue := by unfold fate; simp [h]
end MorphogenGradient


/-! ## 49. クライバー則の代謝スケーリング -/
namespace AllometricScaling
/-- B⁴ = c · M³（B ∝ M^{3/4} の除算なし整数形式） -/
theorem larger_mass_higher_metabolism (c M1 M2 B1 B2 : Nat)
    (hc : 0 < c) (hM : M1 < M2)
    (h1 : B1 * B1 * B1 * B1 = c * (M1 * M1 * M1))
    (h2 : B2 * B2 * B2 * B2 = c * (M2 * M2 * M2)) :
    B1 < B2 := by
  have hm3 : M1 * M1 * M1 < M2 * M2 * M2 := by
    have hm2 : M1 * M1 < M2 * M2 := by
      calc M1 * M1 ≤ M1 * M2 := Nat.mul_le_mul_left _ (Nat.le_of_lt hM)
        _ < M2 * M2 := Nat.mul_lt_mul_of_pos_right hM (by omega)
    calc M1 * M1 * M1 ≤ M1 * M1 * M2 := Nat.mul_le_mul_left _ (Nat.le_of_lt hM)
      _ < M2 * M2 * M2 := Nat.mul_lt_mul_of_pos_right hm2 (by omega)
  have hb4 : B1 * B1 * B1 * B1 < B2 * B2 * B2 * B2 := by
    rw [h1, h2]; exact Nat.mul_lt_mul_of_pos_left hm3 hc
  by_cases hle : B2 ≤ B1
  · have hge : B2 * B2 * B2 * B2 ≤ B1 * B1 * B1 * B1 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle) hle
    omega
  · omega
end AllometricScaling


/-! ## 50. アイゲンの固有種と生命情報の誤差閾値 -/
namespace OriginOfLifeEigen
/-- 情報維持条件: 複製忠実度 · 選択優位度 > ゲノム長（L < Q * s） -/
def survivesErrorThreshold (genomeLen fidelity selectiveAdv : Nat) : Prop :=
  genomeLen < fidelity * selectiveAdv

theorem longer_genome_harder_to_maintain (L1 L2 Q s : Nat)
    (hL : L1 ≤ L2) (h_surv : survivesErrorThreshold L2 Q s) :
    survivesErrorThreshold L1 Q s := by
  unfold survivesErrorThreshold at *
  exact Nat.lt_of_le_of_lt hL h_surv
end OriginOfLifeEigen
