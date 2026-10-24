import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6SepRhoPlusFixV2P6SF
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapBirthLateness
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem ceiling_absorption_CXW (q : CutoffParameters)
    (hanti : AntitoneOn q.neckRadius (Ici 0)) {t N : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N) :
    N * max N (q.neckRadius t ^ 2)⁻¹ ≤
      max N (N ^ 2 * q.neckRadius 0 ^ 2) * (q.neckRadius t ^ 2)⁻¹ := by
  have hrt := q.neckRadius_pos t ht
  have hnr := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hsq := pow_le_pow_left₀ hrt.le hnr 2
  rw [mul_max_of_nonneg _ _ hN]
  refine max_le ?_ ?_
  · rw [← div_eq_mul_inv]
    apply (le_div_iff₀ (sq_pos_of_pos hrt)).mpr
    calc N * N * q.neckRadius t ^ 2 = N ^ 2 * q.neckRadius t ^ 2 := by ring
      _ ≤ N ^ 2 * q.neckRadius 0 ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg N)
      _ ≤ max N (N ^ 2 * q.neckRadius 0 ^ 2) := le_max_right _ _
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr (sq_nonneg _))

theorem sepRhoPlus_young_of_recent {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (hcan : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (heps : q.modelAccuracy ≤ 1 / 2) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hlim : Tendsto q.delta atTop (𝓝 0)) (hrecent : RecentCutoffSupply records) :
    ∀ m : ℕ, ∃ T : ℝ, 0 < T ∧
      ∀ n (i : Fin (F.tower.history n).eventCount)
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (t : ℝ),
      T ≤ t → (F.tower.history n).time i.succ ≤ t →
      t - (F.tower.history n).time i.succ ≤
        1 / 4 * ((records n i).static b).neck.scale⁻¹ →
      ((m : ℝ) + 1) * max ((m : ℝ) + 1) (q.neckRadius t ^ 2)⁻¹ ≤
        ((records n i).static b).neck.scale := by
  have hΛ : 0 < q.recenterConstant :=
    lt_of_lt_of_le (by norm_num) q.recenterConstant_ge_four
  have hε : 0 < (1 / 2 : ℝ) / q.recenterConstant := div_pos (by norm_num) hΛ
  obtain ⟨B, hB⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨Ty, _, hy⟩ := young_cap_birth_late F q records hcan heps hanti hlim
    (1 / 4) (by norm_num) B
  intro m
  let N : ℝ := (m : ℝ) + 1
  let K : ℝ := max N (N ^ 2 * q.neckRadius 0 ^ 2)
  have hN : 0 < N := by dsimp only [N]; positivity
  have hK : 0 < K := hN.trans_le (le_max_left _ _)
  let η : ℝ := 1 / (2 * (K + 1))
  have hden : 0 < 2 * (K + 1) := by positivity
  have hη : 0 < η := one_div_pos.mpr hden
  have hbudget : 2 * η ^ 2 * K ≤ 1 := by
    have heq : 2 * η ^ 2 * K = 2 * K / (2 * (K + 1)) ^ 2 := by
      dsimp only [η]
      rw [div_pow]
      ring
    rw [heq]
    apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
    nlinarith only [sq_nonneg K, hK.le]
  obtain ⟨Tr, hTr, hr⟩ := hrecent η hη
  refine ⟨max Tr Ty, hTr.trans_le (le_max_left _ _), ?_⟩
  intro n i b t ht hupper hage
  have htr : Tr ≤ t := (le_max_left _ _).trans ht
  have hty : Ty ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 ≤ t := (hTr.trans_le htr).le
  obtain ⟨hbirth, hhalf⟩ := hy n i b t hty hage
  have hΛδ : q.recenterConstant * q.delta ((F.tower.history n).time i.succ) ≤ 1 / 2 := by
    have hh := (le_div_iff₀ hΛ).mp (hB _ hbirth).le
    simpa only [mul_comm] using hh
  have hrec : ∀ h, (records n i).nominalRadius h ≤ η * q.neckRadius t :=
    hr t htr n i ⟨by linarith only [hhalf], hupper⟩
  have hs := sepRhoPlus'_of_recent (records n i) b hΛδ
    (q.neckRadius_pos t ht0) hrec hbudget
  exact (ceiling_absorption_CXW q hanti ht0 hN.le).trans hs

theorem sepSeq_of_recent {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (hcan : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (heps : q.modelAccuracy ≤ 1 / 2) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hlim : Tendsto q.delta atTop (𝓝 0)) (hrecent : RecentCutoffSupply records) :
    ∀ (ν : ℕ → ℕ) (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ m : ℕ,
      ∀ᶠ k in atTop, ∀ (i : Fin (F.tower.history (ν k)).eventCount)
        (b : ((F.tower.history (ν k)).toHistory.event i).RetainedBoundaryIndex),
      (F.tower.history (ν k)).time i.succ ≤ t k →
      t k - (F.tower.history (ν k)).time i.succ ≤
        1 / 4 * ((records (ν k) i).static b).neck.scale⁻¹ →
      ((m : ℝ) + 1) * max ((m : ℝ) + 1) (q.neckRadius (t k) ^ 2)⁻¹ ≤
        ((records (ν k) i).static b).neck.scale := by
  intro ν t ht m
  obtain ⟨T, _, hT⟩ :=
    sepRhoPlus_young_of_recent F q records hcan heps hanti hlim hrecent m
  filter_upwards [ht.eventually_ge_atTop T] with k hk i b hupper hage
  exact hT (ν k) i b (t k) hk hupper hage

theorem sepSeq_of_scrsPlus {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γ P g Cdist cMax Dstar εReserve}
    (h : SameConstructionRetentionSupplyPlus T) (heps : pB.modelAccuracy ≤ 1 / 2) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
      (records : CutoffRecords F q),
      F.tower = T.toChain.tower ∧
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      q.recenterConstant = pB.recenterConstant ∧
      ∀ (ν : ℕ → ℕ) (t : ℕ → ℝ), Tendsto t atTop atTop → ∀ m : ℕ,
        ∀ᶠ k in atTop, ∀ (i : Fin (F.tower.history (ν k)).eventCount)
          (b : ((F.tower.history (ν k)).toHistory.event i).RetainedBoundaryIndex),
        (F.tower.history (ν k)).time i.succ ≤ t k →
        t k - (F.tower.history (ν k)).time i.succ ≤
          1 / 4 * ((records (ν k) i).static b).neck.scale⁻¹ →
        ((m : ℝ) + 1) * max ((m : ℝ) + 1) (q.neckRadius (t k) ^ 2)⁻¹ ≤
          ((records (ν k) i).static b).neck.scale := by
  obtain ⟨F, q, _, records, hsame, _, _, hprof, hcaps, _⟩ := h
  have hqeps : q.modelAccuracy ≤ 1 / 2 := by
    rw [hsame.2.2.2.2.2.1]
    exact heps
  exact ⟨F, q, records, hsame.1, hsame.2.1, hsame.2.2.2.2.2.2,
    sepSeq_of_recent F q records hcaps.1 hqeps hprof.2.1 hprof.2.2 hcaps.2.1⟩

end DifferentialGeometry.RicciFlow.LongTime
