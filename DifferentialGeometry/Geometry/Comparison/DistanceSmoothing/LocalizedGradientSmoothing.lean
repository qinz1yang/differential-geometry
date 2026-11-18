module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalizedDistanceSmoothing
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.ChartMetric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal ENNReal
open DifferentialGeometry.Geometry.Riemannian Bundle.ContMDiffRiemannianMetric
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

theorem exists_localized_distance_smoothing_with_gradient_bound [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {ε : ℝ} (hε : 0 < ε) {Y U C : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty) (hU : IsOpen U)
    (hUY : U ⊆ Yᶜ)
    (hdiam : ∀ q ∈ U, ∀ v ∈ finiteMinimizingDirectionsTo g Y q,
      ∀ v' ∈ finiteMinimizingDirectionsTo g Y q,
        Real.sqrt (g.inner q (v - v') (v - v')) < min 1 ε / 100)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
      (∀ x y, |(F x - Metric.infDist x Y) - (F y - Metric.infDist y Y)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F ∧
      HasCompactSupport (fun x => F x - Metric.infDist x Y) ∧
      tsupport (fun x => F x - Metric.infDist x Y) ⊆ U ∧
      ∀ x ∈ O, ∀ v ∈ finiteMinimizingDirectionsTo g Y x, ∀ w : TangentSpace I x,
        |mvfderiv (I := I) F x w + g.inner x v w| ≤ ε / 25 * Real.sqrt (g.inner x w w) := by
  have : ProperSpace M := Manifold.properSpace_of_isRiemannianManifold I
  set ε'' : ℝ := min 1 ε / 25 with hε''
  have hmin : 0 < min 1 ε := lt_min one_pos hε
  have hε''pos : 0 < ε'' := by positivity
  have hε''le : ε'' ≤ ε / 25 := by
    rw [hε'']; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hε''ε : ε'' ≤ ε := by linarith
  obtain ⟨U', hU'o, hCU', hU'U, hU'c⟩ := exists_open_between_and_isCompact_closure hC hU hCU
  have hU'Y : U' ⊆ Yᶜ := subset_closure.trans (hU'U.trans hUY)
  obtain ⟨F, O, hO, hCO, hFO, hclose, hout, hdiff, hlipF⟩ :=
    exists_localized_distance_smoothing_finite g hr hnorm hε''pos hY hYne hU'o hU'Y
      (fun q hq v hv v' hv' => by
        have := hdiam q (hU'U (subset_closure hq)) v hv v' hv'
        rw [hε'']; linarith) hC hCU' he
  have hzero : ∀ x, x ∉ U' → F x - Metric.infDist x Y = 0 := fun x hx => by
    rw [hout x hx, sub_self]
  have hsupp : tsupport (fun x => F x - Metric.infDist x Y) ⊆ closure U' := by
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    by_contra hxU
    exact hx (hzero x (fun h => hxU (subset_closure h)))
  refine ⟨F, O ∩ U', hO.inter hU'o, subset_inter hCO hCU', hFO.mono inter_subset_left, hclose,
    fun x hx => hout x (fun h => hx (hU'U (subset_closure h))), fun x y => ?_, ?_,
    hU'c.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hU'U, ?_⟩
  · exact (hdiff x y).trans (mul_le_mul_of_nonneg_right hε''ε dist_nonneg)
  · refine hlipF.weaken ?_
    exact Real.toNNReal_le_toNNReal (by linarith)
  · intro x hx v hv w
    have hxY : x ∉ Y := hU'Y hx.2
    have hFx : MDifferentiableAt I 𝓘(ℝ, ℝ) F x :=
      ((hFO.mono inter_subset_left).contMDiffAt ((hO.inter hU'o).mem_nhds hx)).mdifferentiableAt
        (by simp)
    have h := abs_mfderiv_add_inner_le_of_lipschitz_finite g hr hnorm hY hYne hxY hFx
      hε''pos.le (fun y => hdiff y x) hv w
    exact h.trans (mul_le_mul_of_nonneg_right hε''le (Real.sqrt_nonneg _))

theorem exists_localized_distance_smoothing_finite_of_arccos [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {ε : ℝ} (hε : 0 < ε) {Y U C : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty) (hU : IsOpen U)
    (hUY : U ⊆ Yᶜ)
    (hdir : ∀ q ∈ U, ∀ v ∈ finiteMinimizingDirectionsTo g Y q,
      ∀ v' ∈ finiteMinimizingDirectionsTo g Y q, Real.arccos (g.inner q v v') < min 1 ε / 100)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
      (∀ x y, |(F x - Metric.infDist x Y) - (F y - Metric.infDist y Y)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F ∧
      HasCompactSupport (fun x => F x - Metric.infDist x Y) ∧
      tsupport (fun x => F x - Metric.infDist x Y) ⊆ U ∧
      ∀ x ∈ O, ∀ v ∈ finiteMinimizingDirectionsTo g Y x, ∀ w : TangentSpace I x,
        |mvfderiv (I := I) F x w + g.inner x v w| ≤ ε / 25 * Real.sqrt (g.inner x w w) :=
  exists_localized_distance_smoothing_with_gradient_bound g hr hnorm hε hY hYne hU hUY
    (fun q hq v hv v' hv' => (DifferentialGeometry.Geometry.Comparison.sqrt_finite_inner_sub_le_arccos g hv.1 hv'.1).trans_lt
      (hdir q hq v hv v' hv')) hC hCU he

theorem exists_localized_point_distance_smoothing_with_gradient_bound [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {ε : ℝ} (hε : 0 < ε) {p : M} {U C : Set M} (hU : IsOpen U) (hpU : p ∉ U)
    (hdiam : ∀ q ∈ U, ∀ v ∈ finiteMinimizingDirectionsTo g {p} q,
      ∀ v' ∈ finiteMinimizingDirectionsTo g {p} q,
        Real.sqrt (g.inner q (v - v') (v - v')) < min 1 ε / 100)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - dist x p| < e) ∧ (∀ x, x ∉ U → F x = dist x p) ∧
      (∀ x y, |(F x - dist x p) - (F y - dist y p)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F ∧
      HasCompactSupport (fun x => F x - dist x p) ∧ tsupport (fun x => F x - dist x p) ⊆ U ∧
      ∀ x ∈ O, ∀ v ∈ finiteMinimizingDirectionsTo g {p} x, ∀ w : TangentSpace I x,
        |mvfderiv (I := I) F x w + g.inner x v w| ≤ ε / 25 * Real.sqrt (g.inner x w w) := by
  have h := exists_localized_distance_smoothing_with_gradient_bound g hr hnorm hε isClosed_singleton
    (singleton_nonempty p) hU (Set.subset_compl_singleton_iff.mpr hpU) hdiam hC hCU he
  simp only [Metric.infDist_singleton] at h
  exact h


end DifferentialGeometry.Geometry.Comparison
