module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.FiniteOrderSmoothing
public import DifferentialGeometry.Geometry.Comparison.Distance.GradientEstimate

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian Bundle.ContMDiffRiemannianMetric

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

theorem exists_localized_distance_smoothing_finite [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {ε : ℝ} (hε : 0 < ε) {Y U C : Set M} (hY : IsClosed Y)
    (hYne : Y.Nonempty) (hU : IsOpen U) (hUY : U ⊆ Yᶜ)
    (hdiam : ∀ q ∈ U, ∀ v ∈ finiteMinimizingDirectionsTo g Y q,
      ∀ v' ∈ finiteMinimizingDirectionsTo g Y q, Real.sqrt (g.inner q (v - v') (v - v')) < ε / 4)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
      (∀ x y, |(F x - Metric.infDist x Y) - (F y - Metric.infDist y Y)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F := by
  have hdisj : Disjoint U Y := Set.subset_compl_iff_disjoint_right.mp hUY
  have hloc : ∀ b ∈ U, ∃ W : Set M, IsOpen W ∧ b ∈ W ∧ W ⊆ U ∧ IsCompact (closure W) ∧
      ∀ η > 0, ∃ f' : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f' W ∧
        (∀ x ∈ W, |f' x - Metric.infDist x Y| ≤ η) ∧
        (∀ x ∈ W, ∀ x' ∈ W, |(f' x - Metric.infDist x Y) - (f' x' - Metric.infDist x' Y)| ≤
          3 * ε / 4 * dist x x') ∧
        (∀ x ∈ W, ∀ x' ∈ W, |f' x - f' x'| ≤ (3 * ε / 4 + 1) * dist x x') := by
    intro b hb
    obtain ⟨W, hWo, hbW, hWU, hWc, happ⟩ := exists_local_distance_approximation_finite g hr hnorm hY hYne
      hU hdisj (θ := ε / 4) (L := 3 * ε / 4) (by linarith) hdiam hb
    refine ⟨W, hWo, hbW, hWU, hWc, fun η hη => ?_⟩
    obtain ⟨f', hsm, hcl, hd⟩ := happ η hη
    refine ⟨f', hsm, hcl, hd, fun x hx x' hx' => ?_⟩
    have h1 := hd x hx x' hx'
    have h2 : |Metric.infDist x Y - Metric.infDist x' Y| ≤ 1 * dist x x' := by
      rw [← Real.dist_eq]; exact (Metric.lipschitz_infDist_pt Y).dist_le_mul x x'
    calc |f' x - f' x'| = |((f' x - Metric.infDist x Y) - (f' x' - Metric.infDist x' Y)) +
          (Metric.infDist x Y - Metric.infDist x' Y)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ 3 * ε / 4 * dist x x' + 1 * dist x x' := add_le_add h1 h2
      _ = (3 * ε / 4 + 1) * dist x x' := by ring
  obtain ⟨F, O, hO, hCO, hFO, hclose, hout, hdiff, hlipF⟩ :=
    exists_smoothing_of_local_approximations_finite g hr hnorm (Metric.lipschitz_infDist_pt Y) hU hC hCU
      (by positivity) hloc he (ε' := ε / 4) (by positivity)
  refine ⟨F, O, hO, hCO, hFO, hclose, hout, fun x y => ?_, ?_⟩
  · have := hdiff x y
    calc _ ≤ (3 * ε / 4 + ε / 4) * dist x y := this
      _ = ε * dist x y := by ring
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have hmax : max ((1 : ℝ≥0) : ℝ) (3 * ε / 4 + 1) = 3 * ε / 4 + 1 :=
      max_eq_right (by simp only [NNReal.coe_one, le_add_iff_nonneg_left]; positivity)
    have := hlipF x y
    rw [hmax] at this
    calc _ ≤ (3 * ε / 4 + 1 + ε / 4) * dist x y := this
      _ = (1 + ε) * dist x y := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem mfderiv_le_neg_inner_add_finite [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {Y : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty) {F : M → ℝ} {x : M} (hx : x ∉ Y)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y, |(F y - Metric.infDist y Y) - (F x - Metric.infDist x Y)| ≤ L * dist y x)
    {v : TangentSpace I x} (hv : v ∈ finiteMinimizingDirectionsTo g Y x) (w : E) :
    mvfderiv (I := I) F x w ≤ -g.inner x v w + L * finiteMetricSeminormAt g x w := by
  have _ := hYne
  have h := DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_add_inner_le_of_lipschitz_infDist
    (g := g) (r := r) hr hnorm hY hx hF hL hlip hv (w := w)
  have h1 := (abs_le.mp h).2
  rw [finiteMetricSeminormAt_apply]
  linarith

omit [NeZero (Module.finrank ℝ E)] in
theorem abs_mfderiv_add_inner_le_of_lipschitz_finite [CompleteSpace M] {r : ℕ∞}
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {Y : Set M} (hY : IsClosed Y) (hYne : Y.Nonempty) {F : M → ℝ} {x : M} (hx : x ∉ Y)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F x) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ y, |(F y - Metric.infDist y Y) - (F x - Metric.infDist x Y)| ≤ L * dist y x)
    {v : TangentSpace I x} (hv : v ∈ finiteMinimizingDirectionsTo g Y x) (w : TangentSpace I x) :
    |mvfderiv (I := I) F x w + g.inner x v w| ≤ L * Real.sqrt (g.inner x w w) := by
  have _ := hYne
  exact DifferentialGeometry.Geometry.Comparison.abs_mvfderiv_add_inner_le_of_lipschitz_infDist
    (g := g) (r := r) hr hnorm hY hx hF hL hlip hv w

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

end DifferentialGeometry.Geometry.Collapse
