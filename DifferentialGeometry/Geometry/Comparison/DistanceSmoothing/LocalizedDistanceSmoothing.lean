module

public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.GlobalSmoothing
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalApproximation
public import DifferentialGeometry.Analysis.InnerProductSpace.ChordAngle
public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Comparison.Distance.GradientEstimate
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.FiniteOrderSmoothing

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal ENNReal Bundle
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_localized_distance_smoothing (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) {Y U C : Set M} (hY : IsClosed Y)
    (hYne : Y.Nonempty) (hU : IsOpen U) (hUY : U ⊆ Yᶜ)
    (hdiam : ∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm Y q,
      ∀ v' ∈ minimizingDirectionsTo g hEnorm Y q, Real.sqrt (g.inner q (v - v') (v - v')) < ε / 4)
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
    obtain ⟨W, hWo, hbW, hWU, hWc, happ⟩ := exists_local_distance_approximation g hEnorm hY hYne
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
    exists_smoothing_of_local_approximations g hEnorm (Metric.lipschitz_infDist_pt Y) hU hC hCU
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

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem sqrt_inner_sub_le_arccos (g : SmoothRiemannianMetric I M) {q : M}
    {v v' : TangentSpace I q} (hv : g.inner q v v = 1) (hv' : g.inner q v' v' = 1) :
    Real.sqrt (g.inner q (v - v') (v - v')) ≤ Real.arccos (g.inner q v v') := by
  have _ : FiniteDimensional ℝ E := inferInstance
  let _ : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  have hinner (x y : TangentSpace I q) : inner ℝ x y = g.inner q x y := rfl
  have hnorm (x : TangentSpace I q) : ‖x‖ = Real.sqrt (g.inner q x x) := by
    rw [norm_eq_sqrt_real_inner, hinner x x]
  have hvnorm : ‖v‖ = 1 := by rw [hnorm, hv, Real.sqrt_one]
  have hv'norm : ‖v'‖ = 1 := by rw [hnorm, hv', Real.sqrt_one]
  have h := DifferentialGeometry.Analysis.InnerProductSpace.norm_sub_le_arccos_inner
    hvnorm hv'norm
  rw [hnorm (v - v'), hinner v v'] at h
  exact h

theorem exists_localized_distance_smoothing_of_arccos (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) {Y U C : Set M} (hY : IsClosed Y)
    (hYne : Y.Nonempty) (hU : IsOpen U) (hUY : U ⊆ Yᶜ)
    (hdir : ∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm Y q,
      ∀ v' ∈ minimizingDirectionsTo g hEnorm Y q, Real.arccos (g.inner q v v') < ε / 4)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
      (∀ x y, |(F x - Metric.infDist x Y) - (F y - Metric.infDist y Y)| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F :=
  exists_localized_distance_smoothing g hEnorm hε hY hYne hU hUY
    (fun q hq v hv v' hv' => (sqrt_inner_sub_le_arccos g hv.1 hv'.1).trans_lt
      (hdir q hq v hv v' hv')) hC hCU he

theorem exists_theta_localized_distance_smoothing (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ > 0, θ = ε / 4 ∧ ∀ (Y : Set M), Y.Nonempty → IsClosed Y → ∀ (U : Set M), IsOpen U →
      U ⊆ Yᶜ → (∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm Y q,
        ∀ v' ∈ minimizingDirectionsTo g hEnorm Y q, Real.arccos (g.inner q v v') < θ) →
      ∀ (C : Set M), IsCompact C → C ⊆ U → ∀ e > 0, ∃ F : M → ℝ,
        (∃ K, LipschitzWith K F) ∧ (∃ W, IsOpen W ∧ C ⊆ W ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F W) ∧
        (∀ x, |F x - Metric.infDist x Y| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x Y) ∧
        LipschitzWith (Real.toNNReal ε) (fun x => F x - Metric.infDist x Y) := by
  refine ⟨ε / 4, by positivity, rfl, fun Y hYne hY U hU hUY hdir C hC hCU e he => ?_⟩
  obtain ⟨F, O, hO, hCO, hFO, hclose, hout, hdiff, hlip⟩ :=
    exists_localized_distance_smoothing_of_arccos g hEnorm hε hY hYne hU hUY hdir hC hCU he
  refine ⟨F, ⟨_, hlip⟩, ⟨O, hO, hCO, hFO⟩, hclose, hout, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  rw [Real.dist_eq, Real.coe_toNNReal _ hε.le]
  exact hdiff x y

theorem exists_localized_point_distance_smoothing (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε) {p : M} {U C : Set M} (hU : IsOpen U)
    (hpU : p ∉ U)
    (hdiam : ∀ q ∈ U, ∀ v ∈ minimizingDirectionsTo g hEnorm {p} q,
      ∀ v' ∈ minimizingDirectionsTo g hEnorm {p} q,
        Real.sqrt (g.inner q (v - v') (v - v')) < ε / 4)
    (hC : IsCompact C) (hCU : C ⊆ U) {e : ℝ} (he : 0 < e) :
    ∃ F : M → ℝ, ∃ O : Set M, IsOpen O ∧ C ⊆ O ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O ∧
      (∀ x, |F x - Metric.infDist x {p}| < e) ∧ (∀ x, x ∉ U → F x = Metric.infDist x {p}) ∧
      (∀ x y, |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) ∧
      LipschitzWith (Real.toNNReal (1 + ε)) F :=
  exists_localized_distance_smoothing g hEnorm hε isClosed_singleton (singleton_nonempty p) hU
    (Set.subset_compl_singleton_iff.mpr hpU) hdiam hC hCU he

end DifferentialGeometry.Geometry.Collapse

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem radial_adapted_of_lipschitz_comparison (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (p q : M) {η φ Φ : M → ℝ} {γ t ε ζ : ℝ}
    (hγ : 0 < γ) (ht : 0 ≤ t) (hε : 0 ≤ ε) (hζ : γ + (t + ε) ≤ ζ)
    (hηs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η (Metric.ball q 1))
    (hφs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ (Metric.ball q 1)) (hφq : φ q = 0)
    (hηdiff : ∀ x y, |(η x - dist x p) - (η y - dist y p)| ≤ ε * dist x y)
    (hcomp : ∀ x y, |((dist p x - dist p q) - φ x) -
      ((dist p y - dist p q) - φ y)| ≤ t * dist x y)
    (hφlip : ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q 1,
      |φ x - φ y| ≤ (1 + γ) * dist x y)
    (hφ1 : ∀ x ∈ Metric.ball q 1, Metric.infDist (φ x) (Ioo (-1 : ℝ) 1) ≤ γ)
    (hφ2 : ∀ s ∈ Ioo (-1 : ℝ) 1, Metric.infDist s (φ '' Metric.ball q 1) ≤ γ)
    (hφtest : ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q γ⁻¹, 1 < dist x y →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x y) = y →
      |mvfderiv (I := I) φ x w - (Φ y - Φ x) / dist x y| < γ) :
    (∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q 1,
      |(η x - η q) - (η y - η q)| ≤ (1 + ζ) * dist x y) ∧
    (∀ x ∈ Metric.ball q 1, Metric.infDist (η x - η q) (Ioo (-1 : ℝ) 1) ≤ ζ) ∧
    (∀ s ∈ Ioo (-1 : ℝ) 1,
      Metric.infDist s ((fun x => η x - η q) '' Metric.ball q 1) ≤ ζ) ∧
    ∀ x ∈ Metric.ball q 1, ∀ y ∈ Metric.ball q ζ⁻¹, 1 < dist x y →
      ∀ w : TangentSpace I x, g.inner x w w = 1 →
      intrinsicGeodesic g hEnorm x w (dist x y) = y →
      |mvfderiv (I := I) (fun x => η x - η q) x w - (Φ y - Φ x) / dist x y| < ζ := by
  apply adapted_of_lipschitz_perturbation g hEnorm q hγ (add_nonneg ht hε) hζ
    hφs (hηs.sub contMDiffOn_const) hφq (sub_self _) hφlip hφ1 hφ2 hφtest
  intro x _hx y _hy
  have hsplit : ((η x - η q) - φ x) - ((η y - η q) - φ y) =
      ((η x - dist x p) - (η y - dist y p)) +
        (((dist p x - dist p q) - φ x) - ((dist p y - dist p q) - φ y)) := by
    rw [dist_comm x p, dist_comm y p]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add (hηdiff x y) (hcomp x y)).trans_eq (by ring))

end DifferentialGeometry.Geometry.Comparison

namespace DifferentialGeometry.Geometry.Comparison

open Bundle.ContMDiffRiemannianMetric
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
open DifferentialGeometry.Geometry.Collapse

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


end DifferentialGeometry.Geometry.Comparison
