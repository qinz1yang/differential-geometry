module

public import DifferentialGeometry.Analysis.SpecialFunctions.Trigonometric.HyperbolicEstimates
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal
public import DifferentialGeometry.Geometry.Comparison.Geodesic.DistanceBound
public import DifferentialGeometry.Geometry.Comparison.Hinge.NearestDirections
public import DifferentialGeometry.Geometry.Comparison.ModelAngle
public import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Comparison.Soul.InwardMinimizingDirections
public import DifferentialGeometry.Geometry.Comparison.Soul.NoncriticalDistance
public import DifferentialGeometry.Geometry.Comparison.Toponogov.HyperbolicComparisonAngle
public import DifferentialGeometry.Geometry.Comparison.Toponogov.LowerCurvatureHinge
public import DifferentialGeometry.Geometry.Comparison.TriangleExcessAngle
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic
public import DifferentialGeometry.Geometry.Metric.Approximation.CoarseBorderDistance
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
public import DifferentialGeometry.Geometry.Metric.TangentNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

@[expose] public section

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Real Metric
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Comparison.Toponogov
open DifferentialGeometry.Geometry.Topology
open DifferentialGeometry.MetricGeometry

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

theorem exists_coarseBorder_outward_hinge (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Q : M → WithLp 2 (ℝ × ℝ)} {p : M} {A : Set M} {Δ τ κ : ℝ}
    (hΔ : 0 < Δ) (hτ : τ ≤ 1) (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hcover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball p (200 * Δ), dist (Q x) z ≤ τ * Δ)
    (hpA : p ∈ A)
    (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    (hbordercover : ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hκ : 0 ≤ κ) (hκΔ : κ * Δ ≤ 1 / 100)
    (hsec : ∀ z ∈ ball p (1000 * Δ), SectionalBoundedBelowAt g z (-κ ^ 2))
    {x : M} (hx : x ∈ ball p (30 * Δ)) (hlo : 4 * (τ * Δ) < infDist x A)
    (hhi : infDist x A ≤ 12 * Δ) :
    ∃ y ∈ ball p (70 * Δ), |dist x y - infDist x A| ≤ 4 * (τ * Δ) ∧
      |infDist y A - 2 * infDist x A| ≤ 7 * (τ * Δ) ∧ 0 < dist x y ∧
      ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm y x,
        ∀ v ∈ minimizingDirectionsTo g hEnorm A x,
          g.inner x (v + w) (v + w) ≤ 44 * (τ * Δ) * (1 / infDist x A + 1 / dist x y) := by
  obtain ⟨y, hy, hxy, hay⟩ := exists_coarseBorder_outward_point hΔ hτ hQp hdist hheight hcover hpA
    hborder hbordercover hx hhi
  have hp : p ∈ ball p (200 * Δ) := mem_ball_self (by positivity)
  have hτ0 : 0 ≤ τ * Δ := by simpa using hdist p hp p hp
  set a := infDist x A with ha_def
  set ℓ := dist x y with hℓ_def
  obtain ⟨hxy1, hxy2⟩ := abs_le.mp hxy
  obtain ⟨hay1, hay2⟩ := abs_le.mp hay
  have ha : 0 < a := lt_of_le_of_lt (by positivity) hlo
  have hℓ : 0 < ℓ := by linarith
  refine ⟨y, hy, hxy, hay, hℓ, fun w hw v hv => ?_⟩
  set k : ℝ := 1 / (100 * Δ) with hk_def
  have hk : 0 < k := by positivity
  have hκk : κ ≤ k := by
    rw [hk_def, le_div_iff₀ (by positivity)]
    linarith
  have hsq : -k ^ 2 ≤ -κ ^ 2 := by nlinarith
  have hsec' : ∀ z ∈ ball p (1000 * Δ), SectionalBoundedBelowAt g z (-k ^ 2) :=
    fun z hz => SectionalBoundedBelowAt.mono (hsec z hz) hsq
  have hxp : dist x p < 30 * Δ := hx
  have hτΔ : τ * Δ ≤ Δ := by nlinarith
  have hR : dist x p + 2 * a + ℓ < 1000 * Δ := by linarith
  have hmain := Geodesic.one_add_inner_le_of_nearest_direction g hEnorm hk hsec' ha hℓ hR
    hv.1 hv.2 hw.1 (by rw [dist_comm]; exact hw.2)
  have hkal : k * (a + ℓ) ≤ 1 := by
    rw [hk_def, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hcosh : cosh (k * (a + ℓ)) ≤ 2 := by
    have ht0 : 0 ≤ k * (a + ℓ) := by positivity
    have h := Real.cosh_sub_one_le_sq ht0 hkal
    have ht2 : (k * (a + ℓ)) ^ 2 ≤ 1 := by nlinarith
    linarith
  have hdy : infDist y A ≤ a + ℓ := by
    have h := infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
    rw [dist_comm y x] at h
    exact h
  have hexcess : a + ℓ - infDist y A ≤ 11 * (τ * Δ) := by linarith
  have hbound : cosh (k * (a + ℓ)) * (a + ℓ - infDist y A) * (a + ℓ) / (a * ℓ) ≤
      22 * (τ * Δ) * (1 / a + 1 / ℓ) := by
    rw [div_le_iff₀ (by positivity)]
    have he : 22 * (τ * Δ) * (1 / a + 1 / ℓ) * (a * ℓ) = 2 * (11 * (τ * Δ)) * (a + ℓ) := by
      field_simp
      ring
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul hcosh hexcess (by linarith) (by norm_num)
  have hexp : g.inner x (v + w) (v + w) = g.inner x v v + 2 * g.inner x v w + g.inner x w w := by
    simp only [map_add, add_apply, g.symm x w v]
    ring
  rw [hexp, hv.1, hw.1]
  linarith

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [MetricSpace M]
  [SigmaCompactSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem sqrt_gInner_sub_le_of_sum_bounds {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {g : SmoothRiemannianMetric I M} (hEnorm : IsMetricNorm g) {x : M}
    {v v' w : TangentSpace I x} {r : ℝ}
    (hv : g.inner x (v + w) (v + w) ≤ r ^ 2) (hv' : g.inner x (v' + w) (v' + w) ≤ r ^ 2)
    (hr : 0 ≤ r) :
    Real.sqrt (g.inner x (v - v') (v - v')) ≤ 2 * r := by
  have htri : ‖v - v'‖ ≤ ‖v + w‖ + ‖v' + w‖ := by
    have hsplit : v - v' = (v + w) - (v' + w) := by abel
    rw [hsplit]
    exact norm_sub_le _ _
  rw [DifferentialGeometry.Geometry.Metric.norm_tangent_eq_sqrt_gInner hEnorm, DifferentialGeometry.Geometry.Metric.norm_tangent_eq_sqrt_gInner hEnorm,
    DifferentialGeometry.Geometry.Metric.norm_tangent_eq_sqrt_gInner hEnorm] at htri
  have h1 := Real.sqrt_le_sqrt hv
  have h2 := Real.sqrt_le_sqrt hv'
  rw [Real.sqrt_sq hr] at h1 h2
  linarith

theorem coarseBorder_nearest_directions (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Q : M → WithLp 2 (ℝ × ℝ)} {p : M} {A : Set M} {Δ τ κ : ℝ}
    (hΔ : 0 < Δ) (hτ : 0 < τ) (hτsmall : τ < 1 / 10000) (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hcover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball p (200 * Δ), dist (Q x) z ≤ τ * Δ)
    (hpA : p ∈ A)
    (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    (hbordercover : ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hκ : 0 ≤ κ) (hκΔ : κ * Δ ≤ 1 / 100)
    (hsec : ∀ z ∈ ball p (1000 * Δ), SectionalBoundedBelowAt g z (-κ ^ 2))
    {x : M} (hx : x ∈ ball p (30 * Δ)) (hlo : Δ / 2 ≤ infDist x A)
    (hhi : infDist x A ≤ 12 * Δ) :
    (∃ y ∈ ball p (70 * Δ), |dist x y - infDist x A| ≤ 4 * (τ * Δ) ∧
      |infDist y A - 2 * infDist x A| ≤ 7 * (τ * Δ) ∧
      ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm y x,
        ∀ v ∈ minimizingDirectionsTo g hEnorm A x, g.inner x (v + w) (v + w) ≤ 200 * τ) ∧
    (∀ v ∈ minimizingDirectionsTo g hEnorm A x, ∀ v' ∈ minimizingDirectionsTo g hEnorm A x,
      Real.sqrt (g.inner x (v - v') (v - v')) ≤ 2 * Real.sqrt (200 * τ)) ∧
    2 * Real.sqrt (200 * τ) < 30 * Real.sqrt τ := by
  have hτΔ : τ * Δ < Δ / 10000 := by nlinarith
  have hτΔ0 : 0 < τ * Δ := by positivity
  obtain ⟨y, hy, hxy, hay, hℓ, hdir⟩ := exists_coarseBorder_outward_hinge g hEnorm hΔ
    (by linarith) hQp hdist hheight hcover hpA hborder hbordercover hκ hκΔ hsec hx
    (by linarith) hhi
  obtain ⟨hxy1, hxy2⟩ := abs_le.mp hxy
  have hnum : 44 * (τ * Δ) * (1 / infDist x A + 1 / dist x y) ≤ 200 * τ := by
    have ha : 1 / infDist x A ≤ 2 / Δ := by
      rw [div_le_div_iff₀ (by linarith) hΔ]
      linarith
    have hℓ' : 1 / dist x y ≤ (100 / 49) / Δ := by
      rw [div_le_div_iff₀ hℓ hΔ]
      nlinarith
    have hsum : 1 / infDist x A + 1 / dist x y ≤ (2 + 100 / 49) / Δ := by
      rw [add_div]
      linarith
    calc 44 * (τ * Δ) * (1 / infDist x A + 1 / dist x y) ≤ 44 * (τ * Δ) * ((2 + 100 / 49) / Δ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 44 * (2 + 100 / 49) * τ := by field_simp
      _ ≤ 200 * τ := by nlinarith
  have hbound : ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm y x,
      ∀ v ∈ minimizingDirectionsTo g hEnorm A x, g.inner x (v + w) (v + w) ≤ 200 * τ :=
    fun w hw v hv => (hdir w hw v hv).trans hnum
  have hyx : y ≠ x := fun h => by rw [h, dist_self] at hℓ; exact lt_irrefl 0 hℓ
  obtain ⟨w, hw⟩ := inwardMinimizingDirections_nonempty (I := I) g hEnorm hyx
  have hr : 0 ≤ Real.sqrt (200 * τ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (200 * τ) ^ 2 = 200 * τ := Real.sq_sqrt (by positivity)
  refine ⟨⟨y, hy, hxy, hay, hbound⟩, fun v hv v' hv' => ?_, ?_⟩
  · exact sqrt_gInner_sub_le_of_sum_bounds hEnorm ((hbound w hw v hv).trans hsq.symm.le)
      ((hbound w hw v' hv').trans hsq.symm.le) hr
  · rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 200)]
    have h200 : Real.sqrt 200 < 15 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hτs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    nlinarith

theorem coarseBorder_abs_infDist_and_nearest_directions (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Q : M → WithLp 2 (ℝ × ℝ)} {p : M} {A : Set M} {Δ τ κ : ℝ}
    (hΔ : 0 < Δ) (hτ : 0 < τ) (hτsmall : τ < 1 / 10000) (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hcover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball p (200 * Δ), dist (Q x) z ≤ τ * Δ)
    (hpA : p ∈ A)
    (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    (hbordercover : ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hκ : 0 ≤ κ) (hκΔ : κ * Δ ≤ 1 / 100)
    (hsec : ∀ z ∈ ball p (1000 * Δ), SectionalBoundedBelowAt g z (-κ ^ 2)) :
    (∀ x ∈ ball p (70 * Δ), |infDist x A - (Q x).snd| ≤ 2 * (τ * Δ)) ∧
    ∀ x ∈ ball p (30 * Δ), Δ / 2 ≤ infDist x A → infDist x A ≤ 12 * Δ →
      (∃ y ∈ ball p (70 * Δ), |dist x y - infDist x A| ≤ 4 * (τ * Δ) ∧
        |infDist y A - 2 * infDist x A| ≤ 7 * (τ * Δ) ∧
        ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm y x,
          ∀ v ∈ minimizingDirectionsTo g hEnorm A x, g.inner x (v + w) (v + w) ≤ 200 * τ) ∧
      (∀ v ∈ minimizingDirectionsTo g hEnorm A x, ∀ v' ∈ minimizingDirectionsTo g hEnorm A x,
        Real.sqrt (g.inner x (v - v') (v - v')) ≤ 2 * Real.sqrt (200 * τ)) ∧
      2 * Real.sqrt (200 * τ) < 30 * Real.sqrt τ :=
  ⟨fun _ hx => coarseBorder_abs_infDist_sub_height_le hΔ (by linarith) hQp hdist hheight hpA hborder
      hbordercover hx,
    fun _ hx hlo hhi => coarseBorder_nearest_directions g hEnorm hΔ hτ hτsmall hQp hdist hheight
      hcover hpA hborder hbordercover hκ hκΔ hsec hx hlo hhi⟩

theorem coarseBorder_nearest_directions_low (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {Q : M → WithLp 2 (ℝ × ℝ)} {p : M} {A : Set M} {Δ τ κ : ℝ}
    (hΔ : 0 < Δ) (hτ : 0 < τ) (hτsmall : τ < 1 / 10000) (hQp : Q p = 0)
    (hdist : ∀ x ∈ ball p (200 * Δ), ∀ y ∈ ball p (200 * Δ),
      |dist (Q x) (Q y) - dist x y| ≤ τ * Δ)
    (hheight : ∀ x ∈ ball p (200 * Δ), 0 ≤ (Q x).snd)
    (hcover : ∀ z : WithLp 2 (ℝ × ℝ), |z.fst| ≤ 100 * Δ → z.snd ∈ Icc 0 (100 * Δ) →
      ∃ x ∈ ball p (200 * Δ), dist (Q x) z ≤ τ * Δ)
    (hpA : p ∈ A)
    (hborder : ∀ a ∈ A ∩ ball p (190 * Δ), (Q a).snd ≤ τ * Δ)
    (hbordercover : ∀ t : ℝ, |t| ≤ 100 * Δ →
      ∃ a ∈ A ∩ ball p (190 * Δ), dist (Q a) (WithLp.toLp 2 (t, (0 : ℝ))) ≤ τ * Δ)
    (hκ : 0 ≤ κ) (hκΔ : κ * Δ ≤ 1 / 100)
    (hsec : ∀ z ∈ ball p (1000 * Δ), SectionalBoundedBelowAt g z (-κ ^ 2))
    {x : M} (hx : x ∈ ball p (30 * Δ)) (hlo : Δ / 50 ≤ infDist x A)
    (hhi : infDist x A ≤ 12 * Δ) :
    (∃ y ∈ ball p (70 * Δ), |dist x y - infDist x A| ≤ 4 * (τ * Δ) ∧
      |infDist y A - 2 * infDist x A| ≤ 7 * (τ * Δ) ∧
      ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm y x,
        ∀ v ∈ minimizingDirectionsTo g hEnorm A x, g.inner x (v + w) (v + w) ≤ 4600 * τ) ∧
    (∀ v ∈ minimizingDirectionsTo g hEnorm A x, ∀ v' ∈ minimizingDirectionsTo g hEnorm A x,
      Real.sqrt (g.inner x (v - v') (v - v')) ≤ 2 * Real.sqrt (4600 * τ)) ∧
    2 * Real.sqrt (4600 * τ) < 140 * Real.sqrt τ := by
  have hτΔ : τ * Δ < Δ / 10000 := by nlinarith
  have hτΔ0 : 0 < τ * Δ := by positivity
  obtain ⟨y, hy, hxy, hay, hℓ, hdir⟩ := exists_coarseBorder_outward_hinge g hEnorm hΔ
    (by linarith) hQp hdist hheight hcover hpA hborder hbordercover hκ hκΔ hsec hx
    (by linarith) hhi
  obtain ⟨hxy1, hxy2⟩ := abs_le.mp hxy
  have hnum : 44 * (τ * Δ) * (1 / infDist x A + 1 / dist x y) ≤ 4600 * τ := by
    have ha : 1 / infDist x A ≤ 50 / Δ := by
      rw [div_le_div_iff₀ (by linarith) hΔ]
      linarith
    have hℓ' : 1 / dist x y ≤ (2500 / 49) / Δ := by
      rw [div_le_div_iff₀ hℓ hΔ]
      nlinarith
    have hsum : 1 / infDist x A + 1 / dist x y ≤ (50 + 2500 / 49) / Δ := by
      rw [add_div]
      linarith
    calc 44 * (τ * Δ) * (1 / infDist x A + 1 / dist x y) ≤
          44 * (τ * Δ) * ((50 + 2500 / 49) / Δ) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 44 * (50 + 2500 / 49) * τ := by field_simp
      _ ≤ 4600 * τ := by nlinarith
  have hbound : ∀ w ∈ inwardMinimizingDirections (I := I) g hEnorm y x,
      ∀ v ∈ minimizingDirectionsTo g hEnorm A x, g.inner x (v + w) (v + w) ≤ 4600 * τ :=
    fun w hw v hv => (hdir w hw v hv).trans hnum
  have hyx : y ≠ x := fun h => by rw [h, dist_self] at hℓ; exact lt_irrefl 0 hℓ
  obtain ⟨w, hw⟩ := inwardMinimizingDirections_nonempty (I := I) g hEnorm hyx
  have hr : 0 ≤ Real.sqrt (4600 * τ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (4600 * τ) ^ 2 = 4600 * τ := Real.sq_sqrt (by positivity)
  refine ⟨⟨y, hy, hxy, hay, hbound⟩, fun v hv v' hv' => ?_, ?_⟩
  · exact sqrt_gInner_sub_le_of_sum_bounds hEnorm ((hbound w hw v hv).trans hsq.symm.le)
      ((hbound w hw v' hv').trans hsq.symm.le) hr
  · rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4600)]
    have h4600 : Real.sqrt 4600 < 70 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hτs : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
    nlinarith

end DifferentialGeometry.Geometry.Collapse
