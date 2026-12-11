module

public import DifferentialGeometry.Geometry.Geodesic.DistanceBound
public import DifferentialGeometry.Geometry.Exponential.ProperBalls
public import DifferentialGeometry.Geometry.Metric.Approximation.ConeRadialExtensionBounds
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.LocalToGlobal

public section

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
open DifferentialGeometry.Geometry.Geodesic

namespace DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]


theorem exists_riemannian_metric_segment (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (a b : M) :
    ∃ c : Icc (0 : ℝ) 1 → M, Continuous c ∧ c ⟨0, by norm_num⟩ = a ∧ c ⟨1, by norm_num⟩ = b ∧
      ∀ s t, dist (c s) (c t) = dist a b * dist s t := by
  rcases eq_or_ne a b with rfl | hab
  · exact ⟨fun _ => a, continuous_const, rfl, rfl, fun s t => by simp⟩
  have hd : 0 < dist a b := dist_pos.mpr hab
  obtain ⟨w, hw, hend⟩ := Exponential.exists_unit_intrinsic_vector_of_pos_distance g hEnorm a b
    (by rw [DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.riemannianEDist_toReal_eq_dist_of_isRiemannian]; exact hd)
  rw [DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.riemannianEDist_toReal_eq_dist_of_isRiemannian] at hend
  set d := dist a b with hd_def
  let γ := intrinsicGeodesic g hEnorm a w
  have hwn : Real.sqrt (g.inner a w w) = 1 := by rw [hw, Real.sqrt_one]
  have hγ0 : γ 0 = a := intrinsicGeodesic_zero g hEnorm a w
  have hγd : γ d = b := hend
  have hγle (s t : ℝ) (hst : s ≤ t) : dist (γ s) (γ t) ≤ t - s := by
    simpa only [hwn, one_mul] using dist_intrinsicGeodesic_le_mul g hEnorm a w hst
  have hseg (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d) : dist (γ s) (γ t) = t - s := by
    refine le_antisymm (hγle s t hst) ?_
    have h1 := hγle 0 s hs
    have h2 := hγle t d ht
    rw [hγ0] at h1
    rw [hγd] at h2
    have htri := dist_triangle4 a (γ s) (γ t) b
    linarith
  have hcont : Continuous γ := (intrinsicGeodesic_contMDiff g hEnorm a w).continuous
  refine ⟨fun s => γ (d * s), hcont.comp (continuous_const.mul continuous_subtype_val), ?_, ?_, ?_⟩
  · simp only [mul_zero, hγ0]
  · simp only [mul_one]
    exact hγd
  · intro s t
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases le_total (s : ℝ) t with hst | hts
    · rw [hseg _ _ (mul_nonneg hd.le s.2.1) (mul_le_mul_of_nonneg_left hst hd.le)
        (mul_le_of_le_one_right hd.le t.2.2), abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    · rw [dist_comm, hseg _ _ (mul_nonneg hd.le t.2.1) (mul_le_mul_of_nonneg_left hts hd.le)
        (mul_le_of_le_one_right hd.le s.2.2), abs_of_nonneg (sub_nonneg.mpr hts)]
      ring

theorem exists_riemannian_outward_point (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {p : M} {C : Type*} [MetricSpace C] {o : C} {δ : ℝ}
    (φ : KleinerLottApprox p o δ) (H : DifferentialGeometry.Geometry.Metric.RadialConeData o) {a b μ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hδa : δ < a / 10) (hδb : δ < 1 / (4 * b + 20)) (hμ : 15 * δ < μ * a) {q : M}
    (hq : a ≤ dist p q ∧ dist p q ≤ b) :
    ∃ q', dist p q' = 2 * dist p q ∧ dist p q ≤ dist q q' ∧
      dist q q' < dist p q + 15 * δ ∧ dist q q' < (1 + μ) * dist p q :=
  φ.exists_outward_point_on_annulus_lt_mul H (exists_riemannian_metric_segment g hEnorm) ha hab
    hδa hδb hμ hq

end DifferentialGeometry.Geometry.Comparison
