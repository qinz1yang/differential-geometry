import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6StatementP6A

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

theorem scalar_le_of_threshold_points_P6A {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {ρ q K : ℝ} (hρ : 0 < ρ)
    (hp : metricScalarAt g p ≤ q)
    (hE : ∀ y ∈ riemannianBallOf g p ρ, metricScalarAt g y = q →
      ∀ z ∈ riemannianBallOf g y (2 * ρ), metricScalarAt g z ≤ K * q) :
    ∀ z ∈ riemannianBallOf g p ρ, metricScalarAt g z ≤ max q (K * q) := by
  intro z hz
  rcases le_or_gt (metricScalarAt g z) q with hzq | hzq
  · exact hzq.trans (le_max_left _ _)
  have hconn := (isPathConnected_riemannianBallOf g p hρ).isConnected.isPreconnected
  have hpmem : p ∈ riemannianBallOf g p ρ := by
    change riemannianEDistOf g p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hcont : Continuous (fun x : M => metricScalarAt g x) := (metricScalar_smooth g).continuous
  obtain ⟨y, hy, hyq⟩ := hconn.intermediate_value hpmem hz hcont.continuousOn ⟨hp, hzq.le⟩
  have hzy : z ∈ riemannianBallOf g y (2 * ρ) := by
    change riemannianEDistOf g y z < ENNReal.ofReal (2 * ρ)
    have h1 : riemannianEDistOf g y p < ENNReal.ofReal ρ := by
      rw [riemannianEDistOf_comm]
      exact hy
    have h2 : riemannianEDistOf g p z < ENNReal.ofReal ρ := hz
    calc riemannianEDistOf g y z ≤ riemannianEDistOf g y p + riemannianEDistOf g p z :=
          riemannianEDistOf_triangle g y p z
      _ < ENNReal.ofReal ρ + ENNReal.ofReal ρ := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal (2 * ρ) := by rw [two_mul, ENNReal.ofReal_add hρ.le hρ.le]
  exact (hE y hy hyq z hzy).trans (le_max_right _ _)

theorem canonicalScale_of_small_radius_P6A {ρ : ℝ → ℝ} (hanti : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {K₁ T t r : ℝ} (hK₁ : 0 < K₁) (hT : 0 < T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hr : 0 < r)
    (hrt : r ≤ (Real.sqrt (K₁ / T) * ρ T) * Real.sqrt t) :
    (ρ t ^ 2)⁻¹ ≤ K₁ * (r ^ 2)⁻¹ := by
  have hρt : 0 < ρ t := hpos t ht0
  have hρT : 0 < ρ T := hpos T hT.le
  have hmono : ρ T ≤ ρ t := hanti (mem_Ici.2 ht0) (mem_Ici.2 hT.le) htT
  have hKT : 0 ≤ K₁ / T := div_nonneg hK₁.le hT.le
  have hsq : r ^ 2 ≤ (K₁ / T) * ρ T ^ 2 * t := by
    have h := pow_le_pow_left₀ hr.le hrt 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hKT, Real.sq_sqrt ht0] at h
    exact h
  have hstep : (K₁ / T) * ρ T ^ 2 * t ≤ K₁ * ρ t ^ 2 := by
    have htT' : t / T ≤ 1 := (div_le_one hT).2 htT
    have hρsq : ρ T ^ 2 ≤ ρ t ^ 2 := pow_le_pow_left₀ hρT.le hmono 2
    have hexp : (K₁ / T) * ρ T ^ 2 * t = K₁ * ρ T ^ 2 * (t / T) := by
      field_simp
    rw [hexp]
    have htT0 : 0 ≤ t / T := div_nonneg ht0 hT.le
    calc K₁ * ρ T ^ 2 * (t / T) ≤ K₁ * ρ T ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left htT' (by positivity)
      _ = K₁ * ρ T ^ 2 := mul_one _
      _ ≤ K₁ * ρ t ^ 2 := mul_le_mul_of_nonneg_left hρsq hK₁.le
  have hfin : r ^ 2 ≤ K₁ * ρ t ^ 2 := hsq.trans hstep
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hρt 2) (pow_pos hr 2)]
  linarith

end DifferentialGeometry.RicciFlow.LongTime
