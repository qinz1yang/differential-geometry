module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.FixedEndpoints
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem edist_le_add_of_ricci_upper_bound_on_window
    {P : PointedRiemannianManifold.{u, 0, 0} (𝓡 3)} {T K : ℝ} (hT : 0 < T) (hK : 0 < K)
    {G : ℝ → SmoothRiemannianMetric (𝓡 3) P.M}
    (hGsol : IsSolutionOn ({ metric := G } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := (𝓡 3)) (M := P.M)) (Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩))
    {a b : ℝ} (ha : -T < a) (hab : a ≤ b) (hb : b ≤ 0) (h4 : b + T ≤ 4 * (a + T))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (G t))
    (hRic : ∀ t ∈ Ioo a b, ∀ z : P.M, ∀ ξ : TangentSpace (𝓡 3) z,
      ricciTensor (G t) z ξ ξ ≤ (3 * K / (t + T)) * (G t).inner z ξ ξ)
    (p x : P.M) (hfin : riemannianEDistOf (G b) p x ≠ ⊤) :
    (∀ s ∈ Icc a b, riemannianEDistOf (G s) p x ≠ ⊤) ∧
      riemannianEDistOf (G a) p x ≤ riemannianEDistOf (G b) p x +
        ENNReal.ofReal (24 * Real.sqrt K * (Real.sqrt (b + T) - Real.sqrt (a + T))) := by
  let D : Analysis.TimeInterval.RealTimeInterval := Analysis.TimeInterval.RealTimeInterval.openClosed (-T) 0 0 ⟨neg_lt_zero.mpr hT, le_rfl⟩
  let S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := (𝓡 3)) (M := P.M) := { metric := G }
  have hu : 0 < a + T := by linarith
  have hsu : 0 < Real.sqrt (a + T) := Real.sqrt_pos.mpr hu
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  set ℓ : ℝ := Real.sqrt (a + T) / Real.sqrt K with hℓdef
  have hℓ : 0 < ℓ := div_pos hsu hsK
  have hℓsq : ℓ ^ 2 = (a + T) / K := by
    rw [hℓdef, div_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hK.le]
  have hcarrier : Icc a b ⊆ D.carrier := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  have hregular : Ioo a b ⊆ D.regular := fun s hs => ⟨ha.trans hs.1, hs.2.trans_le hb⟩
  have hcompl : ∀ s ∈ Icc a b, RiemannianMetricComplete (I := (𝓡 3)) (S.metric s) :=
    fun s hs => hcomplete s hs
  have hRic' : ∀ s ∈ Ioo a b, ∀ z : P.M, ∀ ξ : TangentSpace (𝓡 3) z,
      (riemannianEDistOf (S.metric s) p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (S.metric s) x z < ENNReal.ofReal ℓ) →
      ricciTensor (S.metric s) z ξ ξ ≤ (3 / ℓ ^ 2) * (S.metric s).inner z ξ ξ := by
    intro s hs z ξ _
    have hcoef : 3 / ℓ ^ 2 = 3 * K / (a + T) := by
      rw [hℓsq]
      field_simp [hK.ne', hu.ne']
    have hle : 3 * K / (s + T) ≤ 3 * K / (a + T) := by
      exact div_le_div_of_nonneg_left (by positivity) hu (by linarith [hs.1])
    calc ricciTensor (S.metric s) z ξ ξ
        ≤ (3 * K / (s + T)) * (S.metric s).inner z ξ ξ := hRic s hs z ξ
      _ ≤ (3 * K / (a + T)) * (S.metric s).inner z ξ ξ :=
          mul_le_mul_of_nonneg_right hle (metric_inner_self_nonneg (S.metric s) z ξ)
      _ = (3 / ℓ ^ 2) * (S.metric s).inner z ξ ξ := by rw [hcoef]
  obtain ⟨hfinI, hdist⟩ := riemannianEDistOf_le_add_of_endpoint_ricci_on_interval
    (I := (𝓡 3)) S hGsol (by simp) hab hℓ hcarrier hregular hcompl p x hfin hRic'
  refine ⟨hfinI, hdist.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))⟩
  have hv : 0 ≤ b + T := by linarith
  have hsv0 : 0 ≤ Real.sqrt (b + T) := Real.sqrt_nonneg _
  have hsvu : Real.sqrt (a + T) ≤ Real.sqrt (b + T) := Real.sqrt_le_sqrt (by linarith)
  have hsv2 : Real.sqrt (b + T) ≤ 2 * Real.sqrt (a + T) := by
    rw [show (2 : ℝ) * Real.sqrt (a + T) = Real.sqrt (4 * (a + T)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    exact Real.sqrt_le_sqrt h4
  have hba : b - a = Real.sqrt (b + T) ^ 2 - Real.sqrt (a + T) ^ 2 := by
    rw [Real.sq_sqrt hv, Real.sq_sqrt hu.le]
    ring
  have h8 : 8 / ℓ = 8 * Real.sqrt K / Real.sqrt (a + T) := by
    rw [hℓdef]
    field_simp
  rw [h8, hba, div_mul_eq_mul_div, div_le_iff₀ hsu]
  nlinarith only [mul_nonneg (mul_nonneg hsK.le (sub_nonneg.mpr hsvu)) (by linarith : (0 : ℝ) ≤
    2 * Real.sqrt (a + T) - Real.sqrt (b + T))]

end DifferentialGeometry.RicciFlow
