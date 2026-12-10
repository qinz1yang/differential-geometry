module

public import DifferentialGeometry.Geometry.Comparison.DistanceHessianLocal
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PathLength

public section

set_option autoImplicit false
noncomputable section
open Manifold Set MeasureTheory
open scoped Topology Manifold ContDiff ENNReal NNReal Bundle

namespace DifferentialGeometry.Geometry

theorem pathLength_eq_ofReal_arcLength
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) :
    metricPathELength g γ 0 1 = ENNReal.ofReal (Comparison.Variation.Curve.arcLength g γ 0 1) := by
  rw [metricPathELength_eq]
  unfold Comparison.Variation.Curve.arcLength
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact (ofReal_integral_eq_lintegral_ofReal
    ((Comparison.Variation.Curve.integrableOn_sqrt_gInner_velocity_on_Icc_of_contMDiffOn g zero_le_one hγ.contMDiffOn).mono_set Ioo_subset_Icc_self)
    (ae_of_all _ (fun _ => Real.sqrt_nonneg _))).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem lipschitzOnWith_of_subinterval_lengths
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {gamma : ℝ → M} (hsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc (0 : ℝ) 1))
    {rho : ℝ} (hrho : 0 ≤ rho) {L : ℝ≥0} (hL : rho ≤ L)
    (hsub : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      metricPathELength g gamma a b = ENNReal.ofReal (b - a) * ENNReal.ofReal rho) :
    LipschitzOnWith L gamma (Icc (0 : ℝ) 1) := by
  have hordered (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
      (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
      dist (gamma a) (gamma b) ≤ (L : ℝ) * dist a b := by
    have hC1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc a b) :=
      hsmooth.mono (Icc_subset_Icc ha.1 hb.2)
    have hbound := edistOf_le_metricPathELength g hab hC1
    rw [← hmetric, edist_dist, hsub a ha b hb,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hab)] at hbound
    have hreal : dist (gamma a) (gamma b) ≤ (b - a) * rho :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.mpr hab) hrho)).mp hbound
    calc
      _ ≤ (b - a) * rho := hreal
      _ ≤ (b - a) * (L : ℝ) := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hab)
      _ = _ := by rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro a ha b hb
  rcases le_total a b with hab | hba
  · exact hordered a ha b hb hab
  · simpa only [dist_comm] using hordered b hb a ha hba


attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemannianEDistOf_le_of_within_speed_le
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    (g : SmoothRiemannianMetric I Q) (gamma : ℝ → Q)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc (0 : ℝ) 1))
    (V : ℝ)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (g.inner (gamma t)
      (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1)
      (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1)) ≤ V) :
    riemannianEDistOf g (gamma 0) (gamma 1) ≤ ENNReal.ofReal V := by
  let : Bundle.RiemannianBundle (TangentSpace I : Q → Type _) := ⟨g.toRiemannianMetric⟩
  have hp := Manifold.riemannianEDist_le_pathELength (I := I) hgamma rfl rfl zero_le_one
  change riemannianEDistOf g (gamma 0) (gamma 1) ≤ pathELength I gamma 0 1 at hp
  apply hp.trans
  calc
    pathELength I gamma 0 1 = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
        (Real.sqrt (g.inner (gamma t)
          (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1)
          (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1))) := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc]
      apply lintegral_congr
      intro t
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      congr 2
    _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal V :=
      setLIntegral_mono' measurableSet_Icc (fun t ht => ENNReal.ofReal_le_ofReal (hV t ht))
    _ = ENNReal.ofReal V := by
      rw [setLIntegral_const, Real.volume_Icc]
      simp
end DifferentialGeometry.Geometry
