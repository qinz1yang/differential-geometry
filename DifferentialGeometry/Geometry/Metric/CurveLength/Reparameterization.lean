module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import DifferentialGeometry.Analysis.Calculus.Matrix.Continuity
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Compactness.UniformPositivity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_le_of_speed_le_mul_deriv
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {c : ℝ → M} {φ : ℝ → ℝ} {a b K : ℝ}
    (hK : 0 ≤ K) (hab : a ≤ b)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Set.Icc a b))
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc a b))
    (hmono : StrictMonoOn φ (Set.Icc a b))
    (hderiv : ∀ s ∈ Set.Ioo a b, 0 < deriv φ s)
    (hspeed : ∀ s ∈ Set.Ioo a b,
      Real.sqrt (g.inner (c s) (mfderiv 𝓘(ℝ, ℝ) I c s 1)
        (mfderiv 𝓘(ℝ, ℝ) I c s 1)) ≤ K * deriv φ s) :
    riemannianEDistOf g (c a) (c b) ≤ ENNReal.ofReal (K * (φ b - φ a)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rcases hab.eq_or_lt with rfl | hablt
  · simpa using riemannianEDistOf_self (I := I) g (c a)
  have hmain : Manifold.riemannianEDist I (c a) (c b) ≤
      ENNReal.ofReal (K * (φ b - φ a)) := by
    apply (Manifold.riemannianEDist_le_pathELength hc rfl rfl hab).trans
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    have hpoint : ∀ t ∈ Ioo a b,
        ‖mfderiv 𝓘(ℝ, ℝ) I c t 1‖ₑ ≤ ENNReal.ofReal (K * deriv φ t) := by
      intro t ht
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      exact ENNReal.ofReal_le_ofReal (hspeed t ht)
    calc
      ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ, ℝ) I c t 1‖ₑ ≤
          ∫⁻ t in Ioo a b, ENNReal.ofReal (K * deriv φ t) :=
        setLIntegral_mono' measurableSet_Ioo hpoint
      _ = ENNReal.ofReal (K * (φ b - φ a)) := by
        have hcont : ContinuousOn (derivWithin φ (Icc a b)) (Icc a b) :=
          hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hablt) (by simp)
        have hderivInt : IntervalIntegrable (deriv φ) volume a b := by
          refine (hcont.intervalIntegrable_of_Icc hab).congr_uIoo ?_
          intro t ht
          have ht' : t ∈ Ioo a b := by simpa [uIoo_of_le hab] using ht
          exact derivWithin_of_mem_nhds (Icc_mem_nhds ht'.1 ht'.2)
        have hInt : IntegrableOn (fun t => K * deriv φ t) (Ioo a b) volume :=
          (IntegrableOn.mono_set hderivInt.1 Ioo_subset_Ioc_self).const_mul K
        have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] (fun t => K * deriv φ t) := by
          filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
          exact mul_nonneg hK (hderiv t ht).le
        rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn]
        congr 1
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_deriv_of_contDiffOn_Icc hφ hab]
  simpa [riemannianEDistOf] using hmain

end DifferentialGeometry.Geometry
