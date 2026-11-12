module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Geometry.Metric.CurveLength
public import DifferentialGeometry.Geometry.Metric.CurveSpeedCalculus

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem deriv_comp_curve {Z : M → ℝ} {γ : ℝ → M} {t : ℝ}
    (hZ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
    deriv (Z ∘ γ) t =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) := by
  have hD := mfderiv_comp t hZ hγ
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Z ∘ γ) t := hZ.comp t hγ
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Z ∘ γ) t (1 : ℝ) = deriv (Z ∘ γ) t := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := Z ∘ γ) (x := t)
  rw [← h1, hD]
  rfl

theorem ofReal_abs_sub_le_two_mul_curveELength
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Z : M → ℝ} {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc a b))
    (hZ : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z (γ t))
    (hdz : ∀ t ∈ Ioo a b, ∀ w : TangentSpace 𝓘(ℝ, E) (γ t),
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z (γ t) w) ^ 2 ≤ 4 * g.inner (γ t) w w) :
    ENNReal.ofReal |Z (γ b) - Z (γ a)| ≤ 2 * riemannianCurveELength g γ a b := by
  simpa using
    DifferentialGeometry.Geometry.abs_sub_le_mul_riemannianCurveELength_of_mfderiv_sq_le
      g hab (by norm_num : (0 : ℝ) ≤ 2) hγ hZ (fun t ht w => by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hdz t ht w)

theorem stay_or_exit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Nset : Set M} (hN : IsOpen Nset) {Z : M → ℝ}
    (hZ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 Z Nset)
    (hcl : closure {p : M | p ∈ Nset ∧ |Z p| < 20} ⊆ Nset)
    (hdz : ∀ p ∈ Nset, |Z p| < 20 → ∀ w : TangentSpace 𝓘(ℝ, E) p,
      (show ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) Z p w) ^ 2 ≤ 4 * g.inner p w w)
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1))
    (h0 : γ 0 ∈ Nset) (h0' : |Z (γ 0)| < 20) :
    ((∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Nset ∧ |Z (γ t)| < 20) ∧
        ENNReal.ofReal |Z (γ 1) - Z (γ 0)| ≤ 2 * riemannianCurveELength g γ 0 1) ∨
      ENNReal.ofReal (20 - |Z (γ 0)|) ≤ 2 * riemannianCurveELength g γ 0 1 := by
  simpa using
    DifferentialGeometry.Geometry.stay_or_exit_of_gradient_bound g hN hZ
      (by norm_num : (0 : ℝ) < 2) hcl
      (fun p hp hlt w => by
        simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hdz p hp hlt w)
      hγ h0 h0'

end DifferentialGeometry.RicciFlow.LongTime
