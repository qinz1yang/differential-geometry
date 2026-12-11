module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import DifferentialGeometry.Analysis.Parabolic.AbstractSemigroup.Spectral.Duhamel
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.TimeDerivative
public import DifferentialGeometry.Analysis.Integration.Convolution.ExponentialConvolution
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.Semigroup.DuhamelRegularity

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace BigOperators ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic


variable {ι : Type*} {X : Type*} [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [CompleteSpace X]

def abstractSpectralDuhamelDeriv
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (u₀ : X) (F F' : ℝ → X) (t : ℝ) : X :=
  Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDeriv b lam t u₀ +
    abstractSpectralSemigroup b hlam t (F 0) +
    abstractSpectralDuhamel b hlam 0 F' t

theorem abstractSpectralDuhamelDeriv_repr_apply
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (u₀ : X) {F F' : ℝ → X} (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : Continuous F') {t : ℝ} (ht : 0 < t) (i : ι) :
    (b.repr (abstractSpectralDuhamelDeriv b hlam u₀ F F' t) : ι → ℝ) i =
      -(lam i) *
          (b.repr (abstractSpectralDuhamel b hlam u₀ F t) : ι → ℝ) i +
        (b.repr (F t) : ι → ℝ) i := by
  have hFcont : Continuous F :=
    continuous_iff_continuousAt.mpr fun s => (hF s).continuousAt
  have hfmode : ∀ s, HasDerivAt
      (fun y : ℝ => (b.repr (F y) : ι → ℝ) i)
      ((b.repr (F' s) : ι → ℝ) i) s := by
    intro s
    simpa [b.repr_apply_apply] using
      ((hasDerivAt_const s (b i)).inner ℝ (hF s))
  have hip := DifferentialGeometry.Analysis.Integration.Convolution.integral_exp_mul_deriv_eq
    (lam i) t hfmode
    (by
      have hlin : Continuous (fun z : X => (b.repr z : ι → ℝ) i) := by
        have h := (innerSL (𝕜 := ℝ) (E := X) (b i)).continuous
        exact h.congr fun z => (b.repr_apply_apply z i).symm
      exact hlin.comp hF')
  simp only [abstractSpectralDuhamelDeriv]
  rw [map_add, map_add]
  change
    (b.repr (Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDeriv b lam t u₀) : ι → ℝ) i +
        (b.repr (abstractSpectralSemigroup b hlam t (F 0)) : ι → ℝ) i +
        (b.repr (abstractSpectralDuhamel b hlam 0 F' t) : ι → ℝ) i = _
  rw [Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDeriv_repr_apply b hlam ht,
    abstractSpectralSemigroup_repr_apply b hlam ht.le,
    abstractSpectralDuhamel_repr_apply b hlam 0 hF' ht.le]
  simp only [Spectral.Intrinsic.HeatSemigroup.heatDerivCoeff_def, heatCoeff_def]
  have hrepr_zero : (b.repr (0 : X) : ι → ℝ) i = 0 := by
    rw [map_zero]
    rfl
  rw [hrepr_zero, mul_zero, zero_add]
  rw [abstractSpectralDuhamel_repr_apply b hlam u₀ hFcont ht.le]
  linarith only [hip]

theorem abstractSpectralDuhamel_hasDerivAt_of_hasDerivAt
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (u₀ : X) {F F' : ℝ → X} (hF : ∀ s, HasDerivAt F (F' s) s)
    (hF' : Continuous F') {t : ℝ} (ht : 0 < t) :
    HasDerivAt (abstractSpectralDuhamel b hlam u₀ F)
      (abstractSpectralDuhamelDeriv b hlam u₀ F F' t) t := by
  let D : ℝ → X →L[ℝ] X := fun q =>
    if hq : 0 < q then Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDerivCLM b hlam q hq else 0
  have hD : ∀ q > 0, ∀ v : X,
      HasDerivAt (fun s : ℝ => abstractSpectralBoundedC0Semigroup b hlam s v) (D q v) q := by
    intro q hq v
    simpa only [D, dite_eq_left hq, abstractSpectralBoundedC0Semigroup_apply,
      Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDerivCLM_apply] using
      Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroup_hasDerivAt b hlam hq v
  have h := DifferentialGeometry.Analysis.Parabolic.QuasiLinear.duhamel_hasDerivAt_of_hasDerivAt
    (S := abstractSpectralBoundedC0Semigroup b hlam) (D := D) (u₀ := u₀)
    (F := F) (F' := F') hD hF hF' ht
  change HasDerivAt (QuasiLinear.duhamel (abstractSpectralBoundedC0Semigroup b hlam) u₀ F)
    (Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDeriv b lam t u₀ +
      (abstractSpectralSemigroup b hlam t) (F 0) +
      abstractSpectralDuhamel b hlam 0 F' t) t
  simpa only [D, dite_eq_left ht, Spectral.Intrinsic.HeatSemigroup.abstractSpectralSemigroupDerivCLM_apply,
    abstractSpectralBoundedC0Semigroup_apply, abstractSpectralDuhamel, QuasiLinear.duhamel,
    map_zero, zero_add] using h

theorem abstractSpectralDuhamel_hasDerivAt_of_contDiff
    (b : HilbertBasis ι ℝ X) {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (u₀ : X) {F : ℝ → X} (hF : ContDiff ℝ 1 F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (abstractSpectralDuhamel b hlam u₀ F)
      (abstractSpectralDuhamelDeriv b hlam u₀ F (deriv F) t) t := by
  exact abstractSpectralDuhamel_hasDerivAt_of_hasDerivAt b hlam u₀
    (fun q => (hF.differentiable one_ne_zero q).hasDerivAt)
    hF.continuous_deriv_one ht

end Parabolic
end Analysis
end DifferentialGeometry

end
