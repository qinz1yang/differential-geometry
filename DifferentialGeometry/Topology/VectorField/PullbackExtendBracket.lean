module

public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter FiberBundle
open scoped Topology Manifold ContDiff Bundle

namespace DifferentialGeometry.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem fiberBundleExtend_eq_symmL
    (x : M) (v : TangentSpace I x) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) :
    FiberBundle.extend E v y =
      (trivializationAt E (TangentSpace I) x).symmL ℝ y
        ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v) := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  unfold FiberBundle.extend
  rw [e.symmL_apply hy, e.apply_eq_prod_continuousLinearEquivAt ℝ x hx v]
  apply congrArg (e.symm y)
  exact congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hx) v

private theorem extendBracket_pullback_eventuallyEq (x : M) (v : TangentSpace I x) :
    VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm
        (FiberBundle.extend E v) (Set.range I) =ᶠ[nhdsWithin (extChartAt I x x)
          ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I)]
      fun _ : E => (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v := by
  rw [preimage_univ, univ_inter]
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
  simp only [VectorField.mpullbackWithin_apply]
  have hysrc : (extChartAt I x).symm y ∈ (chartAt H x).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x).map_target hy
  have hybase : (extChartAt I x).symm y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet]
    exact hysrc
  rw [fiberBundleExtend_eq_symmL (I := I) x v hybase]
  rw [TangentBundle.symmL_trivializationAt hysrc]
  rw [(extChartAt I x).right_inv hy]
  exact ContinuousLinearMap.IsInvertible.inverse_apply_self
    (isInvertible_mfderivWithin_extChartAt_symm (I := I) hy) _

theorem mlieBracket_fiberBundleExtend_eq_zero (x : M) (v w : TangentSpace I x) :
    VectorField.mlieBracket I (FiberBundle.extend E v) (FiberBundle.extend E w) x = 0 := by
  rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_apply]
  rw [Filter.EventuallyEq.lieBracketWithin_vectorField_eq_of_mem
    (extendBracket_pullback_eventuallyEq x v) (extendBracket_pullback_eventuallyEq x w)
    (by simp)]
  rw [show VectorField.lieBracketWithin ℝ
      (fun _ : E => (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x v)
      (fun _ : E => (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ x w)
      ((extChartAt I x).symm ⁻¹' Set.univ ∩ Set.range I) (extChartAt I x x) = 0 by
    simp [VectorField.lieBracketWithin]]
  exact ContinuousLinearMap.map_zero _

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

theorem mlieBracket_mpullback_fiberBundleExtend_eq_zero {f : M → M'} {x₀ : M}
    (hf : ContMDiffAt I I' 2 f x₀) (v w : TangentSpace I' (f x₀)) :
    VectorField.mlieBracket I (VectorField.mpullback I I' f (FiberBundle.extend E' v))
      (VectorField.mpullback I I' f (FiberBundle.extend E' w)) x₀ = 0 := by
  have h2 : minSmoothness ℝ 2 = 2 := by rw [minSmoothness_of_isRCLikeNormedField]
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [h2]
    exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) M' := by
    rw [h2]
    exact IsManifold.of_le (n := ∞) (by simp)
  rw [← VectorField.mpullback_mlieBracket (FiberBundle.mdifferentiableAt_extend I' E' v)
    (FiberBundle.mdifferentiableAt_extend I' E' w) hf h2.le]
  rw [VectorField.mpullback_apply, mlieBracket_fiberBundleExtend_eq_zero]
  exact ContinuousLinearMap.map_zero _

theorem mlieBracket_mpullback_eq_zero {f : M → M'} {x₀ : M} (hf : ContMDiffAt I I' 2 f x₀)
    {V W : (y : M') → TangentSpace I' y}
    (hV : MDifferentiableAt I' (I'.prod 𝓘(ℝ, E'))
      (fun y => (⟨y, V y⟩ : TotalSpace E' (TangentSpace I'))) (f x₀))
    (hW : MDifferentiableAt I' (I'.prod 𝓘(ℝ, E'))
      (fun y => (⟨y, W y⟩ : TotalSpace E' (TangentSpace I'))) (f x₀))
    (h0 : VectorField.mlieBracket I' V W (f x₀) = 0) :
    VectorField.mlieBracket I (VectorField.mpullback I I' f V)
      (VectorField.mpullback I I' f W) x₀ = 0 := by
  have h2 : minSmoothness ℝ 2 = 2 := by rw [minSmoothness_of_isRCLikeNormedField]
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [h2]
    exact IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I' (minSmoothness ℝ 2) M' := by
    rw [h2]
    exact IsManifold.of_le (n := ∞) (by simp)
  rw [← VectorField.mpullback_mlieBracket hV hW hf h2.le, VectorField.mpullback_apply, h0]
  exact ContinuousLinearMap.map_zero _

end DifferentialGeometry.VectorField
