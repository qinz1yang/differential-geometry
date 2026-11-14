module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import DifferentialGeometry.Analysis.Calculus.CompositionBounds
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative

@[expose] public section

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

theorem ContinuousLinearMap.comp_fderiv_apply {𝕜 D E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup D] [NormedSpace 𝕜 D] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) {G : D → E} {a : D}
    (hG : DifferentiableAt 𝕜 G a) (h : D) :
    fderiv 𝕜 (fun y => T (G y)) a h = T (fderiv 𝕜 G a h) := by
  have hD := (T.hasFDerivAt.comp a hG.hasFDerivAt).fderiv
  change fderiv 𝕜 (T ∘ G) a h = _
  rw [hD]
  rfl

namespace DifferentialGeometry.Analysis

theorem c1_pointwise_sub_le_of_derivative_bounds {W : ℝ → WithLp 2 (ℝ × ℝ)}
    (hW : ContDiff ℝ 2 W) {B θ u v du dv : ℝ} (hB : 0 ≤ B) (hfirst : ∀ y, ‖fderiv ℝ W y‖ ≤ B)
    (hsecond : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B) (hθ1 : θ ≤ 1) (huv : |u - v| ≤ θ)
    (hd : |du - dv| ≤ θ) (hdv : |dv| ≤ 2) :
    ‖W u - W v‖ ≤ 4 * B * θ ∧ ‖fderiv ℝ W u du - fderiv ℝ W v dv‖ ≤ 4 * B * θ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans huv
  have hθ1' : θ ≤ 1 := hθ1
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hDW : Differentiable ℝ (fderiv ℝ W) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hW).2.2.differentiable (by norm_num)
  let U : ℝ → ℝ := fun t => u + t * du
  let V : ℝ → ℝ := fun t => v + t * dv
  have hU : fderiv ℝ U 0 = ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) du := by
    rw [show U = fun t : ℝ => u + t • du by funext t; simp [U]]
    rw [fderiv_const_add, fderiv_smul_const differentiableAt_id,
      show (fun t : ℝ => t) = id by rfl, fderiv_id]
  have hV : fderiv ℝ V 0 = ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dv := by
    rw [show V = fun t : ℝ => v + t • dv by funext t; simp [V]]
    rw [fderiv_const_add, fderiv_smul_const differentiableAt_id,
      show (fun t : ℝ => t) = id by rfl, fderiv_id]
  have hUdiff : DifferentiableAt ℝ U 0 := by
    rw [show U = fun t : ℝ => u + t • du by funext t; simp [U]]
    fun_prop
  have hVdiff : DifferentiableAt ℝ V 0 := by
    rw [show V = fun t : ℝ => v + t • dv by funext t; simp [V]]
    fun_prop
  have hvalue : ‖U 0 - V 0‖ ≤ θ := by
    simpa [U, V, Real.norm_eq_abs] using huv
  have hderiv : ‖fderiv ℝ U 0 - fderiv ℝ V 0‖ ≤ θ := by
    rw [hU, hV, show
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) du -
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dv =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (du - dv) by
      ext
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_sub]]
    calc
      ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (du - dv)‖ =
          ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖du - dv‖ :=
        ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ 1 * ‖du - dv‖ :=
        mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = ‖du - dv‖ := one_mul _
      _ ≤ θ := by simpa [Real.norm_eq_abs] using hd
  have hDV : ‖fderiv ℝ V 0‖ ≤ 2 := by
    rw [hV]
    calc
      ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) dv‖ =
          ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖dv‖ :=
        ContinuousLinearMap.norm_smulRight_apply _ _
      _ ≤ 1 * ‖dv‖ :=
        mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le (norm_nonneg _)
      _ = ‖dv‖ := one_mul _
      _ ≤ 2 := by simpa [Real.norm_eq_abs] using hdv
  have hmain := c1_comp_sub_le_of_derivative_bounds
    (W := W) (U := U) (V := V) (x := 0) hWd hDW hUdiff hVdiff
    hB hB (by norm_num) hθ0 hfirst hsecond hvalue hderiv hDV
  have hbound : max ‖W (U 0) - W (V 0)‖
      ‖fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0‖ ≤ 4 * B * θ :=
    hmain.trans (by nlinarith [mul_nonneg hB hθ0, hθ1'])
  have happly : (fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0) 1 =
      fderiv ℝ W u du - fderiv ℝ W v dv := by
    rw [sub_apply, fderiv_comp 0 (hWd (U 0)) hUdiff,
      fderiv_comp 0 (hWd (V 0)) hVdiff, hU, hV]
    simp [U, V]
  constructor
  · simpa [U, V] using (le_max_left _ _).trans hbound
  · have hcomp : ‖fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0‖ ≤ 4 * B * θ :=
      (le_max_right _ _).trans hbound
    rw [← happly]
    have hle := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (W ∘ U) 0 - fderiv ℝ (W ∘ V) 0) (1 : ℝ)
    simp only [norm_one, mul_one] at hle
    exact hle.trans hcomp

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]

theorem norm_sub_le_of_affine_approximation {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (ι : WithLp 2 (ℝ × ℝ) →ₗᵢ[ℝ] F) {W : ℝ → WithLp 2 (ℝ × ℝ)}
    (hW : ContDiff ℝ 2 W) {B θ : ℝ} (hB : 0 ≤ B) (hfirst : ∀ y, ‖fderiv ℝ W y‖ ≤ B)
    (hsecond : ∀ y, ‖fderiv ℝ (fderiv ℝ W) y‖ ≤ B) (hθ1 : θ ≤ 1)
    {f : M → F} {U : M → ℝ} {x : M} {r : ℝ} (hr : r ≠ 0)
    (heq : f =ᶠ[𝓝 x] fun y => r • ι (W (U y))) (hU : MDifferentiableAt I 𝓘(ℝ, ℝ) U x)
    {σ c a ν dη : ℝ} (w : TangentSpace I x) (hν : 0 ≤ ν)
    (hval : |U x - (σ * a + c)| ≤ θ) (hder : |mvfderiv I U x w - σ * dη| ≤ θ * ν)
    (hdv : |σ * dη| ≤ 2 * ν) :
    ‖r⁻¹ • f x - ι (W (σ * a + c))‖ ≤ 4 * B * θ ∧
      ‖r⁻¹ • mvfderiv I f x w - ι (fderiv ℝ W (σ * a + c) (σ * dη))‖ ≤ 4 * B * θ * ν := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans hval
  have hWd : Differentiable ℝ W := hW.differentiable (by norm_num)
  have hfx : f x = r • ι (W (U x)) := heq.eq_of_nhds
  have hDx : mvfderiv I f x w = r • ι (fderiv ℝ W (U x) (mvfderiv I U x w)) := by
    have hG : DifferentiableAt ℝ (fun u => r • ι (W u)) (U x) :=
      ((r • ι.toContinuousLinearMap).differentiableAt).comp (U x) (hWd (U x))
    have hm := (hG.hasFDerivAt.hasMFDerivAt.comp x hU.hasMFDerivAt).congr_of_eventuallyEq heq
    rw [mvfderiv_apply, hm.mfderiv]
    change fderiv ℝ (fun u => r • ι (W u)) (U x) (mvfderiv I U x w) = _
    exact (r • ι.toContinuousLinearMap).comp_fderiv_apply (hWd (U x)) (mvfderiv I U x w)
  have hrr : ∀ v : F, r⁻¹ • r • v = v := fun v => by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  constructor
  · rw [hfx, hrr, ← map_sub, LinearIsometry.norm_map]
    exact (c1_pointwise_sub_le_of_derivative_bounds hW hB hfirst hsecond hθ1 hval
      (du := 0) (dv := 0) (by simpa using hθ0) (by norm_num)).1
  · rw [hDx, hrr, ← map_sub, LinearIsometry.norm_map]
    rcases hν.lt_or_eq with hνp | hν0
    · have hd : |mvfderiv I U x w / ν - σ * dη / ν| ≤ θ := by
        rw [← sub_div, abs_div, abs_of_pos hνp, div_le_iff₀ hνp]
        exact hder
      have hdv' : |σ * dη / ν| ≤ 2 := by
        rw [abs_div, abs_of_pos hνp, div_le_iff₀ hνp]
        exact hdv
      have hm := (c1_pointwise_sub_le_of_derivative_bounds hW hB hfirst hsecond hθ1 hval hd hdv').2
      have hsc : fderiv ℝ W (U x) (mvfderiv I U x w) - fderiv ℝ W (σ * a + c) (σ * dη) =
          ν • (fderiv ℝ W (U x) (mvfderiv I U x w / ν) -
            fderiv ℝ W (σ * a + c) (σ * dη / ν)) := by
        rw [smul_sub, ← map_smul, ← map_smul, smul_eq_mul, smul_eq_mul,
          mul_div_cancel₀ _ hνp.ne', mul_div_cancel₀ _ hνp.ne']
      rw [hsc, norm_smul, Real.norm_eq_abs, abs_of_pos hνp]
      nlinarith
    · subst hν0
      have h1 : σ * dη = 0 := by
        have := abs_nonneg (σ * dη)
        exact abs_eq_zero.mp (le_antisymm (by linarith) this)
      have h2 : mvfderiv I U x w = 0 := by
        rw [h1, sub_zero, mul_zero] at hder
        exact abs_eq_zero.mp (le_antisymm hder (abs_nonneg _))
      rw [h1, h2, map_zero, map_zero, sub_zero, norm_zero, mul_zero]

end DifferentialGeometry.Analysis
