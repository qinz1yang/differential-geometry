module

public import DifferentialGeometry.Geometry.Fibration.EdgeGraphModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Fibration

open DifferentialGeometry.Geometry.Collapse

theorem blockGraph_norm_le_fderiv_of_own_block {κ : Type*} [Fintype κ] {V : κ → Type*}
    [∀ t, NormedAddCommGroup (V t)] [∀ t, InnerProductSpace ℝ (V t)]
    {φ : ∀ t, ℝ → V t} (hφ : ∀ t, Differentiable ℝ (φ t)) (i : κ)
    (e : WithLp 2 (ℝ × ℝ) →L[ℝ] V i) (he : ∀ y, ‖e y‖ = ‖y‖)
    (hown : φ i = fun a => e (WithLp.toLp 2 (a, (1 : ℝ)))) (a x : ℝ) :
    ‖x‖ ≤ ‖fderiv ℝ (blockGraph φ) a x‖ := by
  have hcomp := fderiv_blockGraph_apply hφ a x i
  let v₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  let v₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))
  let line : ℝ → WithLp 2 (ℝ × ℝ) := fun a => WithLp.toLp 2 (a, (1 : ℝ))
  have hline_eq : line = fun a => ContinuousLinearMap.toSpanSingleton ℝ v₁ a + v₀ := by
    funext a
    rw [ContinuousLinearMap.toSpanSingleton_apply, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    simp [line]
  have hv₁ : ‖v₁‖ = 1 := by
    change ‖(WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) : WithLp 2 (ℝ × ℝ))‖ = 1
    rw [WithLp.prod_norm_eq_of_L2]
    simp
  have hline_hd : HasFDerivAt line (ContinuousLinearMap.toSpanSingleton ℝ v₁) a := by
    rw [hline_eq]
    exact (ContinuousLinearMap.toSpanSingleton ℝ v₁).hasFDerivAt.add_const v₀
  have hline_fderiv : fderiv ℝ line a x = x • v₁ := by
    rw [hline_hd.fderiv]
    rfl
  have he_hd : HasFDerivAt (fun y : WithLp 2 (ℝ × ℝ) => e y) e (line a) :=
    e.hasFDerivAt
  have hcomp_hd : HasFDerivAt (fun a => e (line a))
      (e.comp (ContinuousLinearMap.toSpanSingleton ℝ v₁)) a :=
    he_hd.comp a hline_hd
  have hcomp_fderiv : fderiv ℝ (fun a => e (line a)) a x = e (x • v₁) := by
    rw [hcomp_hd.fderiv]
    simp
  have hval : fderiv ℝ (φ i) a x = e (x • v₁) := by
    rw [hown]
    simpa [line] using hcomp_fderiv
  have hnorm : ‖e (x • v₁)‖ = ‖x‖ := by
    rw [he, norm_smul, hv₁, mul_one]
  calc ‖x‖ = ‖fderiv ℝ (blockGraph φ) a x i‖ := by
        rw [hcomp, ← hnorm, ← hval]
    _ ≤ ‖fderiv ℝ (blockGraph φ) a x‖ := PiLp.norm_apply_le _ _

end DifferentialGeometry.Geometry.Fibration
