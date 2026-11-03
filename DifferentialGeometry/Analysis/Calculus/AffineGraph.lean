module

public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open scoped ContDiff Topology

private theorem affine_map_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ᵃ[ℝ] ℝ) (w p : E) (t : ℝ) :
    f (t • w + p) = t * f.linear w + f p := by
  change f (t • w +ᵥ p) = _
  rw [f.map_vadd, map_smul]
  rfl

theorem fderiv_affine_graph_ne_zero_of_independent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f β : E →ᵃ[ℝ] ℝ) (hf : Continuous f) (hβ : Continuous β)
    (h : ∃ v, f.linear v = 0 ∧ β.linear v ≠ 0)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {a : ℝ} (ha : a ≠ 0) (p : E) :
    fderiv ℝ (fun x => a * (Φ (f x) - β x)) p ≠ 0 := by
  obtain ⟨v, hfv, hβv⟩ := h
  let H : E → ℝ := fun x => a * (Φ (f x) - β x)
  have hf' : ContDiff ℝ ∞ (f : E → ℝ) :=
    (⟨f, hf⟩ : E →ᴬ[ℝ] ℝ).contDiff
  have hβ' : ContDiff ℝ ∞ (β : E → ℝ) :=
    (⟨β, hβ⟩ : E →ᴬ[ℝ] ℝ).contDiff
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul ((hΦ.comp hf').sub hβ')
  let γ : ℝ → E := fun t => t • v + p
  have hderiv : HasFDerivAt H (fderiv ℝ H p) p :=
    (hH.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hderiv' : HasFDerivAt H (fderiv ℝ H p) (γ 0) := by
    simpa only [γ, zero_smul, zero_add] using hderiv
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).add_const p
  have hcomp : HasDerivAt (H ∘ γ) (fderiv ℝ H p v) 0 :=
    hderiv'.comp_hasDerivAt 0 hγ
  have hexp : HasDerivAt (H ∘ γ) (-a * β.linear v) 0 := by
    have hfun : (H ∘ γ) = fun t => H p + t * (-a * β.linear v) := by
      funext t
      change a * (Φ (f (γ t)) - β (γ t)) =
        a * (Φ (f p) - β p) + t * (-a * β.linear v)
      rw [show γ t = t • v + p from rfl]
      rw [affine_map_smul_add f v p t, affine_map_smul_add β v p t, hfv]
      simp only [mul_zero, zero_add]
      ring
    rw [hfun]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (-a * β.linear v)).const_add (H p))
  have hvalue : fderiv ℝ H p v = -a * β.linear v := hcomp.unique hexp
  intro hzero
  rw [hzero, zero_apply] at hvalue
  exact (mul_ne_zero (neg_ne_zero.mpr ha) hβv) hvalue.symm

end DifferentialGeometry.Analysis
