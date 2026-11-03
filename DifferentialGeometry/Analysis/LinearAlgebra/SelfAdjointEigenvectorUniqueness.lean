module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

noncomputable section

namespace LinearMap

theorem eq_or_eq_neg_of_is_least_eigenpair
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (T : V →ₗ[ℝ] V)
    {μ ν : ℝ} {v w : V}
    (hv : B v v = 1) (hw : B w w = 1)
    (hμ : T v = μ • v) (hν : T w = ν • w)
    (hleast : ∀ x : V, B x x = 1 → μ ≤ B (T x) x)
    (hleast' : ∀ x : V, B x x = 1 → ν ≤ B (T x) x)
    (hsimple : Module.End.eigenspace T μ = Submodule.span ℝ {v}) :
    ν = μ ∧ (w = v ∨ w = -v) := by
  have hμν : μ ≤ ν := by
    have h := hleast w hw
    rwa [hν, map_smul, LinearMap.smul_apply, hw, smul_eq_mul, mul_one] at h
  have hνμ : ν ≤ μ := by
    have h := hleast' v hv
    rwa [hμ, map_smul, LinearMap.smul_apply, hv, smul_eq_mul, mul_one] at h
  have hEq : ν = μ := le_antisymm hνμ hμν
  have hwμ : T w = μ • w := hν.trans (congrArg (fun a : ℝ => a • w) hEq)
  have hwspan : w ∈ Submodule.span ℝ {v} := by
    rw [← hsimple]
    exact Module.End.mem_eigenspace_iff.mpr hwμ
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwspan
  have hc_sq : c * c = 1 := by
    have h := hw
    rw [← hc] at h
    simpa only [map_smul, LinearMap.smul_apply, hv, smul_eq_mul, mul_one] using h
  rcases mul_self_eq_one_iff.mp hc_sq with hc_one | hc_neg
  · exact ⟨hEq, Or.inl (by simpa only [hc_one, one_smul] using hc.symm)⟩
  · exact ⟨hEq, Or.inr (by simpa only [hc_neg, neg_one_smul] using hc.symm)⟩

end LinearMap

end
