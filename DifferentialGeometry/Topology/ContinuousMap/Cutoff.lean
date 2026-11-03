module

public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

@[expose] public section

open Set

theorem exists_continuous_blend_eqOn_of_isClosed_subset
    {X F : Type*} [TopologicalSpace X] [NormalSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g h : C(X, F)) {A U : Set X} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ f : C(X, F), (∀ x ∈ A, f x = h x) ∧ (∀ x ∉ U, f x = g x) ∧
      (∀ x, h x = g x → f x = g x) ∧
      (∀ x, ‖f x - g x‖ ≤ ‖h x - g x‖) ∧
      (∀ S : Set F, Convex ℝ S → ∀ x, g x ∈ S → h x ∈ S → f x ∈ S) := by
  obtain ⟨χ, hχ0, hχ1, hχrange⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hA (disjoint_left.mpr (fun _ hx hxa => hx (hAU hxa)))
  let f : C(X, F) := ⟨fun x => g x + χ x • (h x - g x),
    g.continuous.add (χ.continuous.smul (h.continuous.sub g.continuous))⟩
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change g x + χ x • (h x - g x) = h x
    rw [hχ1 hx, Pi.one_apply, one_smul]
    abel
  · intro x hx
    change g x + χ x • (h x - g x) = g x
    rw [hχ0 hx, Pi.zero_apply, zero_smul, add_zero]
  · intro x hx
    simp only [f, ContinuousMap.coe_mk, hx, sub_self, smul_zero, add_zero]
  · intro x
    have hdiff : f x - g x = χ x • (h x - g x) := by
      simp only [f, ContinuousMap.coe_mk]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (hχrange x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχrange x).2
  · intro S hS x hg hh
    have hrepr : f x = (1 - χ x) • g x + χ x • h x := by
      simp only [f, ContinuousMap.coe_mk, sub_smul, one_smul, smul_sub]
      abel
    rw [hrepr]
    exact hS hg hh (sub_nonneg.mpr (hχrange x).2) (hχrange x).1 (sub_add_cancel 1 (χ x))
