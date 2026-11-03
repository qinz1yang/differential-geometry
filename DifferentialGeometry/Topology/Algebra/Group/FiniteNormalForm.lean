module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Notation

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.Algebra.Group

theorem finite_of_finite_generator_normalForms {G : Type*} [Group G] {S : Type*}
    (g : S → G) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hord : ∀ s, ∃ n : ℕ, 0 < n ∧ g s ^ n = 1)
    {ι : Type*} [Finite ι] (w : ι → List S) (h0 : ∃ i, w i = [])
    (hstep : ∀ i s, ∃ j, ((w i).map g).prod * g s = ((w j).map g).prod) : Finite G := by
  obtain ⟨i₀, hi₀⟩ := h0
  have hword : ∀ (v : List S) (i : ι), ∃ j,
      ((w i).map g).prod * (v.map g).prod = ((w j).map g).prod := by
    intro v
    induction v with
    | nil => intro i; exact ⟨i, mul_one _⟩
    | cons s v ih =>
      intro i
      obtain ⟨j, hj⟩ := hstep i s
      obtain ⟨k, hk⟩ := ih j
      refine ⟨k, ?_⟩
      rw [List.map_cons, List.prod_cons, ← mul_assoc, hj, hk]
  have hgenInv : ∀ s : S, ∃ v : List S, (g s)⁻¹ = (v.map g).prod := by
    intro s
    obtain ⟨n, hn, hpow⟩ := hord s
    refine ⟨List.replicate (n - 1) s, ?_⟩
    rw [List.map_replicate, List.prod_replicate, pow_sub (g s) (show 1 ≤ n by omega), hpow,
      pow_one, one_mul]
  have hsingle : ∀ s : S, ∃ j, g s = ((w j).map g).prod := by
    intro s
    obtain ⟨j, hj⟩ := hword [s] i₀
    exact ⟨j, by simpa [hi₀] using hj⟩
  have hinvWord : ∀ v : List S, ∃ j, ((v.map g).prod)⁻¹ = ((w j).map g).prod := by
    intro v
    induction v with
    | nil => exact ⟨i₀, by simp [hi₀]⟩
    | cons s v ih =>
      rw [List.map_cons, List.prod_cons, mul_inv_rev]
      obtain ⟨j, hj⟩ := ih
      obtain ⟨u, hu⟩ := hgenInv s
      rw [hj, hu]
      exact hword u j
  let N : Subgroup G :=
    { carrier := {x | ∃ i : ι, x = ((w i).map g).prod}
      one_mem' := ⟨i₀, by simp [hi₀]⟩
      mul_mem' := by
        rintro a b ⟨i, rfl⟩ ⟨j, rfl⟩
        exact hword (w j) i
      inv_mem' := by
        rintro a ⟨i, rfl⟩
        exact hinvWord (w i) }
  have hsub : Set.range g ⊆ N := by
    rintro _ ⟨s, rfl⟩
    exact hsingle s
  have htop : (⊤ : Subgroup G) ≤ N := by
    rw [← hgen]
    exact (Subgroup.closure_le N).mpr hsub
  have hN : N = ⊤ := le_antisymm le_top htop
  apply Finite.of_surjective (fun i => ((w i).map g).prod)
  intro x
  have hx : x ∈ N := by rw [hN]; exact Subgroup.mem_top x
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, hi.symm⟩

end DifferentialGeometry.Topology.Algebra.Group
