module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology BigOperators

namespace DifferentialGeometry.Analysis.Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isCompact_convexHull_of_isCompact {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  set N := Module.finrank ℝ E + 1 with hN
  let simp_ : (m : ℕ) → Set (Fin m → ℝ) := fun m =>
    Set.univ.pi (fun _ => Ici (0 : ℝ)) ∩ {w | ∑ i, w i = 1}
  have hsimp : ∀ m, IsCompact (simp_ m) := by
    intro m
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ((isClosed_set_pi fun _ _ => isClosed_Ici).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)) ?_
    intro w hw i _
    have h0 : ∀ j, 0 ≤ w j := fun j => hw.1 j (mem_univ j)
    refine ⟨h0 i, ?_⟩
    have h1 : ∑ j, w j = 1 := hw.2
    rw [← h1]
    exact Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  let img : ℕ → Set E := fun m =>
    (fun p : (Fin m → ℝ) × (Fin m → E) => ∑ i, p.1 i • p.2 i) ''
      (simp_ m ×ˢ Set.univ.pi (fun _ => K))
  have himg : ∀ m, IsCompact (img m) := fun m =>
    ((hsimp m).prod (isCompact_univ_pi fun _ => hK)).image
      (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))
  have heq : convexHull ℝ K = ⋃ m ∈ Finset.range (N + 1), img m := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hzK, hind, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      set m := Fintype.card ι with hm
      have hmN : m ≤ N := by
        have h1 := AffineIndependent.card_le_finrank_succ hind
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
          Submodule.finrank_le _
        omega
      let e := Fintype.equivFin ι
      refine mem_iUnion₂.2 ⟨m, Finset.mem_range.2 (by omega), ?_⟩
      refine ⟨(w ∘ e.symm, z ∘ e.symm), ⟨⟨fun j _ => mem_Ici.2 (hw _).le, ?_⟩,
        fun j _ => hzK ⟨_, rfl⟩⟩, ?_⟩
      · rw [← hw1]
        exact Equiv.sum_comp e.symm w
      · rw [← hx]
        exact Equiv.sum_comp e.symm (fun i => w i • z i)
    · intro x hx
      obtain ⟨m, -, p, ⟨⟨hp0, hp1⟩, hpK⟩, rfl⟩ := mem_iUnion₂.1 hx
      exact mem_convexHull_of_exists_fintype p.1 p.2 (fun i => hp0 i (mem_univ i)) hp1
        (fun i => hpK i (mem_univ i)) rfl
  rw [heq]
  exact (Finset.range (N + 1)).isCompact_biUnion fun m _ => himg m

end DifferentialGeometry.Analysis.Convex
