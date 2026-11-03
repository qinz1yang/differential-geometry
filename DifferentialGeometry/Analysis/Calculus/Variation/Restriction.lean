module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Calculus.Variation

open Filter Set
open scoped Topology

theorem isLocalMinOn_of_isMinOn_additiveAction
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*}
    (F : (j : ι) → α j → ℝ)
    (A : ((j : ι) → α j) → ℝ)
    (u : (j : ι) → α j) (i : ι) [TopologicalSpace (α i)] (s : Set (α i))
    (C1 : Set ((j : ι) → α j))
    (hadd : ∀ v : (j : ι) → α j, A v = ∑ j, F j (v j))
    (hmin : ∀ v ∈ C1, A u ≤ A v)
    (hdense : ∀ᶠ v in 𝓝[s] (u i), ∃ z : ℕ → ((j : ι) → α j),
      (∀ n, z n ∈ C1) ∧
        Tendsto (fun n => A (z n)) atTop (nhds (A (Function.update u i v)))) :
    IsLocalMinOn (F i) s (u i) := by
  rw [IsLocalMinOn, IsMinFilter]
  filter_upwards [hdense, self_mem_nhdsWithin] with v hvden _
  obtain ⟨z, hzC1, hztend⟩ := hvden
  have hle : A u ≤ A (Function.update u i v) :=
    ge_of_tendsto' hztend (fun n => hmin (z n) (hzC1 n))
  have hrest : ∑ j ∈ Finset.univ.erase i, F j (Function.update u i v j) =
      ∑ j ∈ Finset.univ.erase i, F j (u j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    rw [Function.update_of_ne hji]
  apply (add_le_add_iff_left (∑ j ∈ Finset.univ.erase i, F j (u j))).mp
  calc
    (∑ j ∈ Finset.univ.erase i, F j (u j)) + F i (u i) = ∑ j, F j (u j) :=
      Finset.sum_erase_add _ _ (Finset.mem_univ i)
    _ = A u := (hadd u).symm
    _ ≤ A (Function.update u i v) := hle
    _ = ∑ j, F j (Function.update u i v j) := hadd _
    _ = (∑ j ∈ Finset.univ.erase i, F j (u j)) + F i v := by
      rw [← hrest, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]

end DifferentialGeometry.Analysis.Calculus.Variation

end
