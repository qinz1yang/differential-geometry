module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped Topology

namespace Metric

theorem exists_dense_isGδ_forall_of_dense_of_open_refinement
    {X : Type*} [MetricSpace X] [BaireSpace X]
    {P : ℝ → Set X} {U : ℕ → Set X} {u : ℕ → ℝ}
    (hu_pos : ∀ k, 0 < u k)
    (hu_cof : ∀ ε, 0 < ε → ∃ k, u k < ε)
    (hmono : ∀ {ε δ}, 0 < δ → δ < ε → P δ ⊆ P ε)
    (hUopen : ∀ k, IsOpen (U k))
    (hUdense : ∀ k, Dense (U k))
    (hUP : ∀ k, U k ⊆ P (u k)) :
    ∃ S : Set X, IsGδ S ∧ Dense S ∧
      ∀ q ∈ S, ∀ ε : ℝ, 0 < ε → q ∈ P ε := by
  refine ⟨⋂ k, U k, IsGδ.iInter_of_isOpen hUopen,
    dense_iInter_of_isOpen_nat hUopen hUdense, ?_⟩
  intro q hq ε hε
  obtain ⟨k, hk⟩ := hu_cof ε hε
  exact hmono (hu_pos k) hk (hUP k (mem_iInter.mp hq k))

theorem exists_dense_isGδ_forall_of_dense
    {X : Type*} [MetricSpace X] [BaireSpace X]
    {P : ℝ → Set X}
    (hmono : ∀ {ε δ}, 0 < δ → δ < ε → P δ ⊆ P ε)
    (hopen : ∀ ε, 0 < ε → IsOpen (P ε))
    (hdense : ∀ ε, 0 < ε → ∀ O : Set X, IsOpen O → O.Nonempty →
      ∃ q ∈ O, q ∈ P ε) :
    ∃ S : Set X, IsGδ S ∧ Dense S ∧
      ∀ q ∈ S, ∀ ε : ℝ, 0 < ε → q ∈ P ε := by
  let δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hδcof : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, δ k < ε :=
    fun ε hε => exists_nat_one_div_lt hε
  have hPdense : ∀ k : ℕ, Dense (P (δ k)) := by
    intro k
    exact dense_iff_inter_open.mpr (hdense (δ k) (hδ k))
  exact exists_dense_isGδ_forall_of_dense_of_open_refinement
    (P := P) (U := fun k => P (δ k)) (u := δ) hδ hδcof hmono
    (fun k => hopen (δ k) (hδ k)) hPdense (fun _ => subset_rfl)

end Metric
