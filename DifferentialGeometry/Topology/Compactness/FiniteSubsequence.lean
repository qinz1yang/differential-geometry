module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_strictMono_forall_of_finset {ι : Type*} (s : Finset ι)
    (P : ι → (ℕ → ℕ) → Prop)
    (hsub : ∀ i ∈ s, ∀ φ ψ : ℕ → ℕ, P i φ → StrictMono ψ → P i (φ ∘ ψ))
    (hstep : ∀ i ∈ s, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s, P i φ := by
  classical
  induction s using Finset.induction with
  | empty =>
      exact ⟨id, strictMono_id, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨φ0, hφ0, hprev⟩ :=
        ih
          (fun i hi => hsub i (Finset.mem_insert_of_mem hi))
          (fun i hi => hstep i (Finset.mem_insert_of_mem hi))
      obtain ⟨ψ, hψ, hnew⟩ :=
        hstep a (Finset.mem_insert_self a s) φ0 hφ0
      refine ⟨φ0 ∘ ψ, hφ0.comp hψ, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hnew
      · exact hsub i (Finset.mem_insert_of_mem his) φ0 ψ (hprev i his) hψ

theorem exists_strictMono_forall_tendsto_of_finite {ι X : Type*} [Fintype ι]
    [TopologicalSpace X] {x : ι → ℕ → X} {a : ι → X}
    (h : ∀ i (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun k => x i (φ (ψ k))) atTop (𝓝 (a i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i ∈ (Finset.univ : Finset ι),
        Tendsto (fun k => x i (φ k)) atTop (𝓝 (a i)) := by
  let P : ι → (ℕ → ℕ) → Prop := fun i φ =>
    Tendsto (fun k => x i (φ k)) atTop (𝓝 (a i))
  have hsub : ∀ i ∈ (Finset.univ : Finset ι), ∀ φ ψ : ℕ → ℕ,
      P i φ → StrictMono ψ → P i (φ ∘ ψ) := by
    intro i _ φ ψ hφ hψ
    exact hφ.comp hψ.tendsto_atTop
  have hstep : ∀ i ∈ (Finset.univ : Finset ι), ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P i (φ ∘ ψ) := by
    intro i _ φ hφ
    simpa only [P, Function.comp_apply] using h i φ hφ
  exact exists_strictMono_forall_of_finset (Finset.univ : Finset ι) P hsub hstep

end DifferentialGeometry.Topology
