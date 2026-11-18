module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Basic
public import DifferentialGeometry.Topology.Combinatorics.FiberEnumeration

@[expose] public section

open Filter Topology

namespace DifferentialGeometry

theorem exists_strictMono_subseq_forall_tendsto
    {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {s : ι → ℕ → X}
    (h : ∀ t (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (σ : ℕ → ℕ), StrictMono σ ∧ ∃ a, Filter.Tendsto (fun n => s t (ψ (σ n))) atTop (𝓝 a)) :
    ∃ (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ t, ∃ a, Filter.Tendsto (fun n => s t (ψ n)) atTop (𝓝 a) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmain : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ t ∈ (Finset.univ : Finset ι), ∃ a, Filter.Tendsto (fun n => s t (ψ n)) atTop (𝓝 a) := by
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty =>
        refine ⟨id, strictMono_id, ?_⟩
        intro t ht
        exact absurd ht (Finset.notMem_empty t)
    | insert t T ht_notin ih =>
        rcases ih with ⟨ψ₀, hψ₀, hP₀⟩
        rcases h t ψ₀ hψ₀ with ⟨σ, hσ, a, ha⟩
        refine ⟨ψ₀ ∘ σ, hψ₀.comp hσ, ?_⟩
        intro t' ht'
        rcases Finset.mem_insert.mp ht' with rfl | ht'_T
        · exact ⟨a, ha⟩
        · rcases hP₀ t' ht'_T with ⟨a', ha'⟩
          exact ⟨a', ha'.comp hσ.tendsto_atTop⟩
  rcases hmain with ⟨ψ, hψ, hP⟩
  exact ⟨ψ, hψ, fun t => hP t (Finset.mem_univ t)⟩

namespace Topology

theorem exists_strictMono_forall_or_forall_not (P : ℕ → Prop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ((∀ k, P (φ k)) ∨ ∀ k, ¬ P (φ k)) := by
  classical
  obtain ⟨i, φ, hφ, hlabel, -⟩ :=
    (Set.toFinite (Set.range (fun k => decide (P k)))).exists_strictMono_enumeration_fiber
  cases i
  · exact ⟨φ, hφ, Or.inr fun k => of_decide_eq_false (hlabel k)⟩
  · exact ⟨φ, hφ, Or.inl fun k => of_decide_eq_true (hlabel k)⟩

end Topology

end DifferentialGeometry
