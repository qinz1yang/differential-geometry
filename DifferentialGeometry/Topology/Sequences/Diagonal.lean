module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Sequences

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_strictMono_forall_of_forall_subseq {ι : Type*} (T : Finset ι)
    {P : ι → (ℕ → ℕ) → Prop}
    (hsub : ∀ i ∈ T, ∀ (φ σ : ℕ → ℕ), StrictMono σ → P i φ → P i (φ ∘ σ))
    (hext : ∀ i ∈ T, ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ P i (φ ∘ σ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ T, P i φ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
      exact ⟨id, strictMono_id, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a T ha ih =>
      obtain ⟨φ, hφ, hP⟩ := ih
        (fun i hi => hsub i (Finset.mem_insert_of_mem hi))
        (fun i hi => hext i (Finset.mem_insert_of_mem hi))
      obtain ⟨σ, hσ, hPσ⟩ := hext a (Finset.mem_insert_self a T) φ hφ
      refine ⟨φ ∘ σ, hφ.comp hσ, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiT
      · exact hPσ
      · exact hsub i (Finset.mem_insert_of_mem hiT) φ σ hσ (hP i hiT)

theorem exists_strictMono_forall_tendsto_of_forall_seqCompactSpace
    {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, SeqCompactSpace (Y i)]
    (F : ℕ → X) (f : ∀ i, X → Y i) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, ∃ y : Y i,
      Tendsto (fun n => f i (F (ψ n))) atTop (𝓝 y) := by
  classical
  let T : Finset ι := (Set.finite_univ : (Set.univ : Set ι).Finite).toFinset
  have hT : ∀ i, i ∈ T := by
    intro i
    simp [T]
  let P : ι → (ℕ → ℕ) → Prop := fun i φ =>
    ∃ y : Y i, Tendsto (fun n => f i (F (φ n))) atTop (𝓝 y)
  have hsub : ∀ i ∈ T, ∀ (φ σ : ℕ → ℕ),
      StrictMono σ → P i φ → P i (φ ∘ σ) := by
    intro i _ φ σ hσ hP
    obtain ⟨y, hy⟩ := hP
    exact ⟨y, hy.comp hσ.tendsto_atTop⟩
  have hext : ∀ i ∈ T, ∀ (φ : ℕ → ℕ), StrictMono φ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ P i (φ ∘ σ) := by
    intro i _ φ _
    obtain ⟨y, σ, hσ, hy⟩ :=
      SeqCompactSpace.tendsto_subseq (fun n => f i (F (φ n)))
    exact ⟨σ, hσ, y, hy⟩
  obtain ⟨ψ, hψ, hP⟩ := exists_strictMono_forall_of_forall_subseq T hsub hext
  exact ⟨ψ, hψ, fun i => hP i (hT i)⟩

end DifferentialGeometry.Topology
