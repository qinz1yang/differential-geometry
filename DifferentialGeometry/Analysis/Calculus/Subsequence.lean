module

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Nat.Nth
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.BigOperators.WithTop
public import Mathlib.Topology.Sequences

@[expose] public section
section FiniteProductCompactness

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_strictMono_subsequence_tendsto_of_bounded_sum
    {ι : Type*} [Fintype ι] (f : ℕ → ι → ℝ) (lower upper : ι → ℝ) (ell : ℝ)
    (hbound : ∀ n i, f n i ∈ Set.Icc (lower i) (upper i))
    (hsum : Tendsto (fun n => ∑ i, f n i) atTop (𝓝 ell)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ values : ι → ℝ,
      (∀ i, Tendsto (fun n => f (φ n) i) atTop (𝓝 (values i))) ∧
      ∑ i, values i = ell := by
  have hmem (n : ℕ) : f n ∈ Set.Icc lower upper :=
    ⟨fun i => (hbound n i).1, fun i => (hbound n i).2⟩
  obtain ⟨values, _, φ, hφ, hconv⟩ := isCompact_Icc.tendsto_subseq hmem
  have hpoint (i : ι) : Tendsto (fun n => f (φ n) i) atTop (𝓝 (values i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hconv
  have htotal : Tendsto (fun n => ∑ i, f (φ n) i) atTop (𝓝 (∑ i, values i)) :=
    tendsto_finsetSum _ (fun i _ => hpoint i)
  exact ⟨φ, hφ, values, hpoint,
    tendsto_nhds_unique htotal (hsum.comp hφ.tendsto_atTop)⟩

end DifferentialGeometry.Analysis
end
end FiniteProductCompactness

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_strict_mono_forall_of_finite_disjunction
    {k : ℕ} {P : Fin k → ℕ → Prop} (h : ∀ n, ∃ i, P i n) :
    ∃ i, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ n, P i (ψ n) := by
  by_cases hinf : ∃ i, (Set.ofPred (P i)).Infinite
  · obtain ⟨i, hi⟩ := hinf
    exact ⟨i, Nat.nth (P i), Nat.nth_strictMono hi,
      fun n => Nat.nth_mem_of_infinite hi n⟩
  · have hfin : ∀ i, (Set.ofPred (P i)).Finite :=
      fun i => Set.not_infinite.mp fun hi => hinf ⟨i, hi⟩
    have hunion : (⋃ i : Fin k, Set.ofPred (P i)) = (Set.univ : Set ℕ) := by
      ext n
      simp only [mem_iUnion, mem_ofPred, mem_univ, iff_true]
      exact h n
    have hall : (⋃ i : Fin k, Set.ofPred (P i)).Finite := Set.finite_iUnion hfin
    rw [hunion] at hall
    exact absurd hall Set.infinite_univ

theorem exists_strictMono_forall_or {P Q : ℕ → Prop} (h : ∀ n, P n ∨ Q n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∀ m, P (ψ m)) ∨ ∀ m, Q (ψ m)) := by
  let R : Fin 2 → ℕ → Prop := fun i => match i.val with | 0 => P | _ => Q
  have hR : ∀ n, ∃ i, R i n := by
    intro n
    rcases h n with hn | hn
    · exact ⟨0, by simpa [R] using hn⟩
    · exact ⟨1, by simpa [R] using hn⟩
  obtain ⟨i, ψ, hψ, hi⟩ := exists_strict_mono_forall_of_finite_disjunction hR
  fin_cases i
  · exact ⟨ψ, hψ, Or.inl fun m => by simpa [R] using hi m⟩
  · exact ⟨ψ, hψ, Or.inr fun m => by simpa [R] using hi m⟩

end DifferentialGeometry.Analysis.Calculus
