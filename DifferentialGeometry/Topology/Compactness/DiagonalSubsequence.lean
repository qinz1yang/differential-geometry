module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Topology

theorem exists_finite_action_vector_limit
    {ι : Type*} [Fintype ι] (f : ℕ → ι → ℝ) (lower upper : ι → ℝ) (ell : ℝ)
    (hbound : ∀ n i, lower i ≤ f n i ∧ f n i ≤ upper i)
    (hsum : Tendsto (fun n => ∑ i, f n i) atTop (𝓝 ell)) :
    ∃ (phi : ℕ → ℕ) (values : ι → ℝ), StrictMono phi ∧
      (∀ i, Tendsto (fun n => f (phi n) i) atTop (𝓝 (values i))) ∧
      ∑ i, values i = ell := by
  have hmem (n : ℕ) : f n ∈ Icc lower upper :=
    ⟨fun i => (hbound n i).1, fun i => (hbound n i).2⟩
  obtain ⟨values, _, phi, hphi, hconv⟩ := isCompact_Icc.tendsto_subseq hmem
  have hpoint (i : ι) : Tendsto (fun n => f (phi n) i) atTop (𝓝 (values i)) :=
    (continuous_apply i).continuousAt.tendsto.comp hconv
  have htotal : Tendsto (fun n => ∑ i, f (phi n) i) atTop (𝓝 (∑ i, values i)) :=
    tendsto_finsetSum _ (fun i _ => hpoint i)
  exact ⟨phi, values, hphi, hpoint, tendsto_nhds_unique htotal (hsum.comp hphi.tendsto_atTop)⟩

theorem exists_finset_subsequence_limits
    {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (s : Finset ι) (f : (i : ι) → ℕ → X i) (R : (i : ι) → X i → Prop)
    (h : ∀ i ∈ s, ∀ phi : ℕ → ℕ, StrictMono phi →
      ∃ (psi : ℕ → ℕ) (x : X i), StrictMono psi ∧ R i x ∧
        Tendsto (f i ∘ phi ∘ psi) atTop (𝓝 x)) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∀ i ∈ s,
      ∃ x : X i, R i x ∧ Tendsto (f i ∘ phi) atTop (𝓝 x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨phi, hphi, hlim⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    obtain ⟨psi, x, hpsi, hx, hconv⟩ := h i (Finset.mem_insert_self _ _) phi hphi
    refine ⟨phi ∘ psi, hphi.comp hpsi, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨x, hx, hconv⟩
    · obtain ⟨y, hy, hconvj⟩ := hlim j hj
      exact ⟨y, hy, hconvj.comp hpsi.tendsto_atTop⟩

end DifferentialGeometry.Topology
