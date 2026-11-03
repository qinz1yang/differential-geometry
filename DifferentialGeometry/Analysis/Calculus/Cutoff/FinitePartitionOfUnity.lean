module

public import Mathlib.Geometry.Manifold.BumpFunction

@[expose] public section

noncomputable section
open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem exists_finset_smoothBump_sum_eq_one_near
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
    {s : Finset M} (U : M → Set M) (hU : ∀ p ∈ s, U p ∈ 𝓝 p) :
    ∃ chi : (p : s) → SmoothBumpFunction I (p : M),
      (∀ p, tsupport (chi p) ⊆ U p) ∧
      ∀ q ∈ s, (fun x : M => 1 - ∑ p : s, (chi p : M → ℝ) x) =ᶠ[𝓝 q] 0 := by
  classical
  have hnhds : ∀ p : s, U p ∩ (((s : Set M) \ {(p : M)})ᶜ) ∈ 𝓝 (p : M) := by
    intro p
    apply inter_mem (hU p p.property)
    exact (s.finite_toSet.sdiff (t := {(p : M)})).isClosed.isOpen_compl.mem_nhds
      (fun hp => hp.2 rfl)
  have hbump : ∀ p : s, ∃ χ : SmoothBumpFunction I (p : M),
      tsupport (χ : M → ℝ) ⊆ U p ∩ (((s : Set M) \ {(p : M)})ᶜ) := by
    intro p
    obtain ⟨χ, _, hχ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := I) (p : M)).mem_iff.mp
        (hnhds p)
    exact ⟨χ, hχ⟩
  choose χ hχ using hbump
  refine ⟨χ, fun p => (hχ p).trans inter_subset_left, ?_⟩
  intro q hq
  let q' : s := ⟨q, hq⟩
  have hnear : ∀ p : s,
      ∀ᶠ x in 𝓝 q, (χ p : M → ℝ) x = if p = q' then 1 else 0 := by
    intro p
    by_cases hp : p = q'
    · subst p
      filter_upwards [(χ q').eventuallyEq_one] with x hx
      simpa only [ite_eq_left, Pi.one_apply] using hx
    · have hqNotSupport : q ∉ tsupport (χ p : M → ℝ) := by
        intro hqSupport
        have hqAvoid := (hχ p hqSupport).2
        apply hqAvoid
        refine ⟨hq, ?_⟩
        intro hqp
        apply hp
        apply Subtype.ext
        simpa only [q'] using hqp.symm
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hqNotSupport] with x hx
      simpa only [hp, ite_false, Pi.zero_apply] using hx
  have hall : ∀ᶠ x in 𝓝 q, ∀ p ∈ (Finset.univ : Finset s),
      (χ p : M → ℝ) x = if p = q' then 1 else 0 :=
    (eventually_all_finset (Finset.univ : Finset s)).2
      (fun p _ => hnear p)
  filter_upwards [hall] with x hx
  have hsum : (∑ p : s, (χ p : M → ℝ) x) =
      ∑ p : s, if p = q' then 1 else 0 :=
    Finset.sum_congr rfl fun p hp => hx p hp
  rw [hsum]
  simp

end DifferentialGeometry.Analysis
