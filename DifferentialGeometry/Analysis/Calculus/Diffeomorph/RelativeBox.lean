module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Order.Compact

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

private def extendBoxById {P ι : Type*} (l u : ι → ℝ) (f : P × (ι → ℝ) → (ι → ℝ))
    (q : P × (ι → ℝ)) : (ι → ℝ) := by
  classical
  exact if q.2 ∈ Icc l u then f q else q.2

private theorem contDiffOn_extendBoxById
    {P ι : Type*} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {l u : ι → ℝ} {ε : ℝ} {f : P × (ι → ℝ) → (ι → ℝ)} {S : Set P} (hε : 0 < ε)
    (hf : ContDiffOn ℝ ∞ f (S ×ˢ Icc l u))
    (hfixed : ∀ p ∈ S, ∀ x ∈ Icc l u,
      (∃ i, x i ≤ l i + ε ∨ u i - ε ≤ x i) → f (p, x) = x) :
    ContDiffOn ℝ ∞ (extendBoxById l u f) (S ×ˢ univ) := by
  intro q hq
  by_cases hqint : ∀ i, l i < q.2 i ∧ q.2 i < u i
  · have hqbox : q.2 ∈ Icc l u :=
      ⟨fun i => (hqint i).1.le, fun i => (hqint i).2.le⟩
    have hmem : S ×ˢ Icc l u ∈ 𝓝[S ×ˢ univ] q := by
      rw [show q = (q.1, q.2) from rfl]
      exact nhdsWithin_prod self_mem_nhdsWithin
        (by simpa only [nhdsWithin_univ] using
          pi_Icc_mem_nhds (fun i => (hqint i).1) (fun i => (hqint i).2))
    apply ((hf q ⟨hq.1, hqbox⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [hmem] with r hr
    simp only [extendBoxById, ite_eq_left hr.2]
  · have hnot : ∃ i, q.2 i ≤ l i ∨ u i ≤ q.2 i := by
      by_contra h
      push Not at h
      exact hqint h
    obtain ⟨i, hi⟩ := hnot
    let U : Set (P × (ι → ℝ)) := {r | r.2 i < l i + ε ∨ u i - ε < r.2 i}
    have hcoord : Continuous fun r : P × (ι → ℝ) => r.2 i :=
      (continuous_apply i).comp continuous_snd
    have hU : IsOpen U :=
      (isOpen_lt hcoord continuous_const).union (isOpen_lt continuous_const hcoord)
    have hUq : q ∈ U := by
      rcases hi with hi | hi
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    apply contDiffWithinAt_snd.congr_of_eventuallyEq_of_mem _ hq
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hU.mem_nhds hUq)]
      with r hr hUr
    by_cases hrbox : r.2 ∈ Icc l u
    · simp only [extendBoxById, ite_eq_left hrbox]
      exact hfixed r.1 hr.1 r.2 hrbox ⟨i, hUr.imp le_of_lt le_of_lt⟩
    · simp only [extendBoxById, ite_eq_right hrbox]

theorem exists_diffeomorph_extension_of_box_family
    {ι P : Type*} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {l u : ι → ℝ} {ε : ℝ} (hε : 0 < ε)
    {S : Set P} {f g : P → (ι → ℝ) → (ι → ℝ)}
    (hf : ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => f q.1 q.2) (S ×ˢ Icc l u))
    (hg : ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => g q.1 q.2) (S ×ˢ Icc l u))
    (hfmap : ∀ p ∈ S, MapsTo (f p) (Icc l u) (Icc l u))
    (hgmap : ∀ p ∈ S, MapsTo (g p) (Icc l u) (Icc l u))
    (hleft : ∀ p ∈ S, ∀ x ∈ Icc l u, g p (f p x) = x)
    (hright : ∀ p ∈ S, ∀ x ∈ Icc l u, f p (g p x) = x)
    (hfixed : ∀ p ∈ S, ∀ x ∈ Icc l u,
      (∃ i, x i ≤ l i + ε ∨ u i - ε ≤ x i) → f p x = x ∧ g p x = x) :
    ∃ F G : P → (ι → ℝ) → (ι → ℝ),
      ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => F q.1 q.2) (S ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => G q.1 q.2) (S ×ˢ univ) ∧
      (∀ p ∈ S, (∀ x, G p (F p x) = x) ∧ (∀ x, F p (G p x) = x)) ∧
      (∀ p ∈ S, ∀ x ∈ Icc l u, F p x = f p x ∧ G p x = g p x) ∧
      (∀ p ∈ S, ∀ x, x ∉ Icc l u → F p x = x ∧ G p x = x) ∧
      (∀ p ∈ S, HasCompactSupport (fun x => F p x - x) ∧
        HasCompactSupport (fun x => G p x - x)) := by
  classical
  let F : P → (ι → ℝ) → (ι → ℝ) :=
    fun p x => extendBoxById l u (fun q => f q.1 q.2) (p, x)
  let G : P → (ι → ℝ) → (ι → ℝ) :=
    fun p x => extendBoxById l u (fun q => g q.1 q.2) (p, x)
  have hF : ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => F q.1 q.2) (S ×ˢ univ) :=
    contDiffOn_extendBoxById hε hf (fun p hp x hx he => (hfixed p hp x hx he).1)
  have hG : ContDiffOn ℝ ∞ (fun q : P × (ι → ℝ) => G q.1 q.2) (S ×ˢ univ) :=
    contDiffOn_extendBoxById hε hg (fun p hp x hx he => (hfixed p hp x hx he).2)
  have hGF (p : P) (hp : p ∈ S) : Function.LeftInverse (G p) (F p) := by
    intro x
    by_cases hx : x ∈ Icc l u
    · simp only [F, G, extendBoxById, ite_eq_left hx, ite_eq_left (hfmap p hp hx)]
      exact hleft p hp x hx
    · simp only [F, G, extendBoxById, ite_eq_right hx]
  have hFG (p : P) (hp : p ∈ S) : Function.RightInverse (G p) (F p) := by
    intro x
    by_cases hx : x ∈ Icc l u
    · simp only [F, G, extendBoxById, ite_eq_left hx, ite_eq_left (hgmap p hp hx)]
      exact hright p hp x hx
    · simp only [F, G, extendBoxById, ite_eq_right hx]
  refine ⟨F, G, hF, hG, fun p hp => ⟨hGF p hp, hFG p hp⟩, ?_, ?_, ?_⟩
  · intro p hp x hx
    constructor
    · simp only [F, extendBoxById]
      rw [ite_eq_left hx]
    · simp only [G, extendBoxById]
      rw [ite_eq_left hx]
  · intro p hp x hx
    constructor
    · simp only [F, extendBoxById]
      rw [ite_eq_right hx]
    · simp only [G, extendBoxById]
      rw [ite_eq_right hx]
  · intro p hp
    constructor
    · apply HasCompactSupport.intro (K := Icc l u) isCompact_Icc
      intro x hx
      simp only [F, extendBoxById, ite_eq_right hx, sub_self]
    · apply HasCompactSupport.intro (K := Icc l u) isCompact_Icc
      intro x hx
      simp only [G, extendBoxById, ite_eq_right hx, sub_self]

end DifferentialGeometry.Analysis
