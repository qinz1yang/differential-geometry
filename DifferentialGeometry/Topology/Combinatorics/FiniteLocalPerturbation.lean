module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology.Combinatorics

theorem exists_finite_local_perturbation
    {A ι : Type*} [Finite ι] (C : A → A → ℝ → Prop) (P : A → Prop) (T : ι → A → Prop)
    (c : A) (hc : P c) {R : ℝ} (hR : 0 < R)
    (hrefl : ∀ ε, 0 < ε → C c c ε)
    (htriangle : ∀ {f g h ε δ}, C g f ε → C f h δ → C g h (ε + δ))
    (hmono : ∀ {f g ε δ}, ε ≤ δ → C f g ε → C f g δ)
    (hstep : ∀ f, P f → C f c R → ∀ t : Finset ι, (∀ i ∈ t, T i f) →
      ∀ i δ, 0 < δ → ∃ g, P g ∧ C g f δ ∧ T i g ∧ ∀ j ∈ t, T j g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, P g ∧ C g c ε ∧ ∀ i, T i g := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hbounded : ∀ s : Finset ι, ∀ ε, 0 < ε → ε ≤ R →
      ∃ g, P g ∧ C g c ε ∧ ∀ i ∈ s, T i g := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro ε hε _
        exact ⟨c, hc, hrefl ε hε, by simp⟩
    | @insert i s hi ih =>
        intro ε hε hεR
        have hhalf : 0 < ε / 2 := by positivity
        have hhalfR : ε / 2 ≤ R := by linarith
        obtain ⟨f, hf, hfC, hfT⟩ := ih (ε / 2) hhalf hhalfR
        obtain ⟨g, hg, hgC, hgi, hgT⟩ := hstep f hf (hmono hhalfR hfC) s hfT i
          (ε / 2) hhalf
        exact ⟨g, hg, by simpa using htriangle hgC hfC, by
          intro j hj
          simp only [Finset.mem_insert] at hj
          rcases hj with rfl | hj
          · exact hgi
          · exact hgT j hj⟩
  obtain ⟨g, hg, hgC, hgT⟩ := hbounded Finset.univ (min ε R) (lt_min hε hR)
    (min_le_right _ _)
  exact ⟨g, hg, hmono (min_le_left _ _) hgC, fun i => hgT i (Finset.mem_univ i)⟩

end DifferentialGeometry.Topology.Combinatorics
