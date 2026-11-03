module

public import Mathlib.Topology.Piecewise

@[expose] public section

open Set

theorem exists_continuous_eqOn_of_eqOn_frontier
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (hA : IsClosed A) (g : C(X, Y)) (f : C(A, Y))
    (h : ∀ x : A, (x : X) ∈ frontier A → f x = g x) :
    ∃ G : C(X, Y), (∀ x : A, G x = f x) ∧ (∀ x ∉ interior A, G x = g x) := by
  classical
  let G : X → Y := fun x => if hx : x ∈ A then f ⟨x, hx⟩ else g x
  have hGeq (x : A) : G x = f x := dite_eq_left x.2
  have hGOn : ContinuousOn G A := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact f.continuous.congr (fun x => (hGeq x).symm)
  have hGout (x : X) (hx : x ∉ interior A) : G x = g x := by
    by_cases hxA : x ∈ A
    · exact (hGeq ⟨x, hxA⟩).trans (h ⟨x, hxA⟩ ⟨subset_closure hxA, hx⟩)
    · exact dite_eq_right hxA
  have hcont : Continuous (A.piecewise G g) := continuous_piecewise
    (fun x hx => hGout x hx.2) (by simpa only [hA.closure_eq] using hGOn)
    g.continuous.continuousOn
  have heq : A.piecewise G g = G := by
    funext x
    by_cases hx : x ∈ A
    · exact piecewise_eq_of_mem _ _ _ hx
    · rw [piecewise_eq_of_notMem _ _ _ hx, hGout x (fun hi => hx (interior_subset hi))]
  exact ⟨⟨G, heq ▸ hcont⟩, hGeq, hGout⟩
