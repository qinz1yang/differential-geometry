module

public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

set_option autoImplicit false

namespace Metric

theorem exists_isometryEquiv_of_surjective_dist_eq
    {A X Z : Type*} [MetricSpace X] [MetricSpace Z]
    (f : A → X) (g : A → Z) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ a b, dist (f a) (f b) = dist (g a) (g b)) :
    ∃ e : X ≃ᵢ Z, ∀ a, e (f a) = g a := by
  classical
  let F : X → Z := fun x => g (hf x).choose
  have hF : Isometry F := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (g (hf x).choose) (g (hf y).choose) = dist x y
    rw [← h, (hf x).choose_spec, (hf y).choose_spec]
  have hFa : ∀ a, F (f a) = g a := by
    intro a
    apply dist_eq_zero.mp
    change dist (g (hf (f a)).choose) (g a) = 0
    rw [← h, (hf (f a)).choose_spec, dist_self]
  have hsur : Function.Surjective F := by
    intro z
    obtain ⟨a, rfl⟩ := hg z
    exact ⟨f a, hFa a⟩
  exact ⟨⟨Equiv.ofBijective F ⟨hF.injective, hsur⟩, hF⟩, hFa⟩

end Metric
