module

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.LocallyFinite

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function

namespace DifferentialGeometry.Topology

theorem exists_unique_continuousMap_of_finite_closed_cover
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} [Finite ι] {s : ι → Set X}
    (hclosed : ∀ i, IsClosed (s i)) (hcover : ⋃ i, s i = univ)
    (f : ∀ i, C(s i, Y))
    (hcompat : ∀ (i j : ι) (x : X) (hi : x ∈ s i) (hj : x ∈ s j),
      f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∃! F : C(X, Y), ∀ (i : ι) (x : s i), F x = f i x := by
  classical
  let F : X → Y := Set.liftCover s (fun i => (f i : s i → Y)) hcompat hcover
  have hF : ∀ (i : ι) (x : s i), F x = f i x := by
    intro i x
    exact Set.liftCover_coe x
  have hcont : Continuous F := by
    refine LocallyFinite.continuous (locallyFinite_of_finite s) hcover hclosed ?_
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    exact (map_continuous (f i)).congr (fun x => (hF i x).symm)
  refine ⟨⟨F, hcont⟩, hF, ?_⟩
  rintro ⟨G, hG⟩ hGf
  apply ContinuousMap.ext
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
  exact (hGf i ⟨x, hi⟩).trans (hF i ⟨x, hi⟩).symm

end DifferentialGeometry.Topology
