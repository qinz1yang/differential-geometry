module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Composition
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PartialDiffeomorph

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
  [ChartedSpace ThreeSpace P] [ChartedSpace ThreeSpace Q]

theorem partialDiffeomorph_injOn_of_subset_source_lift (F : PartialDiffeomorph ThreeModel ThreeModel P Q ∞)
    {s : Set P} (hs : s ⊆ F.source) : InjOn (F : P → Q) s := by
  intro x hx y hy hxy
  have h := congrArg F.invFun hxy
  rwa [F.left_inv' (hs hx), F.left_inv' (hs hy)] at h

theorem partialDiffeomorph_image_inter_of_subset_source_lift
    (F : PartialDiffeomorph ThreeModel ThreeModel P Q ∞) {s t : Set P} (hs : s ⊆ F.source) (ht : t ⊆ F.source) :
    F '' (s ∩ t) = F '' s ∩ F '' t :=
  Set.image_inter_on fun _x hx _y hy hxy =>
    partialDiffeomorph_injOn_of_subset_source_lift F (Set.union_subset hs ht)
      (Or.inr hx) (Or.inl hy) hxy

theorem partialDiffeomorph_image_interior_of_subset_source_lift
    (F : PartialDiffeomorph ThreeModel ThreeModel P Q ∞) {s : Set P} (hs : s ⊆ F.source) :
    F '' interior s = interior (F '' s) :=
  F.toOpenPartialHomeomorph.image_interior_of_subset_source hs

theorem partialDiffeomorph_image_frontier_of_subset_source_lift
    (F : PartialDiffeomorph ThreeModel ThreeModel P Q ∞) {s : Set P} (hs : s ⊆ F.source) (hsc : IsClosed s)
    (htc : IsClosed (F '' s)) :
    F '' frontier s = frontier (F '' s) :=
  F.toOpenPartialHomeomorph.image_frontier_of_subset_source hs hsc htc

theorem exists_partialDiffeomorph_of_injective {f : Q → P}
    (hf : IsLocalDiffeomorph ThreeModel ThreeModel ∞ f) (hinj : Function.Injective f) (x : Q) :
    ∃ e : PartialDiffeomorph ThreeModel ThreeModel Q P ∞, e.source = Set.univ ∧ (e : Q → P) = f := by
  obtain ⟨e, hs, -, hf'⟩ := IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (hf.isLocalDiffeomorphOn Set.univ) isOpen_univ ⟨x, trivial⟩ hinj.injOn
  exact ⟨e, hs, hf'⟩

end DifferentialGeometry.PartialDiffeomorph
