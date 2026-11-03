module

public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.PartitionOfUnity
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Subpath

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem Homeomorph.mapsTo_inter_interior_of_push_frontier {M : Type*}
    [TopologicalSpace M] (ψ : M ≃ₜ M) {T B : Set M}
    (hmap : MapsTo ψ T T) (hpush : MapsTo ψ (frontier T ∩ B) (interior T)) :
    MapsTo ψ (T ∩ B) (interior T) := by
  intro x hx
  by_cases hxi : x ∈ interior T
  · have hi : ψ '' interior T ⊆ interior T := by
      rw [ψ.image_interior]
      exact interior_mono hmap.image_subset
    exact hi ⟨x, hxi, rfl⟩
  · exact hpush ⟨⟨subset_closure hx.1, hxi⟩, hx.2⟩

theorem Homeomorph.exists_component_containing_outside_new_region {M : Type*}
    [TopologicalSpace M] (ψ : M ≃ₜ M) {S T T' : Set M}
    (hcomponent : ∃ y₀ ∈ S, ∀ z ∈ S, z ∉ T → z ∈ connectedComponentIn S y₀)
    (hmap : MapsTo ψ (T ∩ S) T') :
    ∃ y₀ ∈ ψ '' S, ∀ z ∈ ψ '' S, z ∉ T' →
      z ∈ connectedComponentIn (ψ '' S) y₀ := by
  obtain ⟨y₀, hy₀, hc⟩ := hcomponent
  refine ⟨ψ y₀, ⟨y₀, hy₀, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ hn
  rw [← ψ.image_connectedComponentIn hy₀]
  exact ⟨z, hc z hz (fun hzT => hn (hmap ⟨hzT, hz⟩)), rfl⟩

theorem Homeomorph.closure_components_image_subset {M : Type*}
    [TopologicalSpace M] (ψ : M ≃ₜ M) {S B T T' : Set M}
    (hSB : S ⊆ B) (hB : IsClosed B) {a : M} (ha : a ∈ S)
    (htrap : ∀ y ∈ S, y ∉ connectedComponentIn S a →
      closure (connectedComponentIn S y) ⊆ T)
    (hmap : MapsTo ψ (T ∩ B) T') :
    ∀ y ∈ ψ '' S, y ∉ connectedComponentIn (ψ '' S) (ψ a) →
      closure (connectedComponentIn (ψ '' S) y) ⊆ T' := by
  rintro _ ⟨y, hy, rfl⟩ hne
  have hyne : y ∉ connectedComponentIn S a := by
    intro hya
    apply hne
    rw [← ψ.image_connectedComponentIn ha]
    exact ⟨y, hya, rfl⟩
  rw [← ψ.image_connectedComponentIn hy, ← ψ.image_closure]
  rintro _ ⟨z, hz, rfl⟩
  exact hmap ⟨htrap y hy hyne hz,
    closure_minimal ((connectedComponentIn_subset S y).trans hSB) hB hz⟩

theorem Homeomorph.exists_piercing_components_interior_trapped {M : Type*}
    [TopologicalSpace M] (ψ : M ≃ₜ M) {A B T : Set M}
    (hA : ψ '' A = A) (hB : IsClosed B)
    (hmap : MapsTo ψ T T) (hpush : MapsTo ψ (frontier T ∩ B) (interior T))
    {a b : M} (ha : a ∈ B ∩ A) (hb : b ∈ B \ A)
    (hin : ∀ y ∈ B ∩ A, y ∉ connectedComponentIn (B ∩ A) a →
      closure (connectedComponentIn (B ∩ A) y) ⊆ T)
    (hout : ∀ y ∈ B \ A, y ∉ connectedComponentIn (B \ A) b →
      closure (connectedComponentIn (B \ A) y) ⊆ T) :
    ∃ a' ∈ ψ '' B ∩ A, ∃ b' ∈ ψ '' B \ A,
      (∀ y ∈ ψ '' B ∩ A, y ∉ connectedComponentIn (ψ '' B ∩ A) a' →
        closure (connectedComponentIn (ψ '' B ∩ A) y) ⊆ interior T) ∧
      ∀ y ∈ ψ '' B \ A, y ∉ connectedComponentIn (ψ '' B \ A) b' →
        closure (connectedComponentIn (ψ '' B \ A) y) ⊆ interior T := by
  have hpush' := Homeomorph.mapsTo_inter_interior_of_push_frontier ψ hmap hpush
  have hin' := Homeomorph.closure_components_image_subset ψ inter_subset_left hB ha hin hpush'
  have hout' := Homeomorph.closure_components_image_subset ψ sdiff_subset hB hb hout hpush'
  have ha' : ψ a ∈ ψ '' (B ∩ A) := ⟨a, ha, rfl⟩
  have hb' : ψ b ∈ ψ '' (B \ A) := ⟨b, hb, rfl⟩
  rw [image_inter ψ.injective, hA] at ha' hin'
  rw [image_sdiff ψ.injective, hA] at hb' hout'
  exact ⟨ψ a, ha', ψ b, hb', hin', hout'⟩

end DifferentialGeometry.Topology.PiecewiseLinear
