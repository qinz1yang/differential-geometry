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
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.LinearAlgebra.FreeModule.PID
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

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_open_connected_inter_of_locallyConnectedSpace {M : Type*}
    [TopologicalSpace M] {B O : Set M} [LocallyConnectedSpace B]
    (hO : IsOpen O) {x : M} (hxB : x ∈ B) (hxO : x ∈ O) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ IsConnected (B ∩ V) := by
  let x' : B := ⟨x, hxB⟩
  have hpre : (Subtype.val : B → M) ⁻¹' O ∈ 𝓝 x' :=
    (hO.preimage continuous_subtype_val).mem_nhds hxO
  obtain ⟨W, hWO, hW, hxW, hWconn⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x' _ hpre
  obtain ⟨V, hV, hVW⟩ := isOpen_induced_iff.mp hW
  have hxV : x ∈ V := show x' ∈ (Subtype.val : B → M) ⁻¹' V from hVW.symm ▸ hxW
  have himage : (Subtype.val : B → M) '' W = B ∩ (V ∩ O) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzV : z ∈ (Subtype.val : B → M) ⁻¹' V := hVW.symm ▸ hz
      exact ⟨z.2, hzV, hWO hz⟩
    · rintro ⟨hyB, hyV, -⟩
      exact ⟨⟨y, hyB⟩, hVW ▸ hyV, rfl⟩
  refine ⟨V ∩ O, hV.inter hO, ⟨hxV, hxO⟩, inter_subset_right, ?_⟩
  rw [← himage]
  exact hWconn.image Subtype.val continuous_subtype_val.continuousOn

end DifferentialGeometry.Topology.PiecewiseLinear
