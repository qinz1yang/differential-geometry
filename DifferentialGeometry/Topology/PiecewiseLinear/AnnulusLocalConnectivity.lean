import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Nat.Nth
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.PartitionOfUnity
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Subpath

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
