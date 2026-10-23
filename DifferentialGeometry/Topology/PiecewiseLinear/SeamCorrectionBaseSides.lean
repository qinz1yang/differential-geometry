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
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorph

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem inter_initial_arcs_of_common_ends
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ ε : ℝ → E} {A B : Set E}
    (hδ : IsPLHomeomorphOn δ (Icc 0 1) A) (hε : IsPLHomeomorphOn ε (Icc 0 1) B)
    (hεzero : ε 0 = δ 0) (hεone : ε 1 = δ 1) (hAB : A ∩ B = {δ 0, δ 1}) :
    (ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4)) ∩ A =
      δ '' Icc (0 : ℝ) (1 / 4) ∧
    (ε '' Icc (0 : ℝ) (1 / 4) ∪ δ '' Icc (0 : ℝ) (1 / 4)) ∩ B =
      ε '' Icc (0 : ℝ) (1 / 4) ∧
    Disjoint (δ '' Icc (1 / 2 : ℝ) (3 / 4)) B := by
  have hs : Icc (0 : ℝ) (1 / 4) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hz : (0 : ℝ) ∈ Icc 0 (1 / 4) := by norm_num
  have ho : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hzI : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hδs := (image_mono hs).trans hδ.image_eq.subset
  have hεs := (image_mono hs).trans hε.image_eq.subset
  refine ⟨Subset.antisymm ?_ (fun x hx => ⟨Or.inr hx, hδs hx⟩),
    Subset.antisymm ?_ (fun x hx => ⟨Or.inl hx, hεs hx⟩), ?_⟩
  · rintro x ⟨hx | hx, hxA⟩
    · have he := hAB.subset ⟨hxA, hεs hx⟩
      rcases he with he | he
      · exact he.symm ▸ mem_image_of_mem δ hz
      · obtain ⟨t, ht, htε⟩ := hx
        have hti := hε.bijOn.injOn (hs ht) ho (htε.trans (he.trans hεone.symm))
        linarith [ht.2]
    · exact hx
  · rintro x ⟨hx | hx, hxB⟩
    · exact hx
    · have he := hAB.subset ⟨hδs hx, hxB⟩
      rcases he with he | he
      · exact (he.trans hεzero.symm).symm ▸ mem_image_of_mem ε hz
      · obtain ⟨t, ht, htδ⟩ := hx
        have hti := hδ.bijOn.injOn (hs ht) ho (htδ.trans he)
        linarith [ht.2]
  · apply disjoint_left.mpr
    rintro x ⟨t, ht, rfl⟩ hxB
    have htI : t ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith [ht.1, ht.2]
    have he := hAB.subset ⟨hδ.bijOn.mapsTo htI, hxB⟩
    rcases he with he | he
    · have hti := hδ.bijOn.injOn htI hzI he
      linarith [ht.1]
    · have hti := hδ.bijOn.injOn htI ho he
      linarith [ht.2]

end DifferentialGeometry.Topology.PiecewiseLinear
