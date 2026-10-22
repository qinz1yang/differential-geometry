import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Basic.Real.Sign
import Mathlib.CategoryTheory.Adhesive.Basic
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Nat.Nth
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Subpath
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

set_option autoImplicit false
open Set Topology
namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.Topology

theorem connectedComponentIn_range_family_LTP4 {E : Type*} [TopologicalSpace E] [T2Space E]
    {ι : Type} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    (g : ι × Torus → E) (hg : Continuous g) (hinj : Function.Injective g) (j : ι) (z₀ : Torus) :
    connectedComponentIn (range g) (g (j, z₀)) = range (fun z : Torus => g (j, z)) := by
  have hcj : Continuous fun z : Torus => g (j, z) := hg.comp (continuous_const.prodMk continuous_id)
  have hT : IsConnected (range fun z : Torus => g (j, z)) := isConnected_range hcj
  have hAc : IsCompact {p : ι × Torus | p.1 = j} :=
    (isClosed_discrete {j}).preimage continuous_fst |>.isCompact
  have hBc : IsCompact {p : ι × Torus | p.1 ≠ j} :=
    (isClosed_discrete {j}ᶜ).preimage continuous_fst |>.isCompact
  have hTeq : range (fun z : Torus => g (j, z)) = g '' {p | p.1 = j} := by
    ext y; constructor
    · rintro ⟨z, rfl⟩; exact ⟨(j, z), rfl, rfl⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, by rw [← hp]⟩
  have hTcl : IsClosed (range fun z : Torus => g (j, z)) := by
    rw [hTeq]; exact (hAc.image hg).isClosed
  have hUcl : IsClosed (g '' {p | p.1 ≠ j}) := (hBc.image hg).isClosed
  have hdisj : Disjoint (range fun z : Torus => g (j, z)) (g '' {p | p.1 ≠ j}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨p, hp, hpe⟩
    exact hp (by simpa using (congrArg Prod.fst (hinj hpe)))
  have hrange : range g = (range fun z : Torus => g (j, z)) ∪ g '' {p | p.1 ≠ j} := by
    ext y; constructor
    · rintro ⟨⟨i, z⟩, rfl⟩
      by_cases hi : i = j
      · subst hi; exact Or.inl ⟨z, rfl⟩
      · exact Or.inr ⟨(i, z), hi, rfl⟩
    · rintro (⟨z, rfl⟩ | ⟨p, -, rfl⟩) <;> exact mem_range_self _
  have hxT : g (j, z₀) ∈ range fun z : Torus => g (j, z) := ⟨z₀, rfl⟩
  apply Subset.antisymm
  · set C := connectedComponentIn (range g) (g (j, z₀))
    have hCpre : IsPreconnected C := isPreconnected_connectedComponentIn
    have hCsub : C ⊆ range g := connectedComponentIn_subset _ _
    have hx : g (j, z₀) ∈ C := mem_connectedComponentIn (mem_range_self _)
    intro y hy
    by_contra hyT
    have hyU : y ∈ g '' {p | p.1 ≠ j} := by
      rcases hrange ▸ hCsub hy with h | h
      · exact absurd h hyT
      · exact h
    obtain ⟨w, hw⟩ := isPreconnected_closed_iff.mp hCpre _ _ hTcl hUcl
      (hCsub.trans hrange.subset) ⟨_, hx, hxT⟩ ⟨y, hy, hyU⟩
    exact Set.disjoint_left.mp hdisj hw.2.1 hw.2.2
  · exact hT.isPreconnected.subset_connectedComponentIn hxT (hrange ▸ subset_union_left)
end DifferentialGeometry.RicciFlow.LongTime
