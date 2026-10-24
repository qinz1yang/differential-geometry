import DifferentialGeometry.Topology.Manifold.ImmersionRange
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCap
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.CategoryTheory.Groupoid.Subgroupoid
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Interval
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.PushoutI
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Gluing
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.Sheaves.LocalPredicate
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.Dini

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian

universe u

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

private theorem interior_neckClosedSlab (δ R : ℝ) :
    interior {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R} =
      {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
  have hh := (neckBuffer δ).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_interior_eq_interior_preimage (continuous_subtype_val : Continuous
      (Subtype.val : neckBuffer δ → NeckCylinder)) (univ ×ˢ Icc (-R) R)
  rw [interior_prod_eq, interior_univ, interior_Icc] at hh
  have hleft : (Subtype.val : neckBuffer δ → NeckCylinder) ⁻¹' (univ ×ˢ Icc (-R) R) =
      {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Icc, mem_ofPred_eq]
  have hright : (Subtype.val : neckBuffer δ → NeckCylinder) ⁻¹' (univ ×ˢ Ioo (-R) R) =
      {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioo, mem_ofPred_eq]
  exact hleft ▸ hright ▸ hh.symm

omit [T2Space M] in
theorem NormalizedNeck.interior_image_closedSlab (N : NormalizedNeck g δ k) (R : ℝ) :
    interior (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R}) =
      N.chart '' {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
  have hopen : IsOpen (range N.chart) :=
    Manifold.isOpen_range_of_isSmoothEmbedding (by simp [ThreeSpace, Module.finrank_prod])
      N.chart_smooth
  have he : _root_.Topology.IsOpenEmbedding N.chart := ⟨N.chart_smooth.isEmbedding, hopen⟩
  have hh := he.isOpenMap.preimage_interior_eq_interior_preimage N.chart.continuous
    (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R})
  rw [Set.preimage_image_eq _ N.chart_smooth.isEmbedding.injective,
    interior_neckClosedSlab δ R] at hh
  rw [← hh, image_preimage_eq_of_subset]
  exact (interior_subset.trans (image_subset_range _ _))

omit [T2Space M] in
theorem NormalizedNeck.isConnected_interior_image_closedSlab
    (N : NormalizedNeck g δ k) {R : ℝ} (hR : 0 < R) (hfit : R < δ⁻¹ + 1) :
    IsConnected (interior (N.chart '' {z : neckBuffer δ | -R ≤ z.val.2 ∧ z.val.2 ≤ R})) := by
  let _ : ConnectedSpace (Sphere 2) := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) (by norm_num : (0 : ℝ) ≤ 1))
  have hslab : IsConnected (univ ×ˢ Ioo (-R) R : Set NeckCylinder) :=
    isConnected_univ.prod (isConnected_Ioo (by linarith))
  have hsub : (univ ×ˢ Ioo (-R) R : Set NeckCylinder) ⊆
      range (Subtype.val : neckBuffer δ → NeckCylinder) := by
    intro z hz
    refine ⟨⟨z, ?_⟩, rfl⟩
    constructor <;> linarith [hz.2.1, hz.2.2]
  have hc := hslab.preimage_of_isOpenMap Subtype.val_injective
    (neckBuffer δ).isOpen.isOpenMap_subtype_val hsub
  rw [N.interior_image_closedSlab R]
  have hset : (Subtype.val : neckBuffer δ → NeckCylinder) ⁻¹' (univ ×ˢ Ioo (-R) R) =
      {z : neckBuffer δ | -R < z.val.2 ∧ z.val.2 < R} := by
    ext z
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ioo, mem_ofPred_eq]
  exact hset ▸ hc.image N.chart N.chart.continuous.continuousOn

end DifferentialGeometry.RicciFlow.Surgery.Topology
