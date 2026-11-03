module

public import DifferentialGeometry.Topology.Manifold.ImmersionRange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCap
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.CategoryTheory.Groupoid.Subgroupoid
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Gluing
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Sheaves.EtaleSpace
public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.UniformSpace.Dini

@[expose] public section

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
