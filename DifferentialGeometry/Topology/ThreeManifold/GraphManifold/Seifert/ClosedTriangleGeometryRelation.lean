import DifferentialGeometry.Geometry.Thurston.FoldDescent
import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiveLemma
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.NonDegenerateSimplicesSubcomplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RiemannMapping
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ENat.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Mathlib.Geometry.Manifold.Submersion
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Order.Bounds.Lattice
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.LinearPMap
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Gluing
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.Sheaves.EtaleSpace
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.OfCompactT2

set_option autoImplicit false

noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E H X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]

def FoldRel (g : SmoothRiemannianMetric I X) (N : Set X) (F : X → M) (y y' : X) : Prop :=
  ∃ γ : X ≃ₘ⟮I, I⟯ X, Diffeomorph.pullbackMetric g γ = g ∧ γ y = y' ∧
    ∃ U : Set X, IsOpen U ∧ y ∈ U ∧ U ⊆ N ∧ Set.MapsTo γ U N ∧ ∀ z ∈ U, F (γ z) = F z

namespace FoldRel

variable {g : SmoothRiemannianMetric I X} {N : Set X} {F : X → M}

protected theorem refl (hN : IsOpen N) {y : X} (hy : y ∈ N) : FoldRel g N F y y :=
  ⟨Diffeomorph.refl I X ∞, Diffeomorph.pullbackMetric_refl g, rfl, N, hN, hy, subset_rfl,
    fun _ hz => hz, fun _ _ => rfl⟩

theorem isometry_symm {γ : X ≃ₘ⟮I, I⟯ X} (hγ : Diffeomorph.pullbackMetric g γ = g) :
    Diffeomorph.pullbackMetric g γ.symm = g := by
  conv_lhs => rw [← hγ]
  rw [Diffeomorph.pullbackMetric_trans]
  have h : γ.symm.trans γ = Diffeomorph.refl I X ∞ := by
    ext x
    exact γ.apply_symm_apply x
  rw [h, Diffeomorph.pullbackMetric_refl]

theorem isometry_trans {γ γ' : X ≃ₘ⟮I, I⟯ X} (hγ : Diffeomorph.pullbackMetric g γ = g)
    (hγ' : Diffeomorph.pullbackMetric g γ' = g) :
    Diffeomorph.pullbackMetric g (γ.trans γ') = g := by
  rw [← Diffeomorph.pullbackMetric_trans, hγ', hγ]

protected theorem symm {y y' : X} (h : FoldRel g N F y y') : FoldRel g N F y' y := by
  obtain ⟨γ, hγ, hyy, U, hU, hyU, hUN, hmaps, hF⟩ := h
  refine ⟨γ.symm, isometry_symm hγ, ?_, γ.symm ⁻¹' U, hU.preimage γ.symm.continuous, ?_, ?_, ?_,
    ?_⟩
  · rw [← hyy, Diffeomorph.symm_apply_apply]
  · change γ.symm y' ∈ U
    rw [← hyy, Diffeomorph.symm_apply_apply]
    exact hyU
  · intro w hw
    have := hmaps hw
    rwa [Diffeomorph.apply_symm_apply] at this
  · intro w hw
    exact hUN hw
  · intro w hw
    have := hF _ hw
    rw [Diffeomorph.apply_symm_apply] at this
    exact this.symm

protected theorem trans {y y' y'' : X} (h : FoldRel g N F y y') (h' : FoldRel g N F y' y'') :
    FoldRel g N F y y'' := by
  obtain ⟨γ, hγ, hyy, U, hU, hyU, hUN, hmaps, hF⟩ := h
  obtain ⟨γ', hγ', hyy', U', hU', hyU', hUN', hmaps', hF'⟩ := h'
  refine ⟨γ.trans γ', isometry_trans hγ hγ', ?_, U ∩ γ ⁻¹' U',
    hU.inter (hU'.preimage γ.continuous), ⟨hyU, ?_⟩, fun z hz => hUN hz.1, ?_, ?_⟩
  · change γ' (γ y) = y''
    rw [hyy, hyy']
  · change γ y ∈ U'
    rw [hyy]
    exact hyU'
  · intro z hz
    exact hmaps' hz.2
  · intro z hz
    change F (γ' (γ z)) = F z
    rw [hF' _ hz.2, hF _ hz.1]

protected theorem of_eq {y y' : X} (hN : IsOpen N) (hy : y ∈ N) (h : y = y') : FoldRel g N F y y' :=
  h ▸ FoldRel.refl hN hy

theorem mem_left {y y' : X} (h : FoldRel g N F y y') : y ∈ N := by
  obtain ⟨_, _, _, U, _, hyU, hUN, _⟩ := h
  exact hUN hyU

theorem mem_right {y y' : X} (h : FoldRel g N F y y') : y' ∈ N :=
  h.symm.mem_left

theorem map_eq {y y' : X} (h : FoldRel g N F y y') : F y' = F y := by
  obtain ⟨γ, _, hyy, U, _, hyU, _, _, hF⟩ := h
  rw [← hyy]
  exact hF y hyU

end FoldRel

theorem metricFiberCompatible_of_foldRel [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] (g : SmoothRiemannianMetric I X)
    (N : TopologicalSpace.Opens X) (F : X → M)
    (hF : IsLocalDiffeomorph I I ∞ (fun p : N => F p))
    (hrel : ∀ y y' : X, y ∈ N → y' ∈ N → F y = F y' → FoldRel g N F y y') :
    metricFiberCompatible (g.restrictOpen N) (fun p : N => F p) hF := by
  refine metricFiberCompatible_of_foldPairs g N _ hF fun y y' hyy => ?_
  obtain ⟨γ, hγ, hyy', U, hU, hyU, hUN, hmaps, hFU⟩ := hrel y y' y.2 y'.2 hyy
  exact ⟨γ, hγ, hyy', ⟨U, hU⟩, hyU, hUN, hmaps, fun z => hFU z z.2⟩

end DifferentialGeometry.Geometry
