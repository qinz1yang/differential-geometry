module

public import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectional
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.EulerCharacteristic
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Nth
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.GroupTheory.Perm.Subgroup
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Homotopy.HomotopyGroup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology

universe u v

instance roundSphereFourFact :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨by norm_num [finrank_euclideanSpace_fin]⟩

theorem constantPositiveSectionalCurvatureMetric_pullback
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N]
    [T2Space N]
    (g : SmoothRiemannianMetric ThreeModel N)
    (hg : constantPositiveSectionalCurvatureMetric g)
    (Φ : Diffeomorph ThreeModel ThreeModel M N ∞) :
    constantPositiveSectionalCurvatureMetric (Diffeomorph.pullbackMetric g Φ) := by
  obtain ⟨κ, hκ, hsec⟩ := (constantPositiveSectionalCurvatureMetric_iff g).1 hg
  apply (constantPositiveSectionalCurvatureMetric_iff _).2
  refine ⟨κ, hκ, fun x v w hLI => ?_⟩
  rw [DifferentialGeometry.Geometry.Riemannian.sectionalCurvature_pullback
    (I := ThreeModel) (g := g) (Φ := Φ) (x := x) (v := v) (w := w)]
  refine hsec (Φ x) _ _ ?_
  let e := Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have hcle : (e : TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel (Φ x)) =
      mfderiv ThreeModel ThreeModel (Φ : M → N) x :=
    Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ) _
  have hA : LinearIndependent ℝ ![e v, e w] := by
    have h := hLI.map' e.toLinearMap (by
      rw [LinearMap.ker_eq_bot]
      exact e.injective)
    have hfun : (fun i : Fin 2 =>
        (e : TangentSpace ThreeModel x → TangentSpace ThreeModel (Φ x)) (![v, w] i)) =
        ![e v, e w] := by
      funext i
      fin_cases i <;> rfl
    have h' : LinearIndependent ℝ (fun i : Fin 2 =>
        (e : TangentSpace ThreeModel x → TangentSpace ThreeModel (Φ x)) (![v, w] i)) := h
    rwa [hfun] at h'
  have hv : e v = mfderiv ThreeModel ThreeModel (Φ : M → N) x v :=
    congrArg (fun f : TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel (Φ x) => f v) hcle
  have hw : e w = mfderiv ThreeModel ThreeModel (Φ : M → N) x w :=
    congrArg (fun f : TangentSpace ThreeModel x →L[ℝ] TangentSpace ThreeModel (Φ x) => f w) hcle
  rwa [show ![e v, e w] = ![(mfderiv ThreeModel ThreeModel (Φ : M → N) x) v,
      (mfderiv ThreeModel ThreeModel (Φ : M → N) x) w] by rw [hv, hw]] at hA

noncomputable def diffeomorphOfPartialDiffeomorphUniv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (Φ : PartialDiffeomorph I I M N ∞)
    (hs : Φ.source = Set.univ) (ht : Φ.target = Set.univ) :
    Diffeomorph I I M N ∞ where
  toEquiv :=
    { toFun := Φ
      invFun := Φ.symm
      left_inv := fun x => Φ.left_inv' (by rw [hs]; exact Set.mem_univ x)
      right_inv := fun y => Φ.right_inv' (by rw [ht]; exact Set.mem_univ y) }
  contMDiff_toFun := by
    have h : ContMDiff I I ∞ (⇑Φ) := by
      rw [← contMDiffOn_univ, ← hs]
      exact Φ.contMDiffOn_toFun
    simpa using h
  contMDiff_invFun := by
    have h : ContMDiff I I ∞ (⇑Φ.symm) := by
      rw [← contMDiffOn_univ, ← ht]
      exact Φ.contMDiffOn_invFun
    simpa using h

end DifferentialGeometry.RicciFlow.Surgery.Topology
