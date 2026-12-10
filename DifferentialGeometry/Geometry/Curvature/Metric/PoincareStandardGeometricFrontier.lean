module

public import DifferentialGeometry.Geometry.Curvature.Metric.ConstantSectional
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.ConstCurvature
public import DifferentialGeometry.Topology.Manifold.ComponentDiffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.StandardSphere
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
open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.Background (ThreeModel)
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)

universe u v

theorem constantPositiveSectionalCurvatureMetric_pullback
    {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N]
    [T2Space N]
    (g : SmoothRiemannianMetric ThreeModel N)
    (hg : constantPositiveSectionalCurvatureMetric g)
    (Φ : Diffeomorph ThreeModel ThreeModel M N ∞) :
    constantPositiveSectionalCurvatureMetric (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Φ) := by
  obtain ⟨κ, hκ, hsec⟩ := (constantPositiveSectionalCurvatureMetric_iff g).1 hg
  apply (constantPositiveSectionalCurvatureMetric_iff _).2
  refine ⟨κ, hκ, fun x v w hLI => ?_⟩
  rw [DifferentialGeometry.Geometry.Curvature.Riemann.sectionalCurvature_pullback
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

theorem admitsConstantPositiveSectionalCurvature_of_diffeomorph
    {M N : ConnectedClosedOrientedManifold.{u} 3}
    (e : Diffeomorph ThreeModel ThreeModel M.Carrier N.Carrier ∞)
    (h : admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := N.Carrier)) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) :=
  h.elim fun g hg =>
    ⟨DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g e,
      constantPositiveSectionalCurvatureMetric_pullback g hg e⟩

theorem admitsConstantPositiveSectionalCurvature_component_of_orientedDiffeomorph
    {D D' : ClosedOrientedManifold.{u} 3}
    (e : ClosedOrientedManifold.OrientedDiffeomorph D D')
    (C : ConnectedComponents D.Carrier)
    (h : admitsConstantPositiveSectionalCurvature
      (I := ThreeModel) (M := (D.component C).Carrier)) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel)
      (M := (D'.component (e.1.continuous.connectedComponentsMap C)).Carrier) :=
  admitsConstantPositiveSectionalCurvature_of_diffeomorph
    (M := D'.component (e.1.continuous.connectedComponentsMap C)) (N := D.component C)
    (ClosedOrientedManifold.diffeomorphComponent e.1 C).symm h

theorem admitsConstantPositiveSectionalCurvature_componentwise_of_orientedDiffeomorph
    {D D' : ClosedOrientedManifold.{u} 3}
    (e : ClosedOrientedManifold.OrientedDiffeomorph D D')
    (h : ∀ C : ConnectedComponents D.Carrier,
      admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := (D.component C).Carrier))
    (C' : ConnectedComponents D'.Carrier) :
    admitsConstantPositiveSectionalCurvature
      (I := ThreeModel) (M := (D'.component C').Carrier) := by
  obtain ⟨C, rfl⟩ := Continuous.connectedComponentsMap_surjective e.1.continuous
    (fun y => ⟨e.1.symm y, e.1.apply_symm_apply y⟩) C'
  exact admitsConstantPositiveSectionalCurvature_component_of_orientedDiffeomorph e C (h C)

theorem admitsConstantPositiveSectionalCurvature_of_orientedDiffeomorph
    {M N : ConnectedClosedOrientedManifold.{u} 3}
    (e : ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
      N.toClosedOrientedManifold)
    (h : admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := N.Carrier)) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) :=
  admitsConstantPositiveSectionalCurvature_of_diffeomorph (M := M) (N := N) e.1 h

theorem admitsConstantPositiveSectionalCurvature_of_orientedDiffeomorph_trans
    {M N L : ConnectedClosedOrientedManifold.{u} 3}
    (e : ClosedOrientedManifold.OrientedDiffeomorph M.toClosedOrientedManifold
      N.toClosedOrientedManifold)
    (f : ClosedOrientedManifold.OrientedDiffeomorph N.toClosedOrientedManifold
      L.toClosedOrientedManifold)
    (h : admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := L.Carrier)) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) :=
  admitsConstantPositiveSectionalCurvature_of_orientedDiffeomorph
    (M := M) (N := L) (e.trans f) h

theorem admitsConstantPositiveSectionalCurvature_of_diffeomorph_sphereThree
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (e : Diffeomorph ThreeModel ThreeModel M.Carrier
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) :=
  ⟨DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3)) e,
    constantPositiveSectionalCurvatureMetric_pullback
      (roundMetric (E := EuclideanSpace ℝ (Fin 4)) (n := 3))
      DifferentialGeometry.Geometry.Metric.Sphere.Round.constantPositiveSectionalCurvatureMetric_roundMetric_sphereThree e⟩

theorem admitsConstantPositiveSectionalCurvature_standardThreeSphereLift :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel)
      (M := standardThreeSphereLift.{u}.Carrier) :=
  admitsConstantPositiveSectionalCurvature_of_diffeomorph_sphereThree standardThreeSphereLift.{u}
    ((standardThreeSphereLiftDiffeomorph.{u}).symm)

theorem admitsConstantPositiveSectionalCurvature_of_positiveComponent_sphere
    (M : ConnectedClosedOrientedManifold.{u} 3)
    {F : PartialDiffeomorph (𝓡 3) ThreeModel
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) M.Carrier ∞}
    (source_eq : F.source = Set.univ) (target_eq : F.target = Set.univ) :
    admitsConstantPositiveSectionalCurvature (I := ThreeModel) (M := M.Carrier) :=
  admitsConstantPositiveSectionalCurvature_of_diffeomorph_sphereThree M
    (diffeomorphOfPartialDiffeomorphUniv F source_eq target_eq).symm

end DifferentialGeometry.Geometry.Curvature
