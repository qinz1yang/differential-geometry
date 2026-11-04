module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.Pi
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Topology.InvarianceOfDomainManifold
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.ThreeManifold.Closed
public import DifferentialGeometry.Topology.Manifold.InvarianceOfDomain

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology

abbrev TorusLineModel := (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ

instance instChartedTorusLine : ChartedSpace TorusLineModel (Torus × ℝ) :=
  inferInstanceAs (ChartedSpace (ModelProd (ModelProd (EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1))) ℝ) (Torus × ℝ))

theorem isOpen_image_of_injOn {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] (hdim : Module.finrank ℝ E₁ = 3)
    {X M : Type*} [TopologicalSpace X] [ChartedSpace E₁ X]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {U : Set X} (hU : IsOpen U) {f : X → M} (hf : ContinuousOn f U) (hinj : InjOn f U) :
    IsOpen (f '' U) :=
  DifferentialGeometry.Topology.Manifold.isOpen_image_of_injOn hdim hU hf hinj

def ofInjOn {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] [Nonempty X]
    (f : X → M) (U : Set X) (hU : IsOpen U) (hf : ContinuousOn f U) (hinj : InjOn f U)
    (hopen : ∀ V, V ⊆ U → IsOpen V → IsOpen (f '' V)) : OpenPartialHomeomorph X M :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hf
    (by
      intro V hV
      have h1 : IsOpen (Subtype.val '' V : Set X) := hU.isOpenMap_subtype_val V hV
      have h2 := hopen _ (by rintro _ ⟨v, _, rfl⟩; exact v.2) h1
      have : (U.domRestrict f) '' V = f '' (Subtype.val '' V) := by
        rw [← image_comp]; rfl
      change IsOpen ((U.domRestrict f) '' V)
      rwa [this])
    hU

@[simp] theorem ofInjOn_apply {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [Nonempty X] (f : X → M) (U : Set X) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hopen : ∀ V, V ⊆ U → IsOpen V → IsOpen (f '' V)) :
    ⇑(ofInjOn f U hU hf hinj hopen) = f := rfl

@[simp] theorem ofInjOn_source {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [Nonempty X] (f : X → M) (U : Set X) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) (hopen : ∀ V, V ⊆ U → IsOpen V → IsOpen (f '' V)) :
    (ofInjOn f U hU hf hinj hopen).source = U := rfl

def ofInjOnTorusLine {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (f : Torus × ℝ → M) (U : Set (Torus × ℝ)) (hU : IsOpen U) (hf : ContinuousOn f U)
    (hinj : InjOn f U) : OpenPartialHomeomorph (Torus × ℝ) M :=
  haveI : Nonempty (Torus × ℝ) := ⟨((1, 1), 0)⟩
  ofInjOn f U hU hf hinj (fun V hVU hV =>
    isOpen_image_of_injOn (E₁ := TorusLineModel) (by simp) hV
      (hf.mono hVU) (hinj.mono hVU))

def ofInjOnSigma {ι : Type*} [TopologicalSpace ι] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Nonempty ι]
    (f : (ι × Torus) × ℝ → M) (U : Set ((ι × Torus) × ℝ)) (hU : IsOpen U)
    (hf : ContinuousOn f U) (hinj : InjOn f U) : OpenPartialHomeomorph ((ι × Torus) × ℝ) M :=
  haveI : Nonempty ((ι × Torus) × ℝ) := ⟨((Classical.arbitrary ι, (1, 1)), 0)⟩
  ofInjOn f U hU hf hinj (fun V hVU hV => by
    have : f '' V = ⋃ j : ι, (fun p : Torus × ℝ => f ((j, p.1), p.2)) ''
        ((fun p : Torus × ℝ => ((j, p.1), p.2)) ⁻¹' V) := by
      ext y
      simp only [mem_image, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨⟨⟨j, t⟩, s⟩, hp, rfl⟩
        exact ⟨j, (t, s), hp, rfl⟩
      · rintro ⟨j, p, hp, rfl⟩
        exact ⟨_, hp, rfl⟩
    rw [this]
    refine isOpen_iUnion fun j => ?_
    let emb : Torus × ℝ → (ι × Torus) × ℝ := fun p => ((j, p.1), p.2)
    have hemb : Continuous emb := by fun_prop
    refine isOpen_image_of_injOn (E₁ := TorusLineModel) (by simp)
      (hV.preimage hemb) (f := fun p => f (emb p)) ?_ ?_
    · exact (hf.mono hVU).comp hemb.continuousOn (fun p hp => hp)
    · intro p hp p' hp' h
      have := (hinj.mono hVU) hp hp' h
      have h2 : p.1 = p'.1 ∧ p.2 = p'.2 := by simpa [emb] using this
      exact Prod.ext h2.1 h2.2)

end DifferentialGeometry.RicciFlow.LongTime
