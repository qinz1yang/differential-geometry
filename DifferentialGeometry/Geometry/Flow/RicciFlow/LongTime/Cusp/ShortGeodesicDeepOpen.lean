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
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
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
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Subpath
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Topology.InvarianceOfDomainManifold

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

section Open

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DifferentialGeometry.Topology.HasInvarianceOfDomain E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

theorem image_interior_mem_nhds (hE : Module.finrank ℝ E = 3) {e : M → N}
    (he : Continuous e) (hinj : Injective e) {x : M} (hx : I.IsInteriorPoint x) :
    e '' (I.interior M) ∈ 𝓝 (e x) := by
  exact (DifferentialGeometry.Topology.isOpen_image_interior_of_injective_continuous
    (F := EuclideanSpace ℝ (Fin 3)) I (by simp [hE]) he hinj).mem_nhds
      ⟨x, hx, rfl⟩

theorem isOpen_image_interior (hE : Module.finrank ℝ E = 3) {e : M → N}
    (he : Continuous e) (hinj : Injective e) : IsOpen (e '' (I.interior M)) :=
  DifferentialGeometry.Topology.isOpen_image_interior_of_injective_continuous
    (F := EuclideanSpace ℝ (Fin 3)) I (by simp [hE]) he hinj

end Open

theorem hasInvarianceOfDomain_of_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [DifferentialGeometry.Topology.HasInvarianceOfDomain F]
    (L : E ≃L[ℝ] F) : DifferentialGeometry.Topology.HasInvarianceOfDomain E := by
  refine ⟨fun {x s f} hCont hs hsub => ?_⟩
  let g : PartialEquiv F F :=
    { toFun := fun z => L (f (L.symm z))
      invFun := fun z => L (f.symm (L.symm z))
      source := L.symm ⁻¹' f.source
      target := L.symm ⁻¹' f.target
      map_source' := fun z hz => by simpa using f.map_source hz
      map_target' := fun z hz => by simpa using f.map_target hz
      left_inv' := fun z hz => by simp [f.left_inv hz]
      right_inv' := fun z hz => by simp [f.right_inv hz] }
  have hgc : ContinuousOn g g.source := by
    have h1 : ContinuousOn (fun z : F => f (L.symm z)) (L.symm ⁻¹' f.source) :=
      hCont.comp L.symm.continuous.continuousOn (fun z hz => hz)
    exact L.continuous.comp_continuousOn h1
  have hs' : L '' s ∈ nhds (L x) := L.toHomeomorph.isOpenMap.image_mem_nhds hs
  have hsub' : L '' s ⊆ g.source := by
    rintro _ ⟨y, hy, rfl⟩
    change L.symm (L y) ∈ f.source
    simpa using hsub hy
  have h := DifferentialGeometry.Topology.HasInvarianceOfDomain.invariance_of_domain hgc hs' hsub'
  have himg : g '' (L '' s) = L '' (f '' s) := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨f y, ⟨y, hy, rfl⟩, by simp [g]⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨L y, ⟨y, hy, rfl⟩, by simp [g]⟩
  have hgx : g (L x) = L (f x) := by simp [g]
  rw [himg, hgx] at h
  have h2 := L.symm.toHomeomorph.isOpenMap.image_mem_nhds h
  have h3 : (L.symm '' (L '' (f '' s))) = f '' s := by
    ext w; simp
  have h4 : L.symm (L (f x)) = f x := by simp
  simpa [h3, h4] using h2

end DifferentialGeometry.RicciFlow.LongTime
