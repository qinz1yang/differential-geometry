import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Cone.InnerDual
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Basic.Real.Sign
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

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
