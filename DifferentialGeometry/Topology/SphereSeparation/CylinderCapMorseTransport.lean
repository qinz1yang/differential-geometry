module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Visible
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Fin.SuccPredOrder
public import Mathlib.Data.Nat.Nth
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.External.Schoenflies.Plane
public import DifferentialGeometry.Topology.Embedding.CylinderCap
public import DifferentialGeometry.Topology.Morse.ReplacementTransport
public import DifferentialGeometry.Topology.SphereSeparation.StandardSphere

@[expose] public section

open Set Metric Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.SphereSeparation

theorem criticalPoints_cylinderCap_displacement
    {e f : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hf : Continuous f) (Φ : EuclideanThree ≃ₘ[ℝ] EuclideanThree)
    (Ψ : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] EuclideanThree) {a δ c ε : ℝ}
    (hheight : ∀ p, Ψ p 2 = c + p.2)
    {D : Set SphereTwo} (hD : IsClosed D) (χ : Schoenflies.Plane → SphereTwo)
    (hχD : χ '' closedBall (0 : Schoenflies.Plane) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : Schoenflies.Plane) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap a x))
    (hfix : EqOn f e Dᶜ) (himage : Φ '' range e = range e)
    {U : Set (Schoenflies.Plane × ℝ)} (hU : IsOpen U)
    (hcapU : EuclideanGeometry.cylinderCap a '' closedBall (0 : Schoenflies.Plane) 1 ⊆ U)
    (hmove : ∀ p ∈ U, Φ (Ψ p) = Ψ (p.1, p.2 + δ))
    {J : Set EuclideanThree} (hJ : IsClosed J)
    (hJheight : ∀ z ∈ J, z 2 ∈ Icc (c - ε) (c + ε))
    (hsupport : EqOn Φ id Jᶜ)
    (hregular : ∀ x, e x 2 ∈ Icc (c - ε) (c + ε) →
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) :
    criticalPoints (𝓡 2) (fun y => Φ (f y) 2) =
      criticalPoints (𝓡 2) (fun y => f y 2) ∧
    (∀ x, IsCriticalPointAt (𝓡 2) (fun y => f y 2) x →
      chartHessianAt (fun y => Φ (f ((extChartAt (𝓡 2) x).symm y)) 2)
        (extChartAt (𝓡 2) x x) =
      chartHessianAt (fun y => f ((extChartAt (𝓡 2) x).symm y) 2)
        (extChartAt (𝓡 2) x x)) ∧
    (∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → x ∉ D → Φ (f x) = f x) ∧
    Φ (f (χ 0)) 2 = c - a + δ := by
  have hzero : (0 : Schoenflies.Plane) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hΦnear (x : SphereTwo) (hx : IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) :
      (Φ ∘ e) =ᶠ[𝓝 x] e := by
    have hxJ : e x ∉ J := fun hh => hregular x (hJheight _ hh) hx
    filter_upwards [he.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hJ.isOpen_compl.mem_nhds hxJ)] with y hy
    exact hsupport hy
  have hshift (x : SphereTwo) (hx : x ∈ D) :
      (fun y => Φ (f y) 2) =ᶠ[𝓝 x] (fun y => f y 2 + δ) := by
    obtain ⟨v, hv, hvx⟩ := hχD.symm.subset hx
    have hxU : Ψ.symm (f x) ∈ U := by
      rw [← hvx, hcap v hv, Ψ.symm_apply_apply]
      exact hcapU ⟨v, hv, rfl⟩
    filter_upwards [(Ψ.symm.contMDiff.continuous.comp hf).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hxU)] with y hy
    have hh := hmove (Ψ.symm (f y)) hy
    rw [Ψ.apply_symm_apply] at hh
    rw [hh, hheight]
    have hh' := hheight (Ψ.symm (f y))
    rw [Ψ.apply_symm_apply] at hh'
    linarith
  have hshift' (x : SphereTwo) (hx : x ∈ D) : ∃ a' : ℝ,
      ((fun z : EuclideanThree => z 2) ∘ Φ ∘ f) =ᶠ[𝓝 x]
        (fun y => f y 2 + a') := ⟨δ, hshift x hx⟩
  refine ⟨criticalPoints_comp_diffeomorph_replacement_eq
    (h := fun z : EuclideanThree => z 2) he Φ hD hfix himage
    (fun x hx => (hΦnear x hx).self_of_nhds) hshift', ?_, ?_, ?_⟩
  · intro x hx
    exact chartHessianAt_comp_diffeomorph_replacement_eq Φ hD hfix hΦnear hshift' hx
  · intro x hx hxD
    rw [hfix hxD]
    exact (hΦnear x hx).self_of_nhds
  · rw [hcap 0 hzero, hmove _ (hcapU ⟨0, hzero, rfl⟩), hheight,
      EuclideanGeometry.cylinderCap_zero]
    ring

end DifferentialGeometry.Topology.SphereSeparation
