import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Visible
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Basic.Real.Sign
import Mathlib.CategoryTheory.Abelian.CommSq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Data.Fin.SuccPredOrder
import Mathlib.Data.Nat.Nth
import Mathlib.Dynamics.Flow
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Instances.Quotient
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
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
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import DifferentialGeometry.External.Schoenflies.Plane
import DifferentialGeometry.Topology.Diffeomorph.CylinderCapTranslation
import DifferentialGeometry.Topology.SphereSeparation.StandardSphere

open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_isotopy_displacing_cylinderCap
    {e f : SphereTwo → EuclideanThree} (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (Ψ : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] EuclideanThree) {R ε a d σ c : ℝ}
    (hR : 1 < R) (ha : 0 ≤ a) (had : a < d) (hdε : d < ε)
    (hσ : σ = 1 ∨ σ = -1) (hheight : ∀ p, Ψ p 2 = c + p.2)
    (hS : Ψ ⁻¹' range e ∩ (closedBall (0 : Schoenflies.Plane) R ×ˢ Icc (-ε) ε) =
      sphere (0 : Schoenflies.Plane) 1 ×ˢ Icc (-ε) ε)
    {D : Set SphereTwo} (χ : Schoenflies.Plane → SphereTwo)
    (hχD : χ '' closedBall (0 : Schoenflies.Plane) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : Schoenflies.Plane) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap (σ * a) x))
    (hfix : EqOn f e Dᶜ)
    (hside : ∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ e '' Dᶜ → 0 < σ * p.2) :
    ∃ H : ℝ → (EuclideanThree ≃ₘ[ℝ] EuclideanThree),
      ContDiff ℝ ∞ (fun z : ℝ × EuclideanThree => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × EuclideanThree => (H z.1).symm z.2) ∧
      H 0 = Diffeomorph.refl (𝓡 3) EuclideanThree ∞ ∧
      (∀ t, H t '' range e = range e) ∧
      (∀ t, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (H t ∘ f)) ∧
      range (H 1 ∘ f) ∩ {z | z 2 = c} = e '' Dᶜ ∩ {z | z 2 = c} ∧
      (∀ x ∈ closedBall (0 : Schoenflies.Plane) 1, 0 < σ * (H 1 (f (χ x)) 2 - c)) ∧
      ∃ U : Set (Schoenflies.Plane × ℝ), IsOpen U ∧
        EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : Schoenflies.Plane) 1 ⊆ U ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, H t (Ψ p) = Ψ (p.1, p.2 + t * (σ * d))) ∧
      ∃ J : Set EuclideanThree, IsCompact J ∧
        J ⊆ Ψ '' (ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε) ∧
        ∀ t : ℝ, EqOn (H t) id Jᶜ ∧ EqOn (H t).symm id Jᶜ := by
  have hSopen : Ψ ⁻¹' range e ∩ (ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε) =
      sphere (0 : Schoenflies.Plane) 1 ×ˢ Ioo (-ε) ε := by
    ext p
    constructor
    · rintro ⟨hpS, hp⟩
      have hh := hS.subset ⟨hpS, ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩
      exact ⟨hh.1, hp.2⟩
    · rintro ⟨hp, ht⟩
      exact ⟨(hS.symm.subset ⟨hp, Ioo_subset_Icc_self ht⟩).1,
        sphere_subset_ball hR hp, ht⟩
  have hrange : range f = e '' Dᶜ ∪
      Ψ '' (EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : Schoenflies.Plane) 1) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ D
      · obtain ⟨y, hy, rfl⟩ := hχD.symm.subset hx
        exact Or.inr ⟨EuclideanGeometry.cylinderCap (σ * a) y, ⟨y, hy, rfl⟩, (hcap y hy).symm⟩
      · exact Or.inl ⟨x, hx, (hfix hx).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨p, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨x, hfix hx⟩
      · exact ⟨χ x, hcap x hx⟩
  obtain ⟨H, hH, hHi, hH0, hHS, hpositive, hlevel, U, hU, hcapU, hmove,
    J, hJ, hJU, hsupport⟩ := Diffeomorph.exists_isotopy_cylinderCap_translation_in_chart
      Ψ hR ha had hdε hσ (fun z : EuclideanThree => z 2) hheight hSopen
  refine ⟨H, hH, hHi, hH0, hHS, fun t => hf.diffeomorph_comp (H t), ?_,
    fun x hx => ?_, U, hU, hcapU, hmove, J, hJ, hJU, hsupport⟩
  · rw [range_comp, hrange]
    exact hlevel (e '' Dᶜ) (image_subset_range _ _) hside
  · rw [hcap x hx]
    exact hpositive x hx

end DifferentialGeometry.Topology.SphereSeparation
