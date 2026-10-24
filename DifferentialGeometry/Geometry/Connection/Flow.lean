import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
import DifferentialGeometry.Geometry.Comparison.Variation.Curve.PrescribedTangentInOpenSet
import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic
import DifferentialGeometry.Geometry.Connection.FlowJacobian

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem covDerivAlong_mfderiv_curveAt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M,
      γ 0 = x ∧ IsMIntegralCurve γ (fun y : M ↦ X y))
    (x : M) (v : TangentSpace I x) (t : ℝ) :
    covDerivAlong (I := I) g
      (fun s ↦ curveAt (fun y : M ↦ X y) hcomplete x s)
      (fun s ↦ mfderiv I I
        (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) x v) t =
      (LeviCivita (I := I) g).toFun (fun y : M ↦ X y)
        (curveAt (fun y : M ↦ X y) hcomplete x t)
        (mfderiv I I (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y t) x v) := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun s ↦ curveAt (fun y : M ↦ X y) hcomplete x s) := by
    have hflow : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun p : ℝ × M ↦ curveAt (fun y : M ↦ X y) hcomplete p.2 p.1) :=
      contMDiff_curveAt (I := I) (fun y : M ↦ X y) X.contMDiff hcomplete
    have hin : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun s : ℝ ↦ (s, x)) :=
      contMDiff_id.prodMk contMDiff_const
    simpa only [Function.comp_def] using hflow.comp hin
  rw [← derivAlongWithin_leviCivita_eq_covDerivAlong (I := I) g
    (fun s ↦ curveAt (fun y : M ↦ X y) hcomplete x s)
    (fun s ↦ mfderiv I I
      (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) x v)
    (J := Set.univ) (t := t) (by simp)
    (hγ.contMDiffAt.mdifferentiableAt (by simp))
    BoundarylessManifold.isInteriorPoint]
  exact covDerivAlong_mfderiv_flow (I := I)
    (cov := LeviCivita (I := I) g) (g := g)
    (LeviCivita_isMetricCompatible (I := I) g)
    (LeviCivita_torsion_eq_zero (I := I) g)
    (X := X) hcomplete x v t

theorem covDerivAlong_mfderiv_curveAt_eq_zero_of_parallel
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M,
      γ 0 = x ∧ IsMIntegralCurve γ (fun y : M ↦ X y))
    (hpar : ∀ x : M,
      (LeviCivita (I := I) g).toFun (fun y : M ↦ X y) x = 0)
    (x : M) (v : TangentSpace I x) (t : ℝ) :
    covDerivAlong (I := I) g
      (fun s ↦ curveAt (fun y : M ↦ X y) hcomplete x s)
      (fun s ↦ mfderiv I I
        (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) x v) t = 0 := by
  rw [covDerivAlong_mfderiv_curveAt, hpar]
  rfl

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
