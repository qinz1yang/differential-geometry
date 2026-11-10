module

public import DifferentialGeometry.Geometry.Connection.FlowJacobian

@[expose] public section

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

theorem covDerivAlong_mfderiv_curveAt_eq_zero_of_parallel
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hcomplete : ∀ x : M, ∃ γ : ℝ → M,
      γ 0 = x ∧ IsMIntegralCurve γ (fun y : M ↦ X y))
    (hpar : ∀ x : M,
      (leviCivitaConnection (I := I) g).toFun (fun y : M ↦ X y) x = 0)
    (x : M) (v : TangentSpace I x) (t : ℝ) :
    covDerivAlong (I := I) g
      (fun s ↦ curveAt (fun y : M ↦ X y) hcomplete x s)
      (fun s ↦ mfderiv I I
        (fun y ↦ curveAt (fun z : M ↦ X z) hcomplete y s) x v) t = 0 := by
  rw [covDerivAlong_mfderiv_curveAt_leviCivita, hpar]
  rfl

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
