import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Torsion

set_option autoImplicit false
noncomputable section

open Filter Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem connectionRiemannCurvatureField_eq_zero_of_concurrent
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hTors : IsTorsionFree (I := I) cov)
    (R : (y : M) → TangentSpace I y) {x : M}
    (hR : ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, cov R y v = v)
    (X Y : (y : M) → TangentSpace I y)
    (hX : MDifferentiableAt I I.tangent (T% X) x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x) :
    connectionRiemannCurvatureField cov X Y R x = 0 := by
  have hRY : (fun y => cov R y (Y y)) =ᶠ[𝓝 x] Y :=
    hR.mono fun y hy => hy (Y y)
  have hRX : (fun y => cov R y (X y)) =ᶠ[𝓝 x] X :=
    hR.mono fun y hy => hy (X y)
  have hRYt : (T% (fun y => cov R y (Y y))) =ᶠ[𝓝 x] (T% Y) :=
    hRY.mono fun y hy => congrArg (fun v => (⟨y, v⟩ : TangentBundle I M)) hy
  have hRXt : (T% (fun y => cov R y (X y))) =ᶠ[𝓝 x] (T% X) :=
    hRX.mono fun y hy => congrArg (fun v => (⟨y, v⟩ : TangentBundle I M)) hy
  have hfirst := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hY.congr_of_eventuallyEq hRYt) hY Filter.univ_mem hRY
  have hsecond := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (hX.congr_of_eventuallyEq hRXt) hX Filter.univ_mem hRX
  have htor := torsion_free_at_apply
    (hTors x) hX hY
  unfold connectionRiemannCurvatureField
  rw [hfirst, hsecond, hR.self_of_nhds]
  exact sub_eq_zero.mpr htor

end DifferentialGeometry.Geometry.Connection
