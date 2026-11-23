module

public import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
public import DifferentialGeometry.Geometry.Connection.Hessian.Scalar

@[expose] public section

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem deriv_deriv_comp_eq_hessFun
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {γ : ℝ → M} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 2 γ t)
    (hgeo : Riemannian.Geodesic.HasGeodesicEquationAt g γ t) :
    deriv (deriv (f ∘ γ)) t = Operator.hessFun g f (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
  rw [hessFun_eq_abstract _ hf]
  have h := abstractHessian_apply_velocity_of_hasGeodesicEquationAt
    g ((hf.contMDiffAt (x := γ t)).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)) hγ
    (BoundarylessManifold.isInteriorPoint (I := I)) hgeo
  have h1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).symm 1 =
      (1 : ℝ) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) t).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero, h1] using h.symm

end DifferentialGeometry.Geometry.Connection
