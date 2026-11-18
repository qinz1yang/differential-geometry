module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Metric
public import DifferentialGeometry.Geometry.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Euclidean

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.Geometry.Connection

open _root_.Bundle
open scoped Manifold ContDiff

private theorem scaleEuclideanLine_bilinear_coercive (c : ℝ) (hc : 0 < c) :
    IsCoercive (c • (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) := by
  refine ⟨c, hc, ?_⟩
  intro v
  change c * ‖v‖ * ‖v‖ ≤ c * inner ℝ v v
  rw [real_inner_self_eq_norm_sq]
  nlinarith

theorem leviCivita_apply_const_scaleEuclidean (c : ℝ) (hc : 0 < c) (a : ℝ) :
    ∀ y u : ℝ,
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := 𝓘(ℝ, ℝ))
        (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
          (DifferentialGeometry.euclideanMetric (E := ℝ)))).toFun
        (fun _ : ℝ => a) y u = 0 := by
  intro y u
  let g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ :=
    DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
      (DifferentialGeometry.euclideanMetric (E := ℝ))
  let B : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ => c • (innerSL ℝ)
  have hB : ∀ y : ℝ, tangentBilinearFormToModel y (g.inner y) = B y := by
    intro y
    ext
    rfl
  have hBdiff : DifferentiableAt ℝ B y := by
    have hcst : B = Function.const ℝ (B y) := rfl
    rw [hcst]
    exact differentiableAt_const _
  have hco : IsCoercive (B y) := scaleEuclideanLine_bilinear_coercive c hc
  have hkey := DifferentialGeometry.Geometry.Connection.const_cov_eq_koszul
    g B hB hBdiff hco u a
  have hfderiv : fderiv ℝ B y = 0 := by
    have hcst : B = Function.const ℝ (B y) := rfl
    rw [hcst, fderiv_const]
    rfl
  rw [hfderiv] at hkey
  have hzero : MetricKoszul.koszulVec hco
      (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ) u a = 0 := by
    rw [MetricKoszul.koszulVec]
    have h0 : MetricKoszul.koszulCov
        (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ) u a = 0 := by
      simp [MetricKoszul.koszulCov]
    rw [h0, ← map_zero (B y)]
    exact IsCoercive.sharp_apply hco 0
  rw [hzero] at hkey
  exact (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) y).injective
    (by rw [map_zero]; exact hkey)


end DifferentialGeometry.Geometry.Connection
