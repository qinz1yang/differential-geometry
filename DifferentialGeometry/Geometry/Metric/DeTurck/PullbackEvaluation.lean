module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Naturality
public import DifferentialGeometry.Geometry.Metric.DeTurck.VectorField
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Basic

public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.DeTurck



open _root_.Bundle
open scoped Manifold _root_.Topology ContDiff

open DifferentialGeometry.Geometry.Metric.LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_deTurck_pullback_eval_form
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (g_bg : SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (Lpush : ℝ)
    (h_DT_PDE : HasDerivAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w))
      ((-2 : ℝ) *
          ricciTensor (I := I) (g_DT t) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)
        + lieDerivMetric (I := I) (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg)
            (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)) t)
    (h_pushforward_total : HasDerivAt
      (fun s : ℝ => (g_DT t).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      Lpush t)
    (h_cartan_cancellation :
      Lpush = - lieDerivMetric (I := I) (g_DT t)
        (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w))
    (h_total_eval : HasDerivAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (((-2 : ℝ) *
            ricciTensor (I := I) (g_DT t) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w)
          + lieDerivMetric (I := I) (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg)
              (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w))
        + Lpush) t) :
    HasDerivAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      ((-2 : ℝ) *
        ricciTensor (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w) t := by
  let _ := h_DT_PDE; let _ := h_pushforward_total
  set L : ℝ := lieDerivMetric (I := I) (g_DT t)
      (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w) with hL_def
  set R_DT : ℝ := ricciTensor (I := I) (g_DT t) (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w) with hR_DT_def
  set R_fam : ℝ := ricciTensor (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w with hR_fam_def
  have h_cancel :
      (((-2 : ℝ) * R_DT + L) + Lpush) = (-2 : ℝ) * R_DT := by
    rw [h_cartan_cancellation]
    ring
  have h_ric_nat : R_DT = R_fam := by
    rw [hR_fam_def, hR_DT_def]
    exact (DifferentialGeometry.Geometry.Curvature.ricciTensor_pullback (I := I) (g_DT t) (Φ_fam t) x v
      w).symm
  have h_value :
      (((-2 : ℝ) * R_DT + L) + Lpush) = (-2 : ℝ) * R_fam := by
    rw [h_cancel, h_ric_nat]
  have h_total_eval' :
      HasDerivAt
        (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w))
        ((-2 : ℝ) * R_fam) t := by
    convert h_total_eval using 1
    exact h_value.symm
  exact h_total_eval'



end DifferentialGeometry.Geometry.Metric.DeTurck
