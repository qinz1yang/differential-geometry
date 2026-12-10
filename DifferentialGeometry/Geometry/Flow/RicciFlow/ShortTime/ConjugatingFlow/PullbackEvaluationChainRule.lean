module

public import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.DiagonalChainRule
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Pullback

public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.RicciFlow.ShortTime.ConjugatingFlow



open Bundle Set
open scoped Manifold _root_.Topology ContDiff

open DifferentialGeometry.Geometry.Metric.LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurck_pullback_h_total_eval
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (hDT_deriv : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y : M, ∀ a b : TangentSpace I y,
      HasDerivWithinAt (fun u : ℝ => (g_DT u).inner y a b)
        (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg (g_DT s) y a b) (Set.Ici 0) s)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) T) (x : M) (v w : TangentSpace I x)
    (h_push_moving : HasDerivWithinAt
      (fun s : ℝ => (g_DT t).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (- lieDerivMetric (I := I) (g_DT t)
          (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t)
    {Q' : (ℝ × ℝ) →L[ℝ] ℝ}
    (h_joint : HasFDerivWithinAt (DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.evalFormTwoVar (I := I) g_DT Φ_fam x v w) Q'
      ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    HasDerivWithinAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)
          + lieDerivMetric (I := I) (g_DT t)
              (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w))
        + (- lieDerivMetric (I := I) (g_DT t)
              (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w))) (Set.Ici 0) t := by
  have h_metric := DifferentialGeometry.RicciFlow.deTurck_metric_slot_hasDerivWithinAt
    (I := I) g_bg g_DT T hDT_deriv Φ_fam t ht x v w
  exact DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.deTurck_evalForm_chain_hasDerivWithinAt (I := I) g_DT Φ_fam t ht.1 x v w _ _
    h_metric h_push_moving h_joint



end DifferentialGeometry.RicciFlow.ShortTime.ConjugatingFlow
