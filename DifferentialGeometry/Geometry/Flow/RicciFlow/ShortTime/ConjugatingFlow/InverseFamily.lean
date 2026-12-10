module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.PushforwardSmooth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Naturality
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.InverseFamily
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.InverseFamilySmooth
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic

public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry.RicciFlow.ShortTime.ConjugatingFlow

open Bundle Filter

open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]


section Gauge

variable [CompactSpace M] [I.Boundaryless]

open DifferentialGeometry.Geometry.Metric.LieDerivative

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
theorem ricci_pullback
    (g_RF : ℝ → SmoothRiemannianMetric I M)
    (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hRF_deriv : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y : M,
      ∀ a b : TangentSpace I y,
      HasDerivWithinAt (fun u : ℝ => (g_RF u).inner y a b)
        ((-2 : ℝ) * ricciTensor (I := I) (g_RF s) y a b) (Set.Ici 0) s)
    (hΦode : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => (Φ_fam s : M → M) x)
        (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Φ_fam t)
            (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
              (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) g_bg)
            ((Φ_fam t : M → M) x))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hgram_RF : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (g_RF p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ =>
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF s) (Φ_fam s)).inner x v w)
        (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) x v w)
        (Set.Ici 0) t := by
  let W : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun s =>
    DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF s) (Φ_fam s)) g_bg
  let hPush : ∀ s : ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun z : M => TotalSpace.mk' E (E := TangentSpace I) z
          (DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Φ_fam s) (W s) z)) := fun s =>
    DifferentialGeometry.Analysis.ODE.flowFamily_pushforward_contMDiff (I := I) Φ_fam s
      (W s).contMDiff
  let Y : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun s =>
    ⟨DifferentialGeometry.Geometry.Bundle.VectorField.Diffeomorph.pushforward (Φ_fam s) (W s), hPush s⟩
  have hYode : ∀ z : M, ∀ s ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => (Φ_fam u : M → M) z)
        (Set.Ici (0 : ℝ)) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y s ((Φ_fam s : M → M) z))) := by
    intro z s hs
    simpa [Y, W] using hΦode z s hs
  intro t ht x v w
  have ht_Ico : t ∈ Set.Ico (0 : ℝ) T := ⟨le_of_lt ht.1, ht.2⟩
  have h_metric := hRF_deriv t ht_Ico ((Φ_fam t : M → M) x)
    (mfderiv I I (Φ_fam t : M → M) x v)
    (mfderiv I I (Φ_fam t : M → M) x w)
  have h_push := DifferentialGeometry.Geometry.Metric.LieDerivative.flow_metric_pairing_hasDerivWithinAt (I := I) (g_RF t) Y T Φ_fam hYode hjoint
    t ht x v w
  obtain ⟨Q', hQ'⟩ := DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.evalFormTwoVar_jointFDeriv (I := I) g_RF T Φ_fam hjoint hgram_RF
    t ht x v w
  have h_total := DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.deTurck_evalForm_chain_hasDerivWithinAt (I := I) g_RF Φ_fam
    t (le_of_lt ht.1) x v w _ _ h_metric h_push hQ'
  have h_ric := DifferentialGeometry.Geometry.Curvature.ricciTensor_pullback
    (I := I) (g_RF t) (Φ_fam t) x v w
  have h_lie :
      lieDerivMetric (I := I)
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) (W t) x v w =
        lieDerivMetric (I := I) (g_RF t) (Y t) ((Φ_fam t : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w) := by
    have h := Geometry.Metric.lie_derivative_metric_pullback_natural_under_diffeomorphism_pointwise
      (I := I) (g_RF t) (Φ_fam t) (W t) (W t).contMDiff (hPush t) x v w
    have hW :
        ({ toFun := (W t : ∀ x : M, TangentSpace I x)
           contMDiff_toFun := (W t).contMDiff } :
          Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) = W t :=
      ContMDiffSection.coe_inj rfl
    rw [hW] at h
    simpa [Y] using h
  have h_value :
      ((-2 : ℝ) * ricciTensor (I := I) (g_RF t) ((Φ_fam t : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + lieDerivMetric (I := I) (g_RF t) (Y t) ((Φ_fam t : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)) =
      Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) x v w := by
    rw [Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS_apply, ← h_ric, ← h_lie]
  have h_total' : HasDerivWithinAt
      (fun s : ℝ => (g_RF s).inner ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) x v w)
      (Set.Ici 0) t := by
    rw [← h_value]
    exact h_total
  have hcurve :
      (fun s : ℝ =>
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF s) (Φ_fam s)).inner x v w) =
      (fun s : ℝ => (g_RF s).inner ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w)) := by
    funext s
    exact DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner (I := I) (g_RF s) (Φ_fam s) x v w
  rwa [hcurve]

end Gauge

end DifferentialGeometry.RicciFlow.ShortTime.ConjugatingFlow
