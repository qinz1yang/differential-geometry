module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.InverseFamily
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.InverseFamily
public import DifferentialGeometry.Geometry.Metric.DeTurck.HarmonicMapTension

public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.ShortTime.ConjugatingFlow

open DifferentialGeometry.Geometry.Metric.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [SigmaCompactSpace M] in
omit [CompactSpace M] in
theorem harmonic_map_flow_inverse_metric_has_deTurck_derivative
    (g_RF : ℝ → SmoothRiemannianMetric I M)
    (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Ψ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hRF_deriv : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y : M,
      ∀ a b : TangentSpace I y,
      HasDerivWithinAt (fun u : ℝ => (g_RF u).inner y a b)
        ((-2 : ℝ) * ricciTensor (I := I) (g_RF s) y a b) (Set.Ici 0) s)
    (hHMF : ∀ x : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => (Ψ_fam s : M → M) x) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (diffeoTension (I := I) (g_RF t) g_bg (Ψ_fam t)
            ((Ψ_fam t : M → M) x))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Ψ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hsymm_joint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ((Ψ_fam q.1).symm : M → M) q.2)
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
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF s) (Ψ_fam s).symm).inner x v w)
        (Analysis.Parabolic.DeTurckRicci.RHS.deTurckRicciRHS (I := I) g_bg
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF t) (Ψ_fam t).symm) x v w)
        (Set.Ici 0) t := by
  let W : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun s =>
    deTurckVF (I := I)
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g_RF s) (Ψ_fam s).symm) g_bg
  refine ricci_pullback (I := I) g_RF g_bg T (fun s => (Ψ_fam s).symm)
    hRF_deriv ?_ hsymm_joint hgram_RF
  intro x t ht
  exact DifferentialGeometry.Analysis.ODE.inverseFamily_hasMFDerivWithinAt
    (I := I) (Φ := Ψ_fam) (W := W) (fun y t ht => by
      simpa only [W] using
        harmonic_map_flow_has_negative_deTurck_velocity (I := I) g_RF g_bg T Ψ_fam hHMF y t ht)
    hjoint hsymm_joint x t ht

end DifferentialGeometry.RicciFlow.ShortTime.ConjugatingFlow

end
