module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.Regularity.PushforwardSmooth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
public import DifferentialGeometry.Geometry.Metric.LieDerivative.Naturality
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.InverseFamily
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.InverseFamilySmooth

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry.RicciFlow.Pullback

open Bundle Filter

open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
  [SigmaCompactSpace M] in
theorem Diffeomorph.pbMetric_symm
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M) :
    Diffeomorph.pullbackMetric
        (Diffeomorph.pullbackMetric g Φ) Φ.symm = g := by
  rw [Diffeomorph.pullbackMetric_trans, Φ.symm_trans_self,
    Diffeomorph.pullbackMetric_refl]

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [T2Space M]
  [BoundarylessManifold I M] in
theorem joint_symm_smooth
    (Ψ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hlocal : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Ψ_fam q.1 : M → M) q.2))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ((Ψ_fam q.1).symm : M → M) q.2) := by
  have hlocalOn : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Ψ_fam q.1 : M → M) q.2))
      (Set.univ ×ˢ (Set.univ : Set M)) := by
    simpa only [Set.univ_prod_univ] using hlocal.isLocalDiffeomorphOn Set.univ
  intro q
  have hOn := DifferentialGeometry.Analysis.ODE.contMDiffOn_inverseFamily
    (Φ := Ψ_fam) (U := Set.univ) hlocalOn q ⟨Set.mem_univ _, Set.mem_univ _⟩
  exact hOn.contMDiffAt (by simpa only [Set.univ_prod_univ] using Filter.univ_mem)

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [IsManifold I ∞ M]
  [SigmaCompactSpace M]
  [T2Space M]
  [BoundarylessManifold I M] in
theorem joint_symm_smoothOn
    (Ψ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)) (T : ℝ)
    (hlocal : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod I) ∞
      (fun q : ℝ × M => (q.1, (Ψ_fam q.1 : M → M) q.2))
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ((Ψ_fam q.1).symm : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) := by
  exact DifferentialGeometry.Analysis.ODE.contMDiffOn_inverseFamily
    (Φ := Ψ_fam) (U := Set.Ioo (0 : ℝ) T) hlocal

omit [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [SigmaCompactSpace M]
  [T2Space M]
  [BoundarylessManifold I M] in
theorem symm_gauge_velocity
    (Ψ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (W : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (T : ℝ)
    (hΨode : ∀ y : M, ∀ t ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
        (fun s : ℝ => (Ψ_fam s : M → M) y) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(W t ((Ψ_fam t : M → M) y)))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Ψ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hsymm_joint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => ((Ψ_fam q.1).symm : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) T) (x : M) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
      (fun s : ℝ => ((Ψ_fam s).symm : M → M) x)
      (Set.Ici (0 : ℝ)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (Diffeomorph.pushforward (Ψ_fam t).symm (W t)
          (((Ψ_fam t).symm : M → M) x))) := by
  exact DifferentialGeometry.Analysis.ODE.inverseFamily_hasMFDerivWithinAt
    (I := I) hΨode hjoint hsymm_joint x t ht

section Gauge

variable [CompactSpace M] [I.Boundaryless]

open DifferentialGeometry.RicciFlow.DeTurck

omit [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem gauge_velocity_refl
    (g g_bg : SmoothRiemannianMetric I M) (x : M) :
    Diffeomorph.pushforward (Diffeomorph.refl I M ∞)
        (deTurckVF (I := I)
          (Diffeomorph.pullbackMetric g (Diffeomorph.refl I M ∞)) g_bg) x =
      deTurckVF (I := I) g g_bg x := by
  rw [Diffeomorph.pullbackMetric_refl, Diffeomorph.pushforward_refl]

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
          (Diffeomorph.pushforward (Φ_fam t)
            (deTurckVF (I := I)
              (Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) g_bg)
            ((Φ_fam t : M → M) x))))
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (hgram_RF : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M =>
          DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_RF p.1) x₀ p.2 i j)
        (Set.Ioo (0 : ℝ) T ×ˢ
          (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ =>
          (Diffeomorph.pullbackMetric (g_RF s) (Φ_fam s)).inner x v w)
        (deTurckRicciRHS (I := I) g_bg
          (Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) x v w)
        (Set.Ici 0) t := by
  let W : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun s =>
    deTurckVF (I := I) (Diffeomorph.pullbackMetric (g_RF s) (Φ_fam s)) g_bg
  let hPush : ∀ s : ℝ,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun z : M => TotalSpace.mk' E (E := TangentSpace I) z
          (Diffeomorph.pushforward (Φ_fam s) (W s) z)) := fun s =>
    DifferentialGeometry.Analysis.ODE.flowFamily_pushforward_contMDiff (I := I) Φ_fam s
      (W s).contMDiff
  let Y : ℝ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := fun s =>
    ⟨Diffeomorph.pushforward (Φ_fam s) (W s), hPush s⟩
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
  have h_push := Geometry.Riemannian.Variation.flow_metric_pairing_hasDerivWithinAt (I := I) (g_RF t) Y T Φ_fam hYode hjoint
    t ht x v w
  obtain ⟨Q', hQ'⟩ := evalForm_joint (I := I) g_RF T Φ_fam hjoint hgram_RF
    t ht x v w
  have h_total := deTurck_evalForm_chain_hasDerivWithinAt (I := I) g_RF Φ_fam
    t (le_of_lt ht.1) x v w _ _ h_metric h_push hQ'
  have h_ric := DifferentialGeometry.Geometry.Curvature.ricciTensor_pullback
    (I := I) (g_RF t) (Φ_fam t) x v w
  have h_lie :
      lieDerivMetric (I := I)
          (Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) (W t) x v w =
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
      deTurckRicciRHS (I := I) g_bg
        (Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) x v w := by
    rw [deTurckRicciRHS_apply, ← h_ric, ← h_lie]
  have h_total' : HasDerivWithinAt
      (fun s : ℝ => (g_RF s).inner ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (deTurckRicciRHS (I := I) g_bg
        (Diffeomorph.pullbackMetric (g_RF t) (Φ_fam t)) x v w)
      (Set.Ici 0) t := by
    rw [← h_value]
    exact h_total
  have hcurve :
      (fun s : ℝ =>
        (Diffeomorph.pullbackMetric (g_RF s) (Φ_fam s)).inner x v w) =
      (fun s : ℝ => (g_RF s).inner ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w)) := by
    funext s
    exact Diffeomorph.pullbackMetric_inner (I := I) (g_RF s) (Φ_fam s) x v w
  rwa [hcurve]

end Gauge

end DifferentialGeometry.RicciFlow.Pullback
