module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.StrictParabolicity
public import DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.DiagonalChainRule
import all DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Defs

public section

open DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.Parabolic

open Bundle
open scoped Manifold ContDiff
open DifferentialGeometry

open DifferentialGeometry.Geometry.Metric.LieDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lieDerivMetric_chart_basis_contMDiffOn
    (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        lieDerivMetric (I := I) g W x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source := by
  classical
  intro x₀ hx₀
  have h_frame_on : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b))
        (chartAt H α).source := fun k => by
    have h := DifferentialGeometry.Geometry.Coordinates.Frame.chartAlphaFrame_section_contMDiffOn (I := I) α k
    exact h
  obtain ⟨S, hS_eq⟩ :=
    exists_contMDiffSection_eqOn_nhd
      (s := fun k : Fin (Module.finrank ℝ E) => fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b)
      (u := (chartAt H α).source) (p := x₀)
      h_frame_on ((chartAt H α).open_source) hx₀
  have hSk_smooth : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b ((S k) b : TangentSpace I b)) :=
    fun k => (S k).contMDiff
  have hW_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E b (W b : TangentSpace I b)) := W.contMDiff
  have hW_smooth' : ContMDiffOn I (I.prod 𝓘(ℝ, E))
      ((∞ : WithTop ℕ∞) + 1)
      (fun b : M => TotalSpace.mk' E b (W b : TangentSpace I b)) Set.univ := by
    have : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1)
        (fun b : M => TotalSpace.mk' E b (W b : TangentSpace I b)) := by simpa using hW_smooth
    exact this.contMDiffOn
  have h_LCWop : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun b : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
        b ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b)) Set.univ :=
    leviCivitaConnection_section_contMDiffOn_univ (I := I) g hW_smooth'
  have h_LCWS : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E
          (E := fun x : M => TangentSpace I x) b
          ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S k b))) := by
    intro k b
    have hop_at : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] E)
          (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)
          b ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b)) b :=
      h_LCWop.contMDiffAt (Filter.univ_mem)
    have hSk_at : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b ((S k) b : TangentSpace I b)) b := hSk_smooth k b
    exact ContMDiffAt.clm_bundle_apply
      (E₁ := fun x : M => TangentSpace I x)
      (E₂ := fun x : M => TangentSpace I x)
      (b := fun b : M => b)
      (ϕ := fun b => (leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b)
      (v := fun b => S k b)
      hop_at hSk_at
  have h_inner :
      ∀ {X Y : Π b : M, TangentSpace I b},
        ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun b : M => TotalSpace.mk' E b (X b : TangentSpace I b)) →
        ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
          (fun b : M => TotalSpace.mk' E b (Y b : TangentSpace I b)) →
        ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => g.inner b (X b) (Y b)) := by
    intro X Y hX hY
    have hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          b (g.inner b)) := g.contMDiff
    have hgX : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun b : M => TotalSpace.mk' (E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] ℝ) b (g.inner b (X b))) :=
      ContMDiff.clm_bundle_apply
        (E₁ := fun x : M => TangentSpace I x)
        (E₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
        (b := fun b : M => b)
        (ϕ := fun b => g.inner b) (v := fun b => X b) hg hX
    exact cotangentCov_pairing_contMDiff hgX hY
  have h_summand1 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => g.inner b
        ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S i b)) (S j b)) :=
    h_inner (h_LCWS i) (hSk_smooth j)
  have h_summand2 : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => g.inner b (S i b)
        ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S j b))) :=
    h_inner (hSk_smooth i) (h_LCWS j)
  have h_sum_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M =>
        g.inner b ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S i b)) (S j b)
        + g.inner b (S i b)
            ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S j b))) :=
    h_summand1.add h_summand2
  have h_cartan_pair : ∀ b : M,
      lieDerivMetric (I := I) g W b (S i b) (S j b) =
        g.inner b ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S i b)) (S j b)
        + g.inner b (S i b)
            ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S j b)) := by
    intro b
    exact DifferentialGeometry.Geometry.Metric.LieDerivative.cartan_formula_for_lie_deriv_metric
      (I := I) g W b (S i b) (S j b)
  have h_pair_S_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun b : M => lieDerivMetric (I := I) g W b (S i b) (S j b)) := by
    have h_congr : (fun b : M => lieDerivMetric (I := I) g W b (S i b) (S j b)) =
        (fun b : M =>
          g.inner b ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S i b)) (S j b)
          + g.inner b (S i b)
              ((leviCivitaConnection (I := I) g).toFun (fun b : M => W b) b (S j b))) :=
      funext h_cartan_pair
    rw [h_congr]; exact h_sum_smooth
  have h_pair_S_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M => lieDerivMetric (I := I) g W b (S i b) (S j b)) x₀ := h_pair_S_smooth x₀
  have h_chart_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => lieDerivMetric (I := I) g W x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)) x₀ := by
    refine h_pair_S_at.congr_of_eventuallyEq ?_
    filter_upwards [hS_eq] with b hb
    rw [hb i, hb j]
  exact h_chart_at.contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_chartFrameComponent_contMDiffOn
    (g : SmoothRiemannianMetric I M)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        ricciTensor (I := I) g x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source := by
  classical
  intro x₀ hx₀
  have h_frame_on : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun b : M => TotalSpace.mk' E b (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b))
        (chartAt H α).source := fun k => by
    have h := DifferentialGeometry.Geometry.Coordinates.Frame.chartAlphaFrame_section_contMDiffOn (I := I) α k
    exact h
  obtain ⟨S, hS_eq⟩ :=
    exists_contMDiffSection_eqOn_nhd
      (s := fun k : Fin (Module.finrank ℝ E) => fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k b)
      (u := (chartAt H α).source) (p := x₀)
      h_frame_on ((chartAt H α).open_source) hx₀
  have hSk_smooth : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun b : M => TotalSpace.mk' E b ((S k) b : TangentSpace I b))
        := fun k => (S k).contMDiff
  have h_scalar :
      ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun b : M => ricciTensor (I := I) g b ((S i) b) ((S j) b)) :=
    ricciTensor_pairing_contMDiff (I := I) g (hSk_smooth i) (hSk_smooth j)
  have h_scalar_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun b : M => ricciTensor (I := I) g b ((S i) b) ((S j) b)) x₀ := h_scalar x₀
  have h_chart_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x : M => ricciTensor (I := I) g x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)) x₀ := by
    refine h_scalar_at.congr_of_eventuallyEq ?_
    filter_upwards [hS_eq] with b hb
    rw [hb i, hb j]
  exact h_chart_at.contMDiffWithinAt

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem combine_smoothness_of_summands
    (g_bg g : SmoothRiemannianMetric I M)
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M =>
        deTurckRicciRHS (I := I) g_bg g x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source := by
  set W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I)
      (smoothRiemannianMetricToInfty (I := I) g)
      (smoothRiemannianMetricToInfty (I := I) g_bg) with hW_def
  have hRic : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => ricciTensor (I := I) g x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source :=
    ricciTensor_chartFrameComponent_contMDiffOn (I := I) g α i j
  have hLie : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x : M => lieDerivMetric (I := I) g W x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
      (chartAt H α).source :=
    lieDerivMetric_chart_basis_contMDiffOn (I := I) g W α i j
  have h_unfold : ∀ x : M,
      deTurckRicciRHS (I := I) g_bg g x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
        (-2 : ℝ) * (ricciTensor (I := I) g x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
          + lieDerivMetric (I := I) g W x
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) := by
    intro x
    change ((-2 : ℝ) • ricciTensor (I := I)
            (smoothRiemannianMetricToInfty (I := I) g) x +
          lieDerivMetricClm (I := I) g W x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) =
      (-2 : ℝ) * (ricciTensor (I := I) g x
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x))
        + lieDerivMetric (I := I) g W x
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
    rw [add_apply, add_apply,
      smul_apply, smul_apply,
      smul_eq_mul]
    rfl
  refine ContMDiffOn.congr ?_ (fun x _ => (h_unfold x).symm)
  exact ((contMDiffOn_const (c := (-2 : ℝ))).mul hRic).add hLie

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicciRHS_isSmoothQuasilinear [I.Boundaryless]
    (g_bg : SmoothRiemannianMetric I M) :
    QuasiLinear.IsSmoothQuasilinearMetricRHS (I := I)
      (deTurckRicciRHS (I := I) g_bg) := by
  refine ⟨?_, ?_⟩
  · intro g α i j
    exact combine_smoothness_of_summands (I := I) g_bg g α i j
  · intro g
    exact deTurckRicciRHS_isStrictlyParabolic_at_self g g_bg

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem evalFormTwoVar_diag_hasDerivWithinAt_deTurckRicciRHS_chainRule
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T : ℝ) (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hDT_deriv : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ y : M, ∀ a b : TangentSpace I y,
      HasDerivWithinAt (fun u : ℝ => (g_DT u).inner y a b)
        (deTurckRicciRHS (I := I) g_bg (g_DT s) y a b) (Set.Ici 0) s)
    (hΦ_orbit : ∀ x : M, ∀ s ∈ Set.Ioo (0 : ℝ) T,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => (Φ_fam u : M → M) x)
        (Set.Ici (0 : ℝ)) s
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (-(DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT s) g_bg ((Φ_fam s : M → M) x)))))
    (hΦ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
      (fun q : ℝ × M => (Φ_fam q.1 : M → M) q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.univ))
    (h_geom : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT t).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w))
        (- lieDerivMetric (I := I) (g_DT t) (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t)
    (h_joint : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      ∃ Q' : (ℝ × ℝ) →L[ℝ] ℝ,
        HasFDerivWithinAt (DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.evalFormTwoVar (I := I) g_DT Φ_fam x v w) Q'
          ((Set.Ici (0 : ℝ)) ×ˢ (Set.univ : Set ℝ)) (t, t)) :
    ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT s).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w))
        ( ((-2) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w)
            + lieDerivMetric (I := I) (g_DT t) (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))
          + (- lieDerivMetric (I := I) (g_DT t) (DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w)) )
        (Set.Ici 0) t := by
  intro t ht x v w
  let _ := hΦ_orbit; let _ := hΦ
  have h_push_moving := h_geom t ht x v w
  obtain ⟨Q', hQ'⟩ := h_joint t ht x v w
  have h_metric := hDT_deriv t ⟨ht.1.le, ht.2⟩ (Φ_fam t x)
    (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w)
  rw [deTurckRicciRHS_apply] at h_metric
  exact DifferentialGeometry.Geometry.Metric.Pullback.Evaluation.deTurck_evalForm_chain_hasDerivWithinAt
    (I := I) g_DT Φ_fam t ht.1.le x v w _ _ h_metric h_push_moving hQ'

end DifferentialGeometry.Analysis.Parabolic
