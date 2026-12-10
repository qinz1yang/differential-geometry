module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Topology.Constructions.SumProd
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisBracket
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Variation.Coordinates




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Geodesic.Equation

def IsSmoothVariation
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : ℝ → ℝ → M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) I (8 : ℕ) (fun p : ℝ × ℝ => f p.1 p.2)


omit [NeZero (Module.finrank ℝ E)] in
def chartCoordCLM (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord i |>.toContinuousLinearMap

omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma chartCoordCLM_apply (i : Fin (Module.finrank ℝ E)) (v : E) :
    chartCoordCLM (E := E) i v = chartCoord (E := E) i v := rfl

omit [NeZero (Module.finrank ℝ E)] in
lemma hasDerivAt_chartCoord {P : ℝ → E} {P' : E} {s : ℝ} (hP : HasDerivAt P P' s)
    (i : Fin (Module.finrank ℝ E)) :
    HasDerivAt (fun u => chartCoord (E := E) i (P u)) (chartCoord (E := E) i P') s := by
  have h := (chartCoordCLM (E := E) i).hasFDerivAt.comp_hasDerivAt s hP
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)

variable [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma partial_snd_apply_one (G : ℝ × ℝ → E) (u t : ℝ)
    (h : DifferentiableAt ℝ G (u, t)) :
    fderiv ℝ (fun v : ℝ => G (u, v)) t (1 : ℝ) = fderiv ℝ G (u, t) (0, 1) := by
  have hcomp : (fun v : ℝ => G (u, v)) = G ∘ (fun v : ℝ => (u, v)) := rfl
  have hincl : HasFDerivAt (fun v : ℝ => (u, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right u t
  have hG : HasFDerivAt G (fderiv ℝ G (u, t)) (u, t) := h.hasFDerivAt
  have hch := hG.comp t hincl
  rw [hcomp, hch.fderiv]
  simp [ContinuousLinearMap.inr]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma partial_fst_apply_one (G : ℝ × ℝ → E) (s v : ℝ)
    (h : DifferentiableAt ℝ G (s, v)) :
    fderiv ℝ (fun u : ℝ => G (u, v)) s (1 : ℝ) = fderiv ℝ G (s, v) (1, 0) := by
  have hcomp : (fun u : ℝ => G (u, v)) = G ∘ (fun u : ℝ => (u, v)) := rfl
  have hincl : HasFDerivAt (fun u : ℝ => (u, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s v
  have hG : HasFDerivAt G (fderiv ℝ G (s, v)) (s, v) := h.hasFDerivAt
  have hch := hG.comp s hincl
  rw [hcomp, hch.fderiv]
  simp [ContinuousLinearMap.inl]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma deriv_jointFderiv_snd (G : ℝ × ℝ → E) (s t : ℝ)
    (hG : ContDiffAt ℝ 2 G (s, t)) :
    deriv (fun u : ℝ => fderiv ℝ G (u, t) (0, 1)) s
      = fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1) := by
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (s, t) := hG.fderiv_right (le_refl _)
  have hgdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) := hg.differentiableAt one_ne_zero
  have hincl : HasFDerivAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s t
  have hcomp : HasFDerivAt (fun u : ℝ => fderiv ℝ G (u, t))
      ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s :=
    hgdiff.hasFDerivAt.comp s hincl
  set L : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((0, 1) : ℝ × ℝ) with hL
  have hcomp2 : HasFDerivAt (fun u : ℝ => L (fderiv ℝ G (u, t)))
      (L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) s :=
    L.hasFDerivAt.comp s hcomp
  have hderiv : HasDerivAt (fun u : ℝ => L (fderiv ℝ G (u, t)))
      ((L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ))) 1) s :=
    hcomp2.hasDerivAt
  have heq : (fun u : ℝ => L (fderiv ℝ G (u, t))) =
      (fun u : ℝ => fderiv ℝ G (u, t) (0, 1)) := rfl
  rw [heq] at hderiv
  rw [hderiv.deriv]
  simp [hL, ContinuousLinearMap.inl]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma deriv_jointFderiv_fst (G : ℝ × ℝ → E) (s t : ℝ)
    (hG : ContDiffAt ℝ 2 G (s, t)) :
    deriv (fun v : ℝ => fderiv ℝ G (s, v) (1, 0)) t
      = fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0) := by
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (s, t) := hG.fderiv_right (le_refl _)
  have hgdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) := hg.differentiableAt one_ne_zero
  have hincl : HasFDerivAt (fun v : ℝ => (s, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right s t
  have hcomp : HasFDerivAt (fun v : ℝ => fderiv ℝ G (s, v))
      ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
    hgdiff.hasFDerivAt.comp t hincl
  set L : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ) with hL
  have hcomp2 : HasFDerivAt (fun v : ℝ => L (fderiv ℝ G (s, v)))
      (L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) t :=
    L.hasFDerivAt.comp t hcomp
  have hderiv : HasDerivAt (fun v : ℝ => L (fderiv ℝ G (s, v)))
      ((L.comp ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1) t :=
    hcomp2.hasDerivAt
  have heq : (fun v : ℝ => L (fderiv ℝ G (s, v))) =
      (fun v : ℝ => fderiv ℝ G (s, v) (1, 0)) := rfl
  rw [heq] at hderiv
  rw [hderiv.deriv]
  simp [hL, ContinuousLinearMap.inr]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eventually_diff_along_fst (G : ℝ × ℝ → E) (s t : ℝ)
    (hG : ContDiffAt ℝ 2 G (s, t)) :
    ∀ᶠ u in nhds s, DifferentiableAt ℝ G (u, t) := by
  have hC1 : ContDiffAt ℝ 1 G (s, t) := hG.of_le one_le_two
  have hdiffG : ∀ᶠ p in nhds (s, t), DifferentiableAt ℝ G p :=
    (hC1.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt one_ne_zero)
  have hcont : Continuous (fun u : ℝ => (u, t)) := by continuity
  have h2 : Filter.Tendsto (fun u : ℝ => (u, t)) (nhds s) (nhds (s, t)) := by
    change ContinuousAt (fun u : ℝ => (u, t)) s
    exact hcont.continuousAt
  exact h2.eventually hdiffG

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma eventually_diff_along_snd (G : ℝ × ℝ → E) (s t : ℝ)
    (hG : ContDiffAt ℝ 2 G (s, t)) :
    ∀ᶠ v in nhds t, DifferentiableAt ℝ G (s, v) := by
  have hC1 : ContDiffAt ℝ 1 G (s, t) := hG.of_le one_le_two
  have hdiffG : ∀ᶠ p in nhds (s, t), DifferentiableAt ℝ G p :=
    (hC1.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt one_ne_zero)
  have hcont : Continuous (fun v : ℝ => (s, v)) := by continuity
  have h2 : Filter.Tendsto (fun v : ℝ => (s, v)) (nhds t) (nhds (s, t)) := by
    change ContinuousAt (fun v : ℝ => (s, v)) t
    exact hcont.continuousAt
  exact h2.eventually hdiffG

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma deriv_partialFderiv_snd (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    deriv (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (s, t) (1, 0) (0, 1) := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hev : (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ))
      =ᶠ[nhds s] (fun u : ℝ => fderiv ℝ G (u, t) (0, 1)) := by
    filter_upwards [eventually_diff_along_fst G s t hF] with u hu
    have hFv : (fun v : ℝ => F u v) = (fun v : ℝ => G (u, v)) := rfl
    rw [hFv]; exact partial_snd_apply_one G u t hu
  rw [hev.deriv_eq]
  exact deriv_jointFderiv_snd G s t hF

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma deriv_partialFderiv_fst (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    deriv (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (s, t) (0, 1) (1, 0) := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hev : (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ))
      =ᶠ[nhds t] (fun v : ℝ => fderiv ℝ G (s, v) (1, 0)) := by
    filter_upwards [eventually_diff_along_snd G s t hF] with v hv
    have hFu : (fun u : ℝ => F u v) = (fun u : ℝ => G (u, v)) := rfl
    rw [hFu]; exact partial_fst_apply_one G s v hv
  rw [hev.deriv_eq]
  exact deriv_jointFderiv_fst G s t hF

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma mixed_partialFderiv_comm (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    deriv (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s
      = deriv (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t := by
  rw [deriv_partialFderiv_snd F s t hF, deriv_partialFderiv_fst F s t hF]
  have hsymm : IsSymmSndFDerivAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t) := by
    refine ContDiffAt.isSymmSndFDerivAt hF ?_
    rw [minSmoothness_of_isRCLikeNormedField]
  exact hsymm (1, 0) (0, 1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private lemma chartPulled_contDiffAt
    (f : ℝ → ℝ → M) (hf : IsSmoothVariation (I := I) f) (s t : ℝ) :
    ContDiffAt ℝ 2
      (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t) := by
  have hext : ContMDiffAt I 𝓘(ℝ, E) (8 : ℕ) (extChartAt I (f s t)) (f s t) :=
    (contMDiffAt_extChartAt (I := I) (x := f s t)).of_le (by exact_mod_cast le_top)
  have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (8 : ℕ)
      (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t) :=
    hext.comp (s, t) hf.contMDiffAt
  have key : ContDiffAt ℝ (8 : ℕ)
      (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t) := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hcomp
  exact key.of_le (by exact_mod_cast (by norm_num : (2 : ℕ) ≤ 8))

omit [InnerProductSpace ℝ E] [T2Space M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem commute_ds_dt_fixed_chart_of_contDiffAt_two
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (s t : ℝ)
    (hF2 : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t)) :
    chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u t)
      (fun u : ℝ => fderiv ℝ (fun v : ℝ => extChartAt I (f s t) (f u v)) t (1 : ℝ)) s
    = chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f s v)
      (fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I (f s t) (f u v)) s (1 : ℝ)) t := by
  classical
  set α : M := f s t with hα
  set F : ℝ → ℝ → E := fun u v => extChartAt I α (f u v) with hF_def
  rw [ParallelTransport.chartCovDerivAlong_def, ParallelTransport.chartCovDerivAlong_def]
  have hsec :
      deriv (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s
        = deriv (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t :=
    mixed_partialFderiv_comm F s t hF2
  have hcurveL : chartCurve (I := I) α (fun u : ℝ => f u t) s = F s t := rfl
  have hcurveR : chartCurve (I := I) α (fun v : ℝ => f s v) t = F s t := rfl
  have hXL : (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s
      = fderiv ℝ (fun v : ℝ => F s v) t (1 : ℝ) := rfl
  have hXR : (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t
      = fderiv ℝ (fun u : ℝ => F u t) s (1 : ℝ) := rfl
  have hvelL : deriv (chartCurve (I := I) α (fun u : ℝ => f u t)) s
      = fderiv ℝ (fun u : ℝ => F u t) s (1 : ℝ) := by
    rw [← fderiv_apply_one_eq_deriv]; rfl
  have hvelR : deriv (chartCurve (I := I) α (fun v : ℝ => f s v)) t
      = fderiv ℝ (fun v : ℝ => F s v) t (1 : ℝ) := by
    rw [← fderiv_apply_one_eq_deriv]; rfl
  have hChristoffel :
      chartChristoffelContraction (I := I) g α
          (deriv (chartCurve (I := I) α (fun u : ℝ => f u t)) s)
          ((fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ)) s)
          (chartCurve (I := I) α (fun u : ℝ => f u t) s)
        = chartChristoffelContraction (I := I) g α
          (deriv (chartCurve (I := I) α (fun v : ℝ => f s v)) t)
          ((fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ)) t)
          (chartCurve (I := I) α (fun v : ℝ => f s v) t) := by
    rw [hvelL, hcurveL, hXL, hvelR, hcurveR, hXR]
    exact chartChristoffelContraction_symm (I := I) g α
      (fderiv ℝ (fun u : ℝ => F u t) s (1 : ℝ))
      (fderiv ℝ (fun v : ℝ => F s v) t (1 : ℝ)) (F s t)
  rw [hsec, hChristoffel]

omit [InnerProductSpace ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem commute_ds_dt_fixed_chart
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f)
    (s t : ℝ) :
    chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u t)
      (fun u : ℝ => fderiv ℝ (fun v : ℝ => extChartAt I (f s t) (f u v)) t (1 : ℝ)) s
    = chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f s v)
      (fun v : ℝ => fderiv ℝ (fun u : ℝ => extChartAt I (f s t) (f u v)) s (1 : ℝ)) t :=
  commute_ds_dt_fixed_chart_of_contDiffAt_two (I := I) g f s t
    (chartPulled_contDiffAt (I := I) f hf s t)

section FixedChartCurvatureHelpers

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma hasDerivAt_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (α : M)
    {P Q R : ℝ → E} {P' Q' R' : E} {s : ℝ}
    (hP : HasDerivAt P P' s) (hQ : HasDerivAt Q Q' s) (hR : HasDerivAt R R' s)
    (hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (R s)) :
    HasDerivAt (fun u => chartChristoffelContraction (I := I) g α (P u) (Q u) (R u))
      (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (R s) R') *
              chartCoord (E := E) i (P s) * chartCoord (E := E) j (Q s)
            + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (R s) *
              chartCoord (E := E) i P' * chartCoord (E := E) j (Q s)
            + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (R s) *
              chartCoord (E := E) i (P s) * chartCoord (E := E) j Q')) •
          DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k) s := by
  classical
  have hfun : (fun u => chartChristoffelContraction (I := I) g α (P u) (Q u) (R u))
      = fun u => ∑ k : Fin (Module.finrank ℝ E),
          (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (R u) *
              chartCoord (E := E) i (P u) * chartCoord (E := E) j (Q u)) •
            DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
    funext u; rw [chartChristoffelContraction_def]
  rw [hfun]
  apply HasDerivAt.fun_sum
  intro k _
  apply HasDerivAt.smul_const
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have hΓc : HasDerivAt (fun u => ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (R u))
      (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (R s) R') s := by
    have h := (hΓ i j k).hasFDerivAt.comp_hasDerivAt s hR
    exact h
  have hPi : HasDerivAt (fun u => chartCoord (E := E) i (P u)) (chartCoord (E := E) i P') s :=
    hasDerivAt_chartCoord hP i
  have hQj : HasDerivAt (fun u => chartCoord (E := E) j (Q u)) (chartCoord (E := E) j Q') s :=
    hasDerivAt_chartCoord hQ j
  have h12 := hΓc.mul hPi
  have h123 := h12.mul hQj
  have hval :
      (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (R s) R') *
            chartCoord (E := E) i (P s) * chartCoord (E := E) j (Q s)
          + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (R s) *
            chartCoord (E := E) i P' * chartCoord (E := E) j (Q s)
          + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (R s) *
            chartCoord (E := E) i (P s) * chartCoord (E := E) j Q'
        = ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (R s) R') *
              chartCoord (E := E) i (P s)
            + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (R s) * chartCoord (E := E) i P') *
            chartCoord (E := E) j (Q s)
          + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (R s) * chartCoord (E := E) i (P s) *
            chartCoord (E := E) j Q' := by ring
  rw [hval]
  exact h123

end FixedChartCurvatureHelpers

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_fderiv_slice_fst {G : ℝ × ℝ → E} {s t : ℝ}
    (hG : ContDiffAt ℝ 2 G (s, t)) (w : ℝ × ℝ) :
    HasDerivAt (fun u : ℝ => fderiv ℝ G (u, t) w)
      (fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) w) s := by
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (s, t) := hG.fderiv_right (le_refl _)
  have hgdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) := hg.differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun u : ℝ => fderiv ℝ G (u, t))
      ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s :=
    hgdiff.hasFDerivAt.comp s (hasFDerivAt_prodMk_left s t)
  let L : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E w
  have h := L.hasFDerivAt.comp s hcomp
  have hd := h.hasDerivAt
  change HasDerivAt (fun u : ℝ => (fderiv ℝ G (u, t)) w)
    (((fderiv ℝ (fderiv ℝ G) (s, t)) (1, 0)) w) s at hd
  exact hd

private lemma hasDerivAt_fderiv_slice_snd {G : ℝ × ℝ → E} {s t : ℝ}
    (hG : ContDiffAt ℝ 2 G (s, t)) (w : ℝ × ℝ) :
    HasDerivAt (fun v : ℝ => fderiv ℝ G (s, v) w)
      (fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) w) t := by
  have hg : ContDiffAt ℝ 1 (fderiv ℝ G) (s, t) := hG.fderiv_right (le_refl _)
  have hgdiff : DifferentiableAt ℝ (fderiv ℝ G) (s, t) := hg.differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun v : ℝ => fderiv ℝ G (s, v))
      ((fderiv ℝ (fderiv ℝ G) (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
    hgdiff.hasFDerivAt.comp t (hasFDerivAt_prodMk_right s t)
  let L : (ℝ × ℝ →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E w
  have h := L.hasFDerivAt.comp t hcomp
  have hd := h.hasDerivAt
  change HasDerivAt (fun v : ℝ => (fderiv ℝ G (s, v)) w)
    (((fderiv ℝ (fderiv ℝ G) (s, t)) (0, 1)) w) t at hd
  exact hd

lemma hasDerivAt_partial_snd (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    HasDerivAt (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (s, t) (1, 0) (0, 1)) s := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hbase : HasDerivAt (fun u : ℝ => fderiv ℝ G (u, t) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1)) s :=
    hasDerivAt_fderiv_slice_fst hF (0, 1)
  have hC1 : ContDiffAt ℝ 1 G (s, t) := hF.of_le one_le_two
  have hdiffG : ∀ᶠ p in nhds (s, t), DifferentiableAt ℝ G p :=
    (hC1.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt one_ne_zero)
  have htend : Tendsto (fun u : ℝ => (u, t)) (nhds s) (nhds (s, t)) := by
    have hincl : HasFDerivAt (fun u : ℝ => (u, t))
      (ContinuousLinearMap.inl ℝ ℝ ℝ) s := hasFDerivAt_prodMk_left s t
    exact hincl.continuousAt.tendsto
  have hev : (fun u : ℝ => fderiv ℝ (fun v : ℝ => F u v) t (1 : ℝ))
      =ᶠ[nhds s] (fun u : ℝ => fderiv ℝ G (u, t) (0, 1)) := by
    filter_upwards [htend.eventually hdiffG] with u hu
    have hFv : (fun v : ℝ => F u v) = (fun v : ℝ => G (u, v)) := rfl
    rw [hFv]
    exact partial_snd_apply_one G u t hu
  exact hbase.congr_of_eventuallyEq hev

lemma hasDerivAt_slice_fst (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    HasDerivAt (fun u : ℝ => F u t)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t) (1, 0)) s := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hincl : HasFDerivAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s :=
    hasFDerivAt_prodMk_left s t
  have hGd : HasFDerivAt G (fderiv ℝ G (s, t)) (s, t) := hF.hasFDerivAt
  have hcomp : HasFDerivAt (G ∘ fun u : ℝ => (u, t))
      ((fderiv ℝ G (s, t)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ)) s :=
    hGd.comp s hincl
  have := hcomp.hasDerivAt
  have hFeq : (fun u : ℝ => F u t) = (fun u : ℝ => G (u, t)) := rfl
  rw [hFeq]
  refine (this.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  simp [ContinuousLinearMap.inl]

lemma hasDerivAt_slice_snd (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : DifferentiableAt ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    HasDerivAt (fun v : ℝ => F s v)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (s, t) (0, 1)) t := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hincl : HasFDerivAt (fun v : ℝ => (s, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right s t
  have hGd : HasFDerivAt G (fderiv ℝ G (s, t)) (s, t) := hF.hasFDerivAt
  have hcomp : HasFDerivAt (G ∘ fun v : ℝ => (s, v))
      ((fderiv ℝ G (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)) t :=
    hGd.comp t hincl
  have := hcomp.hasDerivAt
  have hFeq : (fun v : ℝ => F s v) = (fun v : ℝ => G (s, v)) := rfl
  rw [hFeq]
  refine (this.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  simp [ContinuousLinearMap.inr]

lemma hasDerivAt_partial_fst (F : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => F p.1 p.2) (s, t)) :
    HasDerivAt (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2)) (s, t) (0, 1) (1, 0)) t := by
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => F p.1 p.2 with hG_def
  have hbase : HasDerivAt (fun v : ℝ => fderiv ℝ G (s, v) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0)) t :=
    hasDerivAt_fderiv_slice_snd hF (1, 0)
  have hC1 : ContDiffAt ℝ 1 G (s, t) := hF.of_le one_le_two
  have hdiffG : ∀ᶠ p in nhds (s, t), DifferentiableAt ℝ G p :=
    (hC1.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt one_ne_zero)
  have htend : Tendsto (fun v : ℝ => (s, v)) (nhds t) (nhds (s, t)) := by
    have hincl : HasFDerivAt (fun v : ℝ => (s, v))
      (ContinuousLinearMap.inr ℝ ℝ ℝ) t := hasFDerivAt_prodMk_right s t
    exact hincl.continuousAt.tendsto
  have hev : (fun v : ℝ => fderiv ℝ (fun u : ℝ => F u v) s (1 : ℝ))
      =ᶠ[nhds t] (fun v : ℝ => fderiv ℝ G (s, v) (1, 0)) := by
    filter_upwards [htend.eventually hdiffG] with v hv
    have hFu : (fun u : ℝ => F u v) = (fun u : ℝ => G (u, v)) := rfl
    rw [hFu]
    exact partial_fst_apply_one G s v hv
  exact hbase.congr_of_eventuallyEq hev

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
lemma chartChristoffel_differentiableAt_self
    (g : SmoothRiemannianMetric I M) (α : M) (i j k : Fin (Module.finrank ℝ E)) :
    DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (extChartAt I α α) := by
  have hx_target : extChartAt I α α ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source (mem_extChartAt_source (I := I) α)
  have hx_int : extChartAt I α α ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α hx_target
  have hcd : ContDiffOn ℝ ∞ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k)
      (interior (extChartAt I α).target) :=
    chartChristoffel_contDiffOn_interior (I := I) g α i j k
  have hat : ContDiffAt ℝ ∞ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (extChartAt I α α) :=
    hcd.contDiffAt (isOpen_interior.mem_nhds hx_int)
  exact hat.differentiableAt (by decide)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma innerW_eq (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (t : ℝ) :
    (fun u => chartCovDerivAlong (I := I) g α (fun v : ℝ => f u v) (fun v : ℝ => Y u v) t)
      = fun u => fderiv ℝ (fun v : ℝ => Y u v) t (1 : ℝ)
          + chartChristoffelContraction (I := I) g α
              (fderiv ℝ (fun v : ℝ => extChartAt I α (f u v)) t (1 : ℝ))
              (Y u t)
              (extChartAt I α (f u t)) := by
  funext u
  rw [ParallelTransport.chartCovDerivAlong_def]
  rfl

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma hasDerivAt_innerW
    (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t))
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Y p.1 p.2) (s, t))
    (hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (extChartAt I α (f s t))) :
    HasDerivAt
      (fun u => chartCovDerivAlong (I := I) g α (fun v : ℝ => f u v) (fun v : ℝ => Y u v) t)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (1, 0) (0, 1)
        + (∑ k : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (extChartAt I α (f s t))
                    (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t) (1, 0))) *
                  chartCoord (E := E) i (fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ))
                  * chartCoord (E := E) j (Y s t)
                + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (extChartAt I α (f s t)) *
                  chartCoord (E := E) i
                    (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2))) (s, t) (1, 0)
                      (0, 1))
                  * chartCoord (E := E) j (Y s t)
                + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (extChartAt I α (f s t)) *
                  chartCoord (E := E) i (fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ))
                  * chartCoord (E := E) j (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (1, 0)))) •
              DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)) s := by
  rw [innerW_eq]
  have hterm1 : HasDerivAt (fun u => fderiv ℝ (fun v : ℝ => Y u v) t (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (1, 0) (0, 1)) s :=
    hasDerivAt_partial_snd Y s t hY
  have hP : HasDerivAt (fun u => fderiv ℝ (fun v : ℝ => extChartAt I α (f u v)) t (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2))) (s, t) (1, 0) (0, 1)) s :=
    hasDerivAt_partial_snd (fun u v => extChartAt I α (f u v)) s t hF
  have hQ : HasDerivAt (fun u => Y u t)
      (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (1, 0)) s :=
    hasDerivAt_slice_fst Y s t (hY.differentiableAt two_ne_zero)
  have hR : HasDerivAt (fun u => extChartAt I α (f u t))
      (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t) (1, 0)) s :=
    hasDerivAt_slice_fst (fun u v => extChartAt I α (f u v)) s t (hF.differentiableAt two_ne_zero)
  have hRs : (fun u => extChartAt I α (f u t)) s = extChartAt I α (f s t) := rfl
  have hΓ' : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) ((fun u => extChartAt I α (f u t)) s)
        := hΓ
  have hterm2 := hasDerivAt_chartChristoffelContraction (I := I) g α hP hQ hR hΓ'
  exact hterm1.add hterm2

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma nabla_s_nabla_t_eq
    (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ) :
    chartCovDerivAlong (I := I) g α (fun u : ℝ => f u t)
        (fun u => chartCovDerivAlong (I := I) g α (fun v : ℝ => f u v) (fun v : ℝ => Y u v) t) s
      = deriv (fun u => chartCovDerivAlong (I := I) g α (fun v : ℝ => f u v)
              (fun v : ℝ => Y u v) t) s
        + chartChristoffelContraction (I := I) g α
            (fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ))
            (chartCovDerivAlong (I := I) g α (fun v : ℝ => f s v) (fun v : ℝ => Y s v) t)
            (extChartAt I α (f s t)) := by
  rw [ParallelTransport.chartCovDerivAlong_def]
  rfl

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma hasDerivAt_innerW_snd
    (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t))
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Y p.1 p.2) (s, t))
    (hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (extChartAt I α (f s t))) :
    HasDerivAt
      (fun v => chartCovDerivAlong (I := I) g α (fun u : ℝ => f u v) (fun u : ℝ => Y u v) s)
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (0, 1) (1, 0)
        + (∑ k : Fin (Module.finrank ℝ E),
            (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
              ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) (extChartAt I α (f s t))
                    (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t) (0, 1))) *
                  chartCoord (E := E) i (fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ))
                  * chartCoord (E := E) j (Y s t)
                + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (extChartAt I α (f s t)) *
                  chartCoord (E := E) i
                    (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2))) (s, t) (0, 1)
                      (1, 0))
                  * chartCoord (E := E) j (Y s t)
                + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k (extChartAt I α (f s t)) *
                  chartCoord (E := E) i (fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ))
                  * chartCoord (E := E) j (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (0, 1)))) •
              DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)) t := by
  have hinnerW_eq : (fun v => chartCovDerivAlong (I := I) g α (fun u : ℝ => f u v)
        (fun u : ℝ => Y u v) s)
      = fun v => fderiv ℝ (fun u : ℝ => Y u v) s (1 : ℝ)
          + chartChristoffelContraction (I := I) g α
              (fderiv ℝ (fun u : ℝ => extChartAt I α (f u v)) s (1 : ℝ))
              (Y s v)
              (extChartAt I α (f s v)) := by
    funext v; rw [ParallelTransport.chartCovDerivAlong_def]; rfl
  rw [hinnerW_eq]
  have hterm1 : HasDerivAt (fun v => fderiv ℝ (fun u : ℝ => Y u v) s (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (0, 1) (1, 0)) t :=
    Coordinates.hasDerivAt_partial_fst Y s t hY
  have hP : HasDerivAt (fun v => fderiv ℝ (fun u : ℝ => extChartAt I α (f u v)) s (1 : ℝ))
      (fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2))) (s, t) (0, 1) (1, 0)) t :=
    Coordinates.hasDerivAt_partial_fst (fun u v => extChartAt I α (f u v)) s t hF
  have hQ : HasDerivAt (fun v => Y s v)
      (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (0, 1)) t :=
    Coordinates.hasDerivAt_slice_snd Y s t (hY.differentiableAt two_ne_zero)
  have hR : HasDerivAt (fun v => extChartAt I α (f s v))
      (fderiv ℝ (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) (s, t) (0, 1)) t :=
    Coordinates.hasDerivAt_slice_snd (fun u v => extChartAt I α (f u v)) s t
      (hF.differentiableAt two_ne_zero)
  have hΓ' : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) ((fun v => extChartAt I α (f s v)) t)
        := hΓ
  have hterm2 := hasDerivAt_chartChristoffelContraction (I := I) g α hP hQ hR hΓ'
  exact hterm1.add hterm2

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma nabla_t_nabla_s_eq
    (g : SmoothRiemannianMetric I M) (α : M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ) :
    chartCovDerivAlong (I := I) g α (fun v : ℝ => f s v)
        (fun v => chartCovDerivAlong (I := I) g α (fun u : ℝ => f u v) (fun u : ℝ => Y u v) s) t
      = deriv (fun v => chartCovDerivAlong (I := I) g α (fun u : ℝ => f u v)
              (fun u : ℝ => Y u v) s) t
        + chartChristoffelContraction (I := I) g α
            (fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ))
            (chartCovDerivAlong (I := I) g α (fun u : ℝ => f u t) (fun u : ℝ => Y u t) s)
            (extChartAt I α (f s t)) := by
  rw [ParallelTransport.chartCovDerivAlong_def]; rfl

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma fderiv_eq_sum_partialDeriv (u : E → ℝ) (y v : E) :
    fderiv ℝ u y v =
      ∑ k : Fin (Module.finrank ℝ E),
        chartCoord (E := E) k v * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k u y := by
  classical
  have hv : v = ∑ k : Fin (Module.finrank ℝ E),
      chartCoord (E := E) k v • (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
    conv_lhs => rw [← (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).sum_repr v]
    rfl
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, smul_eq_mul]
  rfl

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartCoord_basis (b s : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) s (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E b) = if b = s then 1 else 0 := by
  rw [chartCoord]; exact (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr_self_apply b s

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma chartCoord_sum_smul_basis (c : Fin (Module.finrank ℝ E) → ℝ)
    (s : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) s (∑ m, c m • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E m) = c s := by
  classical
  rw [← chartCoordCLM_apply, map_sum]
  rw [Finset.sum_eq_single s]
  · rw [map_smul, chartCoordCLM_apply, chartCoord_basis, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro b _ hb
    rw [map_smul, chartCoordCLM_apply, chartCoord_basis, ite_eq_right hb, smul_eq_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma chartCoord_chartChristoffelContraction
    (g : SmoothRiemannianMetric I M) (x : M) (v w y : E) (l : Fin (Module.finrank ℝ E)) :
    chartCoord (E := E) l (chartChristoffelContraction (I := I) g x v w y)
      = ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y *
            chartCoord (E := E) i v * chartCoord (E := E) j w := by
  classical
  rw [chartChristoffelContraction_def]
  rw [Coordinates.chartCoord_sum_smul_basis (E := E)
      (fun l => ∑ i, ∑ j, ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y *
        chartCoord (E := E) i v * chartCoord (E := E) j w) l]

omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] [BoundarylessManifold I M] in
lemma partialDeriv_chartChristoffel_symm
    (g : SmoothRiemannianMetric I M) (x : M) (i j l d : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l) y
      = DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g x j i l) y := by
  have hfun : ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l = ChartBridge.Christoffel.chartChristoffel (I := I) g x j i l := by
    funext y'; exact ChartBridge.chartChristoffel_symm (I := I) g x i j l y'
  rw [hfun]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma curvPart_eq_chartRiemannCLM
    (g : SmoothRiemannianMetric I M) (x : M) (D₁ D₂ Yv : E) :
    (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j k) (extChartAt I x x) D₁) *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv
            - (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j k) (extChartAt I x x) D₂) *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv)) •
          DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
      + (chartChristoffelContraction (I := I) g x D₁
            (chartChristoffelContraction (I := I) g x D₂ Yv (extChartAt I x x))
            (extChartAt I x x)
          - chartChristoffelContraction (I := I) g x D₂
            (chartChristoffelContraction (I := I) g x D₁ Yv (extChartAt I x x))
            (extChartAt I x x))
      = DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x
          (chartRiemannCLM (I := I) g x
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm D₁)
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm D₂)
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm Yv)) := by
  classical
  set y₀ : E := extChartAt I x x with hy₀
  set d₁ : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i D₁ with hd₁
  set d₂ : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i D₂ with hd₂
  set yc : Fin (Module.finrank ℝ E) → ℝ := fun i => chartCoord (E := E) i Yv with hyc
  have hfd₁ : ∀ i j k, fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j k) y₀ D₁
      = ∑ d, d₁ d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j k) y₀ :=
    fun i j k => Coordinates.fderiv_eq_sum_partialDeriv _ y₀ D₁
  have hfd₂ : ∀ i j k, fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j k) y₀ D₂
      = ∑ d, d₂ d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j k) y₀ :=
    fun i j k => Coordinates.fderiv_eq_sum_partialDeriv _ y₀ D₂
  have hAA₁ : chartChristoffelContraction (I := I) g x D₁
        (chartChristoffelContraction (I := I) g x D₂ Yv y₀) y₀
      = ∑ l, (∑ i, ∑ j, ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y₀ * d₁ i *
          (∑ p, ∑ q, ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q)) •
          DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E l := by
    rw [chartChristoffelContraction_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show chartCoord (E := E) j
          (chartChristoffelContraction (I := I) g x D₂ Yv y₀)
        = ∑ p, ∑ q, ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q from
      chartCoord_chartChristoffelContraction (I := I) g x D₂ Yv y₀ j]
  have hAA₂ : chartChristoffelContraction (I := I) g x D₂
        (chartChristoffelContraction (I := I) g x D₁ Yv y₀) y₀
      = ∑ l, (∑ i, ∑ j, ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y₀ * d₂ i *
          (∑ p, ∑ q, ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q)) •
          DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E l := by
    rw [chartChristoffelContraction_def]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show chartCoord (E := E) j
          (chartChristoffelContraction (I := I) g x D₁ Yv y₀)
        = ∑ p, ∑ q, ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q from
      chartCoord_chartChristoffelContraction (I := I) g x D₁ Yv y₀ j]
  have hRHS : DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x
        (chartRiemannCLM (I := I) g x
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm D₁)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm D₂)
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) x).symm Yv))
      = ∑ l, (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
          chartRiemannTensor (I := I) g x i j k l y₀) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E l := by
    rw [chart_riemann_clm_model_apply]
    rw [show (∑ i, ∑ j, ∑ k, ∑ l,
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Yv i * (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr D₁ j *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr D₂ k *
                chartRiemannTensor (I := I) g x i j k l y₀) • ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l : E))
          = ∑ i, ∑ j, ∑ l, ∑ k,
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Yv i * (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr D₁ j *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr D₂ k *
                chartRiemannTensor (I := I) g x i j k l y₀) • ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l : E) from by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]]
    rw [show (∑ i, ∑ j, ∑ l, ∑ k,
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Yv i * (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr D₁ j *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr D₂ k *
                chartRiemannTensor (I := I) g x i j k l y₀) • ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l : E))
          = ∑ i, ∑ l, ∑ j, ∑ k,
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Yv i * (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr D₁ j *
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr D₂ k *
                chartRiemannTensor (I := I) g x i j k l y₀) • ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) l : E) from by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rfl
  rw [hAA₁, hAA₂, hRHS]
  rw [← Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← sub_smul, ← add_smul]
  congr 1
  have hR_split : (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
        chartRiemannTensor (I := I) g x i j k l y₀)
      = (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g x i k l) y₀
              - DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l) y₀))
        + (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
            (∑ m, (ChartBridge.Christoffel.chartChristoffel (I := I) g x j m l y₀ *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g x i k m y₀
                - ChartBridge.Christoffel.chartChristoffel (I := I) g x k m l y₀ *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g x i j m y₀))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chartRiemannTensor_def]; ring
  rw [hR_split]
  congr 1
  · have hLHS : (∑ i, ∑ j,
          ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l) y₀ D₁) * d₂ i * yc j
            - (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l) y₀ D₂) * d₁ i * yc j))
        = (∑ i, ∑ j, ∑ d,
            d₁ d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l) y₀ * d₂ i * yc j)
          - (∑ i, ∑ j, ∑ d,
            d₂ d * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) d (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l) y₀ * d₁ i * yc
              j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hfd₁ i j l, hfd₂ i j l, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [hLHS]
    have hRHS' : (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g x i k l) y₀
            - DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l) y₀))
        = (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) j (ChartBridge.Christoffel.chartChristoffel (I := I) g x i k l) y₀)
          - (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) k (ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l) y₀) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hRHS']
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [partialDeriv_chartChristoffel_symm (I := I) g x i j l d]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [partialDeriv_chartChristoffel_symm (I := I) g x i j l d]
      ring
  · have hAA1c : (∑ i, ∑ j, ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y₀ * d₁ i *
            (∑ p, ∑ q, ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q))
        = ∑ i, ∑ j, ∑ p, ∑ q,
            ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y₀ * d₁ i *
              ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    have hAA2c : (∑ i, ∑ j, ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y₀ * d₂ i *
            (∑ p, ∑ q, ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q))
        = ∑ i, ∑ j, ∑ p, ∑ q,
            ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y₀ * d₂ i *
              ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hAA1c, hAA2c]
    have hBsplit : (∑ i, ∑ j, ∑ k, yc i * d₁ j * d₂ k *
          (∑ m, (ChartBridge.Christoffel.chartChristoffel (I := I) g x j m l y₀ *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x i k m y₀
              - ChartBridge.Christoffel.chartChristoffel (I := I) g x k m l y₀ *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x i j m y₀)))
        = (∑ i, ∑ j, ∑ k, ∑ m, yc i * d₁ j * d₂ k *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g x j m l y₀ *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x i k m y₀))
          - (∑ i, ∑ j, ∑ k, ∑ m, yc i * d₁ j * d₂ k *
              (ChartBridge.Christoffel.chartChristoffel (I := I) g x k m l y₀ *
                ChartBridge.Christoffel.chartChristoffel (I := I) g x i j m y₀)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    rw [hBsplit]
    have hcollapse : ∀ F : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
          Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
        (∑ a, ∑ b, ∑ c, ∑ d, F a b c d)
          = ∑ w : (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)) ×
              (Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E)),
            F w.1.1 w.1.2 w.2.1 w.2.2 := by
      intro F
      simp only [Fintype.sum_prod_type]
    congr 1
    · rw [hcollapse (fun i j p q => ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y₀ * d₁ i *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₂ p * yc q)]
      rw [hcollapse (fun i j k m => yc i * d₁ j * d₂ k *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g x j m l y₀ * ChartBridge.Christoffel.chartChristoffel (I := I) g x i k m y₀))]
      refine Finset.sum_nbij'
        (i := fun w => ((w.2.2, w.1.1), (w.2.1, w.1.2)))
        (j := fun w => ((w.1.2, w.2.2), (w.2.1, w.1.1))) ?_ ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_univ _
      · intro w _; exact Finset.mem_univ _
      · intro w _; rfl
      · intro w _; rfl
      · intro w _
        dsimp only
        rw [ChartBridge.chartChristoffel_symm (I := I) g x w.2.1 w.2.2 w.1.2 y₀]
        ring
    · rw [hcollapse (fun i j p q => ChartBridge.Christoffel.chartChristoffel (I := I) g x i j l y₀ * d₂ i *
          ChartBridge.Christoffel.chartChristoffel (I := I) g x p q j y₀ * d₁ p * yc q)]
      rw [hcollapse (fun i j k m => yc i * d₁ j * d₂ k *
          (ChartBridge.Christoffel.chartChristoffel (I := I) g x k m l y₀ * ChartBridge.Christoffel.chartChristoffel (I := I) g x i j m y₀))]
      refine Finset.sum_nbij'
        (i := fun w => ((w.2.2, w.2.1), (w.1.1, w.1.2)))
        (j := fun w => ((w.2.1, w.2.2), (w.1.2, w.1.1))) ?_ ?_ ?_ ?_ ?_
      · intro w _; exact Finset.mem_univ _
      · intro w _; exact Finset.mem_univ _
      · intro w _; rfl
      · intro w _; rfl
      · intro w _
        dsimp only
        rw [ChartBridge.chartChristoffel_symm (I := I) g x w.2.1 w.2.2 w.1.2 y₀]
        ring

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
omit [InnerProductSpace ℝ E] [NeZero (Module.finrank ℝ E)] in
lemma commutator_eq_chartRiemannCLM
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M) (Y : ℝ → ℝ → E) (s t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t))
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Y p.1 p.2) (s, t)) :
    chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u t) (fun u : ℝ =>
        chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f u v)
          (fun v : ℝ => Y u v) t) s
      - chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f s v) (fun v : ℝ =>
        chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u v)
          (fun u : ℝ => Y u v) s) t
      = DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (f s t)
          (chartRiemannCLM (I := I) g (f s t)
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (f s t)).symm
              (fderiv ℝ (fun u : ℝ => extChartAt I (f s t) (f u t)) s (1 : ℝ)))
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (f s t)).symm
              (fderiv ℝ (fun v : ℝ => extChartAt I (f s t) (f s v)) t (1 : ℝ)))
            ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (f s t)).symm (Y s t))) := by
  classical
  set α : M := f s t with hα
  set y₀ : E := extChartAt I α (f s t) with hy₀
  have hΓ : ∀ i j k : Fin (Module.finrank ℝ E),
      DifferentiableAt ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ := by
    intro i j k
    have := Coordinates.chartChristoffel_differentiableAt_self (I := I) g α i j k
    rwa [show extChartAt I α α = y₀ from by rw [hy₀, hα]] at this
  rw [nabla_s_nabla_t_eq (I := I) g α f Y s t,
      nabla_t_nabla_s_eq (I := I) g α f Y s t]
  rw [(hasDerivAt_innerW (I := I) g α f Y s t hF hY hΓ).deriv,
      (hasDerivAt_innerW_snd (I := I) g α f Y s t hF hY hΓ).deriv]
  have hWs : chartCovDerivAlong (I := I) g α (fun v : ℝ => f s v) (fun v : ℝ => Y s v) t
      = fderiv ℝ (fun v : ℝ => Y s v) t (1 : ℝ)
        + chartChristoffelContraction (I := I) g α
            (fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ)) (Y s t) y₀ := by
    rw [ParallelTransport.chartCovDerivAlong_def]; rfl
  have hWt : chartCovDerivAlong (I := I) g α (fun u : ℝ => f u t) (fun u : ℝ => Y u t) s
      = fderiv ℝ (fun u : ℝ => Y u t) s (1 : ℝ)
        + chartChristoffelContraction (I := I) g α
            (fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ)) (Y s t) y₀ := by
    rw [ParallelTransport.chartCovDerivAlong_def]; rfl
  rw [hWs, hWt]
  set G : ℝ × ℝ → E := fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2) with hG
  set D₁ : E := fderiv ℝ G (s, t) (1, 0) with hD₁
  set D₂ : E := fderiv ℝ G (s, t) (0, 1) with hD₂
  set Yv : E := Y s t with hYv
  have hGdiff : DifferentiableAt ℝ G (s, t) := hF.differentiableAt two_ne_zero
  have hpf₁ : fderiv ℝ (fun u : ℝ => extChartAt I α (f u t)) s (1 : ℝ) = D₁ :=
    Coordinates.partial_fst_apply_one (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) s t hGdiff
  have hpf₂ : fderiv ℝ (fun v : ℝ => extChartAt I α (f s v)) t (1 : ℝ) = D₂ :=
    Coordinates.partial_snd_apply_one (fun p : ℝ × ℝ => extChartAt I α (f p.1 p.2)) s t hGdiff
  have hSchwarzF : fderiv ℝ (fderiv ℝ G) (s, t) (1, 0) (0, 1)
      = fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0) := by
    have hsymm : IsSymmSndFDerivAt ℝ G (s, t) := by
      refine ContDiffAt.isSymmSndFDerivAt hF ?_
      rw [minSmoothness_of_isRCLikeNormedField]
    exact hsymm (1, 0) (0, 1)
  have hSchwarzY : fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (1, 0) (0, 1)
      = fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (0, 1) (1, 0) := by
    have hsymm : IsSymmSndFDerivAt ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) := by
      refine ContDiffAt.isSymmSndFDerivAt hY ?_
      rw [minSmoothness_of_isRCLikeNormedField]
    exact hsymm (1, 0) (0, 1)
  simp only [hpf₁, hpf₂]
  rw [← curvPart_eq_chartRiemannCLM (I := I) g α D₁ D₂ Yv]
  simp only [hSchwarzF]
  rw [← hy₀]
  rw [ParallelTransport.contraction_add_right (g := g) (α := α) (y := y₀) D₁
        (fderiv ℝ (fun v : ℝ => Y s v) t (1 : ℝ))
        (chartChristoffelContraction (I := I) g α D₂ Yv y₀),
      ParallelTransport.contraction_add_right (g := g) (α := α) (y := y₀) D₂
        (fderiv ℝ (fun u : ℝ => Y u t) s (1 : ℝ))
        (chartChristoffelContraction (I := I) g α D₁ Yv y₀)]
  have hYpf₁ : fderiv ℝ (fun u : ℝ => Y u t) s (1 : ℝ)
      = fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (1, 0) :=
    Coordinates.partial_fst_apply_one (fun p : ℝ × ℝ => Y p.1 p.2) s t (hY.differentiableAt two_ne_zero)
  have hYpf₂ : fderiv ℝ (fun v : ℝ => Y s v) t (1 : ℝ)
      = fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (0, 1) :=
    Coordinates.partial_snd_apply_one (fun p : ℝ × ℝ => Y p.1 p.2) s t (hY.differentiableAt two_ne_zero)
  rw [hYpf₁, hYpf₂, hSchwarzY]
  set mY : E := fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2)) (s, t) (0, 1) (1, 0) with hmY
  set mF : E := fderiv ℝ (fderiv ℝ G) (s, t) (0, 1) (1, 0) with hmF
  set DY₁ : E := fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (1, 0) with hDY₁
  set DY₂ : E := fderiv ℝ (fun p : ℝ × ℝ => Y p.1 p.2) (s, t) (0, 1) with hDY₂
  have hsplit_st : (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ D₁) *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv
            + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y₀ *
              chartCoord (E := E) i mF * chartCoord (E := E) j Yv
            + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y₀ *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j DY₁)) •
          DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
      = (∑ k, (∑ i, ∑ j,
            (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ D₁) *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
        + chartChristoffelContraction (I := I) g α mF Yv y₀
        + chartChristoffelContraction (I := I) g α D₂ DY₁ y₀ := by
    rw [chartChristoffelContraction_def (v := mF), chartChristoffelContraction_def (v := D₂)
      (w := DY₁)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, ← add_smul]
    congr 1
    simp only [Finset.sum_add_distrib]
  have hsplit_ts : (∑ k : Fin (Module.finrank ℝ E),
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ D₂) *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv
            + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y₀ *
              chartCoord (E := E) i mF * chartCoord (E := E) j Yv
            + ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k y₀ *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j DY₂)) •
          DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
      = (∑ k, (∑ i, ∑ j,
            (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ D₂) *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
        + chartChristoffelContraction (I := I) g α mF Yv y₀
        + chartChristoffelContraction (I := I) g α D₁ DY₂ y₀ := by
    rw [chartChristoffelContraction_def (v := mF), chartChristoffelContraction_def (v := D₁)
      (w := DY₂)]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_smul, ← add_smul]
    congr 1
    simp only [Finset.sum_add_distrib]
  have hdGcomb : (∑ k, (∑ i, ∑ j,
          (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ D₁) *
            chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
        - (∑ k, (∑ i, ∑ j,
          (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ D₂) *
            chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k)
      = ∑ k, (∑ i, ∑ j,
          ((fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ D₁) *
              chartCoord (E := E) i D₂ * chartCoord (E := E) j Yv
            - (fderiv ℝ (ChartBridge.Christoffel.chartChristoffel (I := I) g α i j k) y₀ D₂) *
              chartCoord (E := E) i D₁ * chartCoord (E := E) j Yv)) • DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
  rw [hsplit_st, hsplit_ts]
  rw [← hdGcomb]
  abel_nf

end

omit [InnerProductSpace ℝ E] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem chartCovDerivAlong_commutator_eq_riemannOp_on_variation
    (g : SmoothRiemannianMetric I M) (f : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := I) f)
    (Y : ℝ → ℝ → E) (s t : ℝ)
    (hY : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Y p.1 p.2) (s, t)) :
    chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u t) (fun u : ℝ =>
        chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f u v)
          (fun v : ℝ => Y u v) t) s
      - chartCovDerivAlong (I := I) g (f s t) (fun v : ℝ => f s v) (fun v : ℝ =>
        chartCovDerivAlong (I := I) g (f s t) (fun u : ℝ => f u v)
          (fun u : ℝ => Y u v) s) t
    = DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (f s t)
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.leviCivitaConnection
            (I := I) g) (f s t))
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (f s t)).symm
            (fderiv ℝ (fun u : ℝ => extChartAt I (f s t) (f u t)) s (1 : ℝ)))
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (f s t)).symm
            (fderiv ℝ (fun v : ℝ => extChartAt I (f s t) (f s v)) t (1 : ℝ)))
          ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentEquiv (I := I) (f s t)).symm (Y s t))) := by
  have hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => extChartAt I (f s t) (f p.1 p.2)) (s, t) :=
    chartPulled_contDiffAt (I := I) f hf s t
  rw [Coordinates.commutator_eq_chartRiemannCLM (I := I) g f Y s t hF hY,
    ← DifferentialGeometry.Geometry.Connection.riemannOp_eq_chartRiemannCLM_apply_of_basis_identity
      (I := I) g (f s t)
      (DifferentialGeometry.Geometry.Connection.chartRiemannBasisIdentity_LeviCivita
        (I := I) g (f s t))]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem mixed_partialFderivWithin_comm (Φ : ℝ × ℝ → E) (x t : ℝ) {J : Set ℝ}
    (huniqJ : UniqueDiffOn ℝ J) (htJ : t ∈ J) (hcl : t ∈ closure (interior J))
    (hΦ : ∀ᶠ z in 𝓝[univ ×ˢ J] (x, t), ContDiffWithinAt ℝ 2 Φ (univ ×ˢ J) z) :
    derivWithin (fun v => fderiv ℝ (fun u => Φ (u, v)) x 1) J t
      = deriv (fun u => fderivWithin ℝ (fun v => Φ (u, v)) J t 1) x := by
  set S : Set (ℝ × ℝ) := univ ×ˢ J with hS
  have hSuniq : UniqueDiffOn ℝ S := by
    rw [hS]; exact UniqueDiffOn.prod uniqueDiffOn_univ huniqJ
  have hxS : (x, t) ∈ S := by rw [hS]; exact ⟨mem_univ x, htJ⟩
  have hclS : (x, t) ∈ closure (interior S) := by
    rw [hS, interior_prod_eq, closure_prod_eq]
    exact ⟨by simp, hcl⟩
  have hmem : ∀ u v : ℝ, v ∈ J → (u, v) ∈ S := fun u v hv => by
    rw [hS]; exact ⟨mem_univ u, hv⟩
  have hSdef : S = univ ×ˢ J := hS
  have htendR : Tendsto (fun v : ℝ => ((x, v) : ℝ × ℝ)) (𝓝[J] t)
      (𝓝[univ ×ˢ J] ((x, t) : ℝ × ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact ((hasFDerivAt_prodMk_right (𝕜 := ℝ) x t).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact hmem x v hv
  have htendL : Tendsto (fun u : ℝ => ((u, t) : ℝ × ℝ)) (𝓝 x)
      (𝓝[univ ×ˢ J] ((x, t) : ℝ × ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t).continuousAt.tendsto
    · exact Eventually.of_forall (fun u => hmem u t htJ)
  have hΦt : ContDiffWithinAt ℝ 2 Φ S (x, t) := by
    rw [hSdef]; exact hΦ.self_of_nhdsWithin hxS
  have hsymm : IsSymmSndFDerivWithinAt ℝ Φ S (x, t) :=
    ContDiffWithinAt.isSymmSndFDerivWithinAt hΦt
      (by rw [minSmoothness_of_isRCLikeNormedField]) hSuniq hclS hxS
  have hDd : DifferentiableWithinAt ℝ (fderivWithin ℝ Φ S) S (x, t) :=
    (hΦt.fderivWithin_right hSuniq (m := 1) (by norm_num) hxS).differentiableWithinAt
      (by norm_num)
  set D : (ℝ × ℝ) →L[ℝ] ((ℝ × ℝ) →L[ℝ] E) :=
    fderivWithin ℝ (fderivWithin ℝ Φ S) S (x, t) with hD
  have hsym : D (1, 0) (0, 1) = D (0, 1) (1, 0) := by
    rw [hD]; exact hsymm (1, 0) (0, 1)
  set ev₁ : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ)) with hev₁
  set ev₂ : ((ℝ × ℝ) →L[ℝ] E) →L[ℝ] E :=
    ContinuousLinearMap.apply ℝ E ((0 : ℝ), (1 : ℝ)) with hev₂
  have hev₁_apply : ∀ L : (ℝ × ℝ) →L[ℝ] E, ev₁ L = L (1, 0) := by
    intro L; simp [hev₁]
  have hev₂_apply : ∀ L : (ℝ × ℝ) →L[ℝ] E, ev₂ L = L (0, 1) := by
    intro L; simp [hev₂]
  have hPid : ∀ᶠ v in 𝓝[J] t, fderiv ℝ (fun u => Φ (u, v)) x 1
      = fderivWithin ℝ Φ S (x, v) (1, 0) := by
    filter_upwards [self_mem_nhdsWithin, htendR.eventually hΦ] with v hv hcv
    have hd : DifferentiableWithinAt ℝ Φ S (x, v) := hcv.differentiableWithinAt (by norm_num)
    have hι : HasFDerivWithinAt (fun u : ℝ => (u, v)) (ContinuousLinearMap.inl ℝ ℝ ℝ) univ x :=
      (hasFDerivAt_prodMk_left x v).hasFDerivWithinAt
    have hmap : MapsTo (fun u : ℝ => (u, v)) univ S := fun u _ => hmem u v hv
    have hcomp := HasFDerivWithinAt.comp (x := x) hd.hasFDerivWithinAt hι hmap
    have h1 : fderivWithin ℝ (fun u : ℝ => Φ (u, v)) univ x
        = (fderivWithin ℝ Φ S (x, v)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      hcomp.fderivWithin uniqueDiffWithinAt_univ
    rw [fderivWithin_univ] at h1
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    simpa using h2
  have hQid : ∀ᶠ u in 𝓝 x, fderivWithin ℝ Φ S (u, t) (0, 1)
      = fderivWithin ℝ (fun v => Φ (u, v)) J t 1 := by
    filter_upwards [htendL.eventually hΦ] with u hcu
    have hd : DifferentiableWithinAt ℝ Φ S (u, t) := hcu.differentiableWithinAt (by norm_num)
    have hι : HasFDerivWithinAt (fun v : ℝ => (u, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) J t :=
      (hasFDerivAt_prodMk_right u t).hasFDerivWithinAt
    have hmap : MapsTo (fun v : ℝ => (u, v)) J S := fun v hv => hmem u v hv
    have hcomp := HasFDerivWithinAt.comp (x := t) hd.hasFDerivWithinAt hι hmap
    have h1 : fderivWithin ℝ (fun v : ℝ => Φ (u, v)) J t
        = (fderivWithin ℝ Φ S (u, t)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) :=
      hcomp.fderivWithin (huniqJ t htJ)
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    simpa using h2.symm
  have hPderiv : derivWithin (fun v => fderivWithin ℝ Φ S (x, v) (1, 0)) J t
      = D (0, 1) (1, 0) := by
    have hP : HasFDerivWithinAt (fun z : ℝ × ℝ => fderivWithin ℝ Φ S z (1, 0))
        (ev₁.comp D) S (x, t) :=
      HasFDerivAt.comp_hasFDerivWithinAt (x := (x, t))
        (ContinuousLinearMap.hasFDerivAt ev₁) hDd.hasFDerivWithinAt
    have hι : HasFDerivWithinAt (fun v : ℝ => (x, v)) (ContinuousLinearMap.inr ℝ ℝ ℝ) J t :=
      (hasFDerivAt_prodMk_right x t).hasFDerivWithinAt
    have hmap : MapsTo (fun v : ℝ => (x, v)) J S := fun v hv => hmem x v hv
    have hcomp := HasFDerivWithinAt.comp (x := t) hP hι hmap
    have h1 : fderivWithin ℝ (fun v : ℝ => fderivWithin ℝ Φ S (x, v) (1, 0)) J t
        = (ev₁.comp D).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) := hcomp.fderivWithin (huniqJ t htJ)
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [derivWithin, h2]
    simp only [hev₁_apply]
    rfl
  have hQderiv : deriv (fun u => fderivWithin ℝ Φ S (u, t) (0, 1)) x = D (1, 0) (0, 1) := by
    have hQ : HasFDerivWithinAt (fun z : ℝ × ℝ => fderivWithin ℝ Φ S z (0, 1))
        (ev₂.comp D) S (x, t) :=
      HasFDerivAt.comp_hasFDerivWithinAt (x := (x, t))
        (ContinuousLinearMap.hasFDerivAt ev₂) hDd.hasFDerivWithinAt
    have hι : HasFDerivWithinAt (fun u : ℝ => (u, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) univ x :=
      (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt
    have hmap : MapsTo (fun u : ℝ => (u, t)) univ S := fun u _ => hmem u t htJ
    have hcomp := HasFDerivWithinAt.comp (x := x) hQ hι hmap
    have h1 : fderivWithin ℝ (fun u : ℝ => fderivWithin ℝ Φ S (u, t) (0, 1)) univ x
        = (ev₂.comp D).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
      hcomp.fderivWithin uniqueDiffWithinAt_univ
    have h2 := congrArg (fun L : ℝ →L[ℝ] E => L 1) h1
    simp only [ContinuousLinearMap.comp_apply] at h2
    rw [deriv, ← fderivWithin_univ, h2]
    simp only [hev₂_apply]
    rfl
  have e1 : derivWithin (fun v => fderiv ℝ (fun u => Φ (u, v)) x 1) J t
      = D (0, 1) (1, 0) := by
    have hx_eq : (fderiv ℝ (fun u => Φ (u, t)) x 1)
        = fderivWithin ℝ Φ S (x, t) (1, 0) :=
      hPid.self_of_nhdsWithin htJ
    exact (Filter.EventuallyEq.derivWithin_eq hPid hx_eq).trans hPderiv
  have e2 : deriv (fun u => fderivWithin ℝ (fun v => Φ (u, v)) J t 1) x
      = D (1, 0) (0, 1) := by
    have hQid' : (fun u => fderivWithin ℝ Φ S (u, t) (0, 1))
        =ᶠ[𝓝 x] (fun u => fderivWithin ℝ (fun v => Φ (u, v)) J t 1) := hQid
    rw [← hQid'.deriv_eq, hQderiv]
  rw [e1, e2, hsym]




end DifferentialGeometry.Geometry.Comparison.Variation.Coordinates

end

namespace DifferentialGeometry.Geometry.Comparison.Variation.Coordinates

open Set Filter Function Manifold _root_.Bundle
open scoped _root_.Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem mfderiv_extChartAt_congr (x₀ : M) {x y : M} (h : x = y)
    (a : TangentSpace 𝓘(ℝ, E) x) (b : TangentSpace 𝓘(ℝ, E) y) (hab : (a : E) = b) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x a =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) y b := by
  subst h
  rw [show a = b from hab]

private theorem hasFDerivAt_extChartAt_comp (x₀ : M) {γ : ℝ → M}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0)
    (hs : γ 0 ∈ (chartAt E x₀).source) :
    HasFDerivAt (fun u => extChartAt 𝓘(ℝ, E) x₀ (γ u))
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (γ 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0)) 0 := by
  have h := ((mdifferentiableAt_extChartAt hs).hasMFDerivAt.comp 0 hγ.hasMFDerivAt)
  rwa [hasMFDerivAt_iff_hasFDerivAt] at h

private theorem mfderiv_symm_comp_eq (x₀ : M) {g₀ g₁ : ℝ → E} {L : ℝ →L[ℝ] E}
    (hg₀ : HasFDerivAt g₀ L 0) (hg₁ : HasFDerivAt g₁ L 0) (h0 : g₁ 0 = g₀ 0)
    (ht : g₀ 0 ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => (extChartAt 𝓘(ℝ, E) x₀).symm (g₁ u)) 0 (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => (extChartAt 𝓘(ℝ, E) x₀).symm (g₀ u)) 0 (1 : ℝ) := by
  have hs : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (g₀ 0) :=
    ((contMDiffOn_extChartAt_symm (n := 1) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds ht)).mdifferentiableAt (by norm_num)
  have hs₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (g₁ 0) := by
    rw [h0]
    exact hs
  have h₀ := (hs.hasMFDerivAt.comp 0 (hasMFDerivAt_iff_hasFDerivAt.2 hg₀)).mfderiv
  have h₁ := (hs₁.hasMFDerivAt.comp 0 (hasMFDerivAt_iff_hasFDerivAt.2 hg₁)).mfderiv
  change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm ∘ g₁) 0 (1 : ℝ) : E) =
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) x₀).symm ∘ g₀) 0 (1 : ℝ)
  rw [h₁, h₀]
  exact congrArg (fun x => ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm x).comp L)
    (1 : ℝ)) h0

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem IsSmoothVariation.contMDiff_curve {f : ℝ → ℝ → M}
    (hf : IsSmoothVariation (I := 𝓘(ℝ, E)) f) (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 8 (fun u => f u s) :=
  hf.comp (contMDiff_id.prodMk contMDiff_const)

theorem exists_isSmoothVariation_eq_curve (f₀ : ℝ → ℝ → M)
    (hf : IsSmoothVariation (I := 𝓘(ℝ, E)) f₀) (c ε : ℝ) (hε : 0 < ε) (σ : ℝ → M)
    (hσ : ∀ᶠ u in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 8 σ u) (hσ0 : σ 0 = f₀ 0 c)
    (hσ' : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ 0 (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => f₀ u c) 0 (1 : ℝ)) :
    ∃ f : ℝ → ℝ → M, IsSmoothVariation (I := 𝓘(ℝ, E)) f ∧ (∀ s, f 0 s = f₀ 0 s) ∧
      (∀ s, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => f u s) 0 (1 : ℝ) : E) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => f₀ u s) 0 (1 : ℝ)) ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), f u c = σ u) ∧ (∀ u s, ε ≤ |s - c| → f u s = f₀ u s) := by
  classical
  set x₀ := f₀ 0 c with hx₀
  set φ := extChartAt 𝓘(ℝ, E) x₀
  have hsrc : φ.source = (chartAt E x₀).source := extChartAt_source 𝓘(ℝ, E) x₀
  have hsrcO : IsOpen φ.source := isOpen_extChartAt_source x₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x₀)
    (φ x₀) (mem_extChartAt_target x₀)
  have hfc : Continuous (fun p : ℝ × ℝ => f₀ p.1 p.2) := hf.continuous
  have hP : ∀ᶠ y in 𝓝 x₀, y ∈ φ.source ∧ dist (φ y) (φ x₀) < r / 2 :=
    (Filter.eventually_of_mem (hsrcO.mem_nhds (mem_extChartAt_source x₀)) fun _ hy => hy).and
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) x₀).eventually
        (Metric.ball_mem_nhds _ (half_pos hr)))
  have hP' : ∀ᶠ p in 𝓝 ((0 : ℝ), c), f₀ p.1 p.2 ∈ φ.source ∧
      dist (φ (f₀ p.1 p.2)) (φ x₀) < r / 2 := (hfc.continuousAt (x := ((0 : ℝ), c))).eventually hP
  have hσc : ContinuousAt σ 0 := (hσ.self_of_nhds).continuousAt
  have hf₀c : Continuous (fun u => f₀ u c) :=
    hfc.comp (continuous_id.prodMk continuous_const)
  have hσs : ∀ᶠ u in 𝓝 (0 : ℝ), σ u ∈ φ.source :=
    hσc.preimage_mem_nhds (by rw [hσ0]; exact hsrcO.mem_nhds (mem_extChartAt_source x₀))
  have hfs : ∀ᶠ u in 𝓝 (0 : ℝ), f₀ u c ∈ φ.source :=
    (hf₀c.continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (hsrcO.mem_nhds (mem_extChartAt_source x₀))
  have hD : Filter.Tendsto (fun u => φ (σ u) - φ (f₀ u c)) (𝓝 0) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun u => φ (σ u)) (𝓝 0) (𝓝 (φ x₀)) := by
      have := (continuousAt_extChartAt (I := 𝓘(ℝ, E)) x₀).tendsto.comp
        (show Filter.Tendsto σ (𝓝 0) (𝓝 x₀)
        from hσ0 ▸ hσc.tendsto)
      exact this
    have h2 : Filter.Tendsto (fun u => φ (f₀ u c)) (𝓝 0) (𝓝 (φ x₀)) :=
      (continuousAt_extChartAt (I := 𝓘(ℝ, E)) x₀).tendsto.comp hf₀c.continuousAt.tendsto
    simpa using h1.sub h2
  have hQ : ∀ᶠ u in 𝓝 (0 : ℝ), σ u ∈ φ.source ∧ f₀ u c ∈ φ.source ∧
      ‖φ (σ u) - φ (f₀ u c)‖ < r / 2 ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 8 σ u :=
    hσs.and (hfs.and ((hD.eventually (Metric.ball_mem_nhds _ (half_pos hr))).mono
      (fun u hu => by simpa using hu) |>.and hσ))
  obtain ⟨η₁, hη₁, h₁⟩ := Metric.eventually_nhds_iff.1 hP'
  obtain ⟨η₂, hη₂, h₂⟩ := Metric.eventually_nhds_iff.1 hQ
  set η := min (min η₁ η₂) ε
  have hη : 0 < η := lt_min (lt_min hη₁ hη₂) hε
  have hbox : ∀ u s, |u| < η → |s - c| < η →
      (f₀ u s ∈ φ.source ∧ dist (φ (f₀ u s)) (φ x₀) < r / 2) ∧
      (σ u ∈ φ.source ∧ f₀ u c ∈ φ.source ∧ ‖φ (σ u) - φ (f₀ u c)‖ < r / 2 ∧
        ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 8 σ u) := by
    intro u s hu hs
    have hη1 : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hη2 : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
    refine ⟨h₁ (y := (u, s)) ?_, h₂ ?_⟩
    · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      exact ⟨hu.trans_le hη1, hs.trans_le hη1⟩
    · rw [Real.dist_eq, sub_zero]
      exact hu.trans_le hη2
  let ψ : ContDiffBump (0 : ℝ) := ⟨η / 4, η / 2, by positivity, by linarith⟩
  let ρ : ContDiffBump c := ⟨η / 4, η / 2, by positivity, by linarith⟩
  let κ : ℝ → ℝ → ℝ := fun u s => ρ s * ψ u
  have hκ0 : ∀ u s, (η / 2 ≤ |u| ∨ η / 2 ≤ |s - c|) → κ u s = 0 := by
    intro u s h
    rcases h with h | h
    · have : ψ u = 0 := Function.notMem_support.1 (by
        rw [ψ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
        exact not_lt.2 h)
      simp [κ, this]
    · have : ρ s = 0 := Function.notMem_support.1 (by
        rw [ρ.support_eq, Metric.mem_ball, Real.dist_eq]
        exact not_lt.2 h)
      simp [κ, this]
  have hκ01 : ∀ u s, 0 ≤ κ u s ∧ κ u s ≤ 1 := fun u s =>
    ⟨mul_nonneg ρ.nonneg ψ.nonneg, (mul_le_mul_of_nonneg_right ρ.le_one ψ.nonneg).trans (by simpa only [one_mul] using ψ.le_one)⟩
  let G : ℝ × ℝ → E := fun p => φ (f₀ p.1 p.2) + κ p.1 p.2 • (φ (σ p.1) - φ (f₀ p.1 c))
  let B : Set (ℝ × ℝ) := {p | |p.1| < η ∧ |p.2 - c| < η}
  have hBo : IsOpen B :=
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
  have hGt : ∀ p ∈ B, G p ∈ φ.target := by
    intro p hp
    obtain ⟨⟨_, hd⟩, ⟨_, _, hn, _⟩⟩ := hbox p.1 p.2 hp.1 hp.2
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖G p - φ x₀‖ ≤ ‖φ (f₀ p.1 p.2) - φ x₀‖ + ‖κ p.1 p.2 • (φ (σ p.1) - φ (f₀ p.1 c))‖ := by
          simp only [G]; rw [add_sub_right_comm]; exact norm_add_le _ _
      _ < r / 2 + r / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hκ01 _ _).1]
          rw [← dist_eq_norm]
          exact add_lt_add_of_lt_of_le hd ((mul_le_of_le_one_left (norm_nonneg _)
            (hκ01 _ _).2).trans hn.le)
      _ = r := by ring
  let f : ℝ → ℝ → M := fun u s => if (u, s) ∈ B then φ.symm (G (u, s)) else f₀ u s
  have hfB : ∀ p ∈ B, f p.1 p.2 = φ.symm (G p) := fun p hp => by simp [f, hp]
  have hf₀B : ∀ p ∈ B, κ p.1 p.2 = 0 → f p.1 p.2 = f₀ p.1 p.2 := by
    intro p hp hκ
    rw [hfB p hp]
    simp only [G, hκ, zero_smul, add_zero]
    exact φ.left_inv (hbox p.1 p.2 hp.1 hp.2).1.1
  let C : Set (ℝ × ℝ) := {p | |p.1| < η / 2 ∧ |p.2 - c| < η / 2}
  have hCB : C ⊆ B := fun p hp => ⟨hp.1.trans (by linarith), hp.2.trans (by linarith)⟩
  have hout : ∀ p, p ∉ C → f p.1 p.2 = f₀ p.1 p.2 := by
    intro p hp
    by_cases hB : p ∈ B
    · refine hf₀B p hB (hκ0 _ _ ?_)
      rcases not_and_or.1 hp with h | h
      · exact Or.inl (not_lt.1 h)
      · exact Or.inr (not_lt.1 h)
    · simp [f, hB]
  have hCc : IsClosed {p : ℝ × ℝ | |p.1| ≤ η / 2 ∧ |p.2 - c| ≤ η / 2} :=
    (isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const)
  have hGs : ∀ p ∈ B, ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 8 G p := by
    intro p hp
    obtain ⟨⟨hs₁, _⟩, ⟨hs₂, hs₃, _, hσp⟩⟩ := hbox p.1 p.2 hp.1 hp.2
    rw [hsrc] at hs₁ hs₂ hs₃
    have e1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 8 (fun q : ℝ × ℝ => φ (f₀ q.1 q.2)) p :=
      (contMDiffAt_extChartAt' hs₁).comp p (hf p)
    have e2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 8 (fun q : ℝ × ℝ => φ (σ q.1)) p :=
      ((contMDiffAt_extChartAt' hs₂).comp p.1 hσp).comp p contMDiffAt_fst
    have e3 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) 8 (fun q : ℝ × ℝ => φ (f₀ q.1 c)) p :=
      ((contMDiffAt_extChartAt' hs₃).comp p.1 ((hf.comp (contMDiff_id.prodMk
        contMDiff_const)).contMDiffAt)).comp p contMDiffAt_fst
    have e4 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 8 (fun q : ℝ × ℝ => κ q.1 q.2) p :=
      ((ρ.contDiff.contMDiff.comp contMDiff_snd).mul
        (ψ.contDiff.contMDiff.comp contMDiff_fst)).contMDiffAt
    exact e1.add (e4.smul (e2.sub e3))
  have hG0 : ∀ s, G (0, s) = φ (f₀ 0 s) := by
    intro s
    simp only [G, hσ0, ← hx₀, sub_self, smul_zero, add_zero]
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    by_cases hp : p ∈ B
    · have hev : (fun q : ℝ × ℝ => f q.1 q.2) =ᶠ[𝓝 p] fun q => φ.symm (G q) := by
        filter_upwards [hBo.mem_nhds hp] with q hq
        exact hfB q hq
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      exact ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hGt p hp))).comp p (hGs p hp)
    · have hpC : p ∉ {q : ℝ × ℝ | |q.1| ≤ η / 2 ∧ |q.2 - c| ≤ η / 2} := by
        intro h
        exact hp ⟨h.1.trans_lt (by linarith), h.2.trans_lt (by linarith)⟩
      have hev : (fun q : ℝ × ℝ => f q.1 q.2) =ᶠ[𝓝 p] fun q => f₀ q.1 q.2 := by
        filter_upwards [hCc.isOpen_compl.mem_nhds hpC] with q hq
        exact hout q fun h => hq ⟨h.1.le, h.2.le⟩
      exact (hf p).congr_of_eventuallyEq hev
  · intro s
    by_cases hB : ((0 : ℝ), s) ∈ B
    · rw [hfB _ hB, hG0]
      exact φ.left_inv (hbox 0 s hB.1 hB.2).1.1
    · simp [f, hB]
  · intro s
    by_cases hB : ((0 : ℝ), s) ∈ B
    · obtain ⟨⟨hs₁, _⟩, ⟨hs₂, hs₃, _, hσp⟩⟩ := hbox 0 s hB.1 hB.2
      have hBu : ∀ᶠ u in 𝓝 (0 : ℝ), (u, s) ∈ B :=
        (hBo.preimage (continuous_id.prodMk continuous_const)).mem_nhds hB
      have hev₁ : (fun u => f u s) =ᶠ[𝓝 0] fun u => φ.symm (G (u, s)) := by
        filter_upwards [hBu] with u hu
        exact hfB (u, s) hu
      have hev₀ : (fun u => f₀ u s) =ᶠ[𝓝 0] fun u => φ.symm (φ (f₀ u s)) := by
        filter_upwards [hBu] with u hu
        exact (φ.left_inv (hbox u s hu.1 hu.2).1.1).symm
      rw [hev₁.mfderiv_eq, hev₀.mfderiv_eq]
      have hg₀ := hasFDerivAt_extChartAt_comp x₀ (γ := fun u => f₀ u s)
        (((hf.comp (contMDiff_id.prodMk contMDiff_const)) 0).mdifferentiableAt (by norm_num))
        (hsrc ▸ hs₁)
      have hσd := hasFDerivAt_extChartAt_comp x₀ (γ := σ) (hσp.mdifferentiableAt (by norm_num))
        (hsrc ▸ hs₂)
      have hfd := hasFDerivAt_extChartAt_comp x₀ (γ := fun u => f₀ u c)
        (((hf.comp (contMDiff_id.prodMk contMDiff_const)) 0).mdifferentiableAt (by norm_num))
        (hsrc ▸ hs₃)
      have hA : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (σ 0)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) σ 0) =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (f₀ 0 c)).comp
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun u => f₀ u c) 0) := by
        refine ContinuousLinearMap.ext_ring ?_
        exact mfderiv_extChartAt_congr x₀ hσ0 _ _ hσ'
      have hDd : HasFDerivAt (fun u => φ (σ u) - φ (f₀ u c)) (0 : ℝ →L[ℝ] E) 0 :=
        (hσd.sub hfd).congr_fderiv (sub_eq_zero.2 hA)
      have hκd := ((ψ.contDiff (n := 1)).differentiable one_ne_zero 0).hasFDerivAt.const_mul
        (ρ s)
      have hD0 : φ (σ 0) - φ (f₀ 0 c) = 0 := by rw [hσ0, ← hx₀, sub_self]
      have hκD : HasFDerivAt (fun u => κ u s • (φ (σ u) - φ (f₀ u c))) (0 : ℝ →L[ℝ] E) 0 :=
        (hκd.smul hDd).congr_fderiv (by
          refine ContinuousLinearMap.ext_ring ?_
          simp [hD0])
      have hg₁' : HasFDerivAt (fun u => G (u, s)) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) x₀) (f₀ 0 s)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun u => f₀ u s) 0)) 0 :=
        (hg₀.add hκD).congr_fderiv (add_zero _)
      exact mfderiv_symm_comp_eq x₀ hg₀ hg₁' (hG0 s) (φ.map_source hs₁)
    · have hs : ∀ u, f u s = f₀ u s := fun u => hout (u, s) fun h => hB
        ⟨by simpa using hη, h.2.trans (by linarith)⟩
      rw [show (fun u => f u s) = fun u => f₀ u s from funext hs]
      rfl
  · have hu : ∀ᶠ u in 𝓝 (0 : ℝ), |u| < η / 4 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < η / 4)] with u hu
      simpa [Real.dist_eq] using hu
    filter_upwards [hu] with u hu
    have hB : (u, c) ∈ B := ⟨hu.trans (by linarith), by simpa using hη⟩
    rw [hfB (u, c) hB]
    have hκ1 : κ u c = 1 := by
      simp only [κ]
      rw [ρ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
        ψ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hu.le), one_mul]
    simp only [G, hκ1, one_smul, add_sub_cancel]
    exact φ.left_inv (hbox u c hB.1 hB.2).2.1
  · intro u s hs
    apply hout (u, s)
    intro hC
    have h1 := hC.2
    have h2 : η ≤ ε := min_le_right _ _
    change |s - c| < η / 2 at h1
    linarith

end DifferentialGeometry.Geometry.Comparison.Variation.Coordinates
