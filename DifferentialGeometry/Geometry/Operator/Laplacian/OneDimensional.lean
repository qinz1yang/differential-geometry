module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.DimensionOne
public import DifferentialGeometry.Geometry.Metric.Evaluation
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Operator

abbrev toR {t : ℝ} (v : TangentSpace 𝓘(ℝ) t) : ℝ :=
  NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := t) v

private def lineField : ContMDiffSection 𝓘(ℝ) ℝ ∞ (TangentSpace 𝓘(ℝ) : ℝ → Type _) where
  toFun t := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := t)).symm (1 : ℝ)
  contMDiff_toFun := by
    intro t
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const

private lemma toR_lineField (t : ℝ) : toR (lineField t) = 1 := by
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := t))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := t)).symm (1 : ℝ)) = 1
  rw [ContinuousLinearEquiv.apply_symm_apply]

private lemma lineField_ne_zero (t : ℝ) : lineField t ≠ 0 := by
  intro h
  have h' : toR (lineField t) = 0 := by simpa using congrArg (fun v => toR v) h
  rw [toR_lineField] at h'
  norm_num at h'

private lemma toR_mfderiv_real_apply (f : ℝ → ℝ) (t : ℝ)
    (v : TangentSpace 𝓘(ℝ) t) :
    toR (mfderiv 𝓘(ℝ) 𝓘(ℝ) f t v) = toR v * deriv f t := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ f t (toR v) = toR v * deriv f t
  rw [fderiv_eq_smul_deriv, smul_eq_mul]

private lemma lineField_inner_eq
    (g : SmoothRiemannianMetric 𝓘(ℝ) ℝ) (a : ℝ → ℝ)
    (hg : ∀ t (v w : TangentSpace 𝓘(ℝ) t),
      g.inner t v w = a t * toR v * toR w) :
    (fun t => g.inner t (lineField t) (lineField t)) = a := by
  funext t
  rw [hg t (lineField t) (lineField t)]
  rw [toR_lineField]
  ring

private theorem gradientFun_eq_smul_lineField
    (g : SmoothRiemannianMetric 𝓘(ℝ) ℝ) (a : ℝ → ℝ)
    (hg : ∀ t (v w : TangentSpace 𝓘(ℝ) t),
      g.inner t v w = a t * toR v * toR w)
    (ha : ∀ t, 0 < a t) {f : ℝ → ℝ} {t : ℝ} :
    gradientFun g f t = (deriv f t / a t) • lineField t := by
  apply DifferentialGeometry.Geometry.Metric.metricFlatLinear_injective g t
  apply LinearMap.ext
  intro v
  rw [DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply, DifferentialGeometry.Geometry.Metric.metricFlatLinear_apply, map_smul, smul_apply]
  change g.inner t (gradientFun g f t) v =
    (deriv f t / a t) * g.inner t (lineField t) v
  rw [inner_gradientFun]
  change toR (mfderiv 𝓘(ℝ) 𝓘(ℝ) f t v) =
    (deriv f t / a t) * g.inner t (lineField t) v
  have hv : g.inner t (lineField t) v = a t * toR v := by
    rw [hg t (lineField t) v]
    rw [toR_lineField]
    ring
  rw [toR_mfderiv_real_apply, hv]
  field_simp [(ha t).ne']

private theorem leviCivitaConnection_lineField
    (g : SmoothRiemannianMetric 𝓘(ℝ) ℝ) (a : ℝ → ℝ)
    (hg : ∀ t (v w : TangentSpace 𝓘(ℝ) t),
      g.inner t v w = a t * toR v * toR w)
    (ha : ∀ t, 0 < a t) (t : ℝ) (v : TangentSpace 𝓘(ℝ) t) :
    (leviCivitaConnection g) lineField t v =
      ((2 * a t)⁻¹ * (d% a t) v) • lineField t := by
  have hq := lineField_inner_eq g a hg
  have h := (leviCivitaConnection_isMetricCompatible g).covariantDerivative_eq_smul_of_finrank_eq_one
    (E := ℝ) (M := ℝ) (I := 𝓘(ℝ)) (Module.finrank_self ℝ)
    lineField.mdifferentiableAt (lineField_ne_zero t) v
  have hq' : (fun y => g.inner y (lineField y) (lineField y)) = a := lineField_inner_eq g a hg
  rw [hq'] at h
  have hqa : g.inner t (lineField t) (lineField t) = a t := congrFun hq' t
  rw [hqa] at h
  rw [h]
  congr 1
  change toR (mfderiv 𝓘(ℝ) 𝓘(ℝ) a t v) / (2 * a t) =
    (2 * a t)⁻¹ * toR (mfderiv 𝓘(ℝ) 𝓘(ℝ) a t v)
  field_simp [(ha t).ne']

private theorem divergence_smul_lineField
    (g : SmoothRiemannianMetric 𝓘(ℝ) ℝ) (a : ℝ → ℝ)
    (hg : ∀ t (v w : TangentSpace 𝓘(ℝ) t),
      g.inner t v w = a t * toR v * toR w)
    (ha : ∀ t, 0 < a t) {h : ℝ → ℝ} {t : ℝ} (hh : MDiffAt h t) :
    divergence (leviCivitaConnection g) (fun y => h y • lineField y) t =
      deriv h t + h t * (deriv a t / (2 * a t)) := by
  let L : TangentSpace 𝓘(ℝ) t →L[ℝ] ℝ := (2 * a t)⁻¹ • (d% a t)
  have hcov : (leviCivitaConnection g) lineField t = L.smulRight (lineField t) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.smulRight_apply]
    rw [leviCivitaConnection_lineField g a hg ha t v]
    change ((2 * a t)⁻¹ * (d% a t) v) • lineField t =
      (((2 * a t)⁻¹ • (d% a t)) v) • lineField t
    rw [smul_apply, smul_eq_mul]
  have hleib := (leviCivitaConnection g).isCovariantDerivativeOnUniv.leibniz
    (σ := lineField) (g := h) lineField.mdifferentiableAt hh
  change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ) t)
      (((leviCivitaConnection g) (h • lineField) t).toLinearMap) =
    deriv h t + h t * (deriv a t / (2 * a t))
  rw [hleib, hcov]
  have hsplit : h t • L.smulRight (lineField t) + (d% h t).smulRight (lineField t) =
      ((h t • L) + (d% h t)).smulRight (lineField t) := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    module
  rw [hsplit]
  change LinearMap.trace ℝ (TangentSpace 𝓘(ℝ) t)
      ((((h t • L) + (d% h t)).toLinearMap).smulRight (lineField t)) =
    deriv h t + h t * (deriv a t / (2 * a t))
  rw [LinearMap.trace_smulRight]
  change (h t • L) (lineField t) + (d% h t) (lineField t) =
    deriv h t + h t * (deriv a t / (2 * a t))
  rw [smul_apply, smul_eq_mul]
  have hL : L (lineField t) = deriv a t / (2 * a t) := by
    rw [show L (lineField t) = (2 * a t)⁻¹ * (d% a t) (lineField t) by rfl]
    change (2 * a t)⁻¹ * toR (mfderiv 𝓘(ℝ) 𝓘(ℝ) a t (lineField t)) = _
    rw [toR_mfderiv_real_apply, toR_lineField, one_mul]
    ring
  have hh' : (d% h t) (lineField t) = deriv h t := by
    change toR (mfderiv 𝓘(ℝ) 𝓘(ℝ) h t (lineField t)) = _
    rw [toR_mfderiv_real_apply, toR_lineField, one_mul]
  rw [hL, hh']
  ring

theorem laplacian_of_metricCoefficient
    (g : SmoothRiemannianMetric 𝓘(ℝ) ℝ) (a : ℝ → ℝ)
    (hg : ∀ t (v w : TangentSpace 𝓘(ℝ) t),
      g.inner t v w = a t * toR v * toR w)
    (ha : ∀ t, 0 < a t) {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    laplacian (leviCivitaConnection g) g f t =
      (a t)⁻¹ * deriv (deriv f) t - deriv a t / (2 * a t ^ 2) * deriv f t := by
  let h : ℝ → ℝ := fun y => deriv f y / a y
  have hq_smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun y => g.inner y (lineField y) (lineField y)) :=
    Metric.contMDiff_metric_inner g lineField lineField
  have ha_contDiff : ContDiffAt ℝ 1 a t := by
    have h := hq_smooth.contDiff.contDiffAt (x := t)
    rw [lineField_inner_eq g a hg] at h
    exact h.of_le (by simp)
  have ha_diff : DifferentiableAt ℝ a t :=
    ha_contDiff.differentiableAt (by norm_num)
  have hderiv_diff : DifferentiableAt ℝ (deriv f) t :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hh : MDiffAt h t :=
    hderiv_diff.mdifferentiableAt.div ha_diff.mdifferentiableAt (ha t).ne'
  have hgrad : gradientFun g f = fun y => h y • lineField y :=
    funext (fun y => gradientFun_eq_smul_lineField g a hg ha (f := f) (t := y))
  rw [laplacian, hgrad, divergence_smul_lineField g a hg ha hh]
  change deriv (deriv f / a) t + deriv f t / a t * (deriv a t / (2 * a t)) =
    (a t)⁻¹ * deriv (deriv f) t - deriv a t / (2 * a t ^ 2) * deriv f t
  rw [deriv_div hderiv_diff ha_diff (ha t).ne']
  field_simp [(ha t).ne']
  ring

end DifferentialGeometry.Geometry.Operator
