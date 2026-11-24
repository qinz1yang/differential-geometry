module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import DifferentialGeometry.Analysis.Calculus.LocallyLipschitzExponentialProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

@[expose] public section

section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval

namespace LocallyLipschitzOn

variable {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {a b : ℝ}

theorem absolutelyContinuousOnInterval
    (hf : LocallyLipschitzOn (uIcc a b) f) : AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith_of_compact isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

end LocallyLipschitzOn

namespace AbsolutelyContinuousOnInterval

variable {f rho phi v c : ℝ → ℝ} {a b : ℝ}

theorem integral_weighted_deriv_mul
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hrho : AbsolutelyContinuousOnInterval rho a b)
    (hphi : AbsolutelyContinuousOnInterval phi a b)
    (hv : v =ᵐ[volume.restrict (uIoc a b)] deriv f)
    (hrhoDeriv : deriv rho =ᵐ[volume.restrict (uIoc a b)] fun t => c t * rho t) :
    (∫ t in a..b, rho t * (v t + c t * f t) * phi t) =
      rho b * f b * phi b - rho a * f a * phi a -
        ∫ t in a..b, rho t * f t * deriv phi t := by
  have hbase := (hrho.fun_mul hf).integral_mul_deriv_eq_deriv_mul hphi
  have hderiv : (∫ t in a..b, deriv (fun s => rho s * f s) t * phi t) =
      ∫ t in a..b, rho t * (v t + c t * f t) * phi t := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [hv, hrhoDeriv, ae_restrict_of_ae hf.ae_differentiableAt,
      ae_restrict_of_ae hrho.ae_differentiableAt,
      ae_restrict_mem measurableSet_uIoc] with t hvt hrt hft hrhot ht
    have hmul := (hrhot (uIoc_subset_uIcc ht)).hasDerivAt.mul
      (hft (uIoc_subset_uIcc ht)).hasDerivAt
    change HasDerivAt (fun s => rho s * f s) _ t at hmul
    rw [hmul.deriv, hrt, ← hvt]
    ring
  rw [hderiv] at hbase
  linarith only [hbase]

theorem integral_weighted_deriv_mul_eq_neg
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hrho : AbsolutelyContinuousOnInterval rho a b)
    (hphi : AbsolutelyContinuousOnInterval phi a b)
    (hv : v =ᵐ[volume.restrict (uIoc a b)] deriv f)
    (hrhoDeriv : deriv rho =ᵐ[volume.restrict (uIoc a b)] fun t => c t * rho t)
    (hleft : phi a = 0) (hright : phi b = 0) :
    (∫ t in a..b, rho t * (v t + c t * f t) * phi t) =
      -(∫ t in a..b, rho t * f t * deriv phi t) := by
  simpa only [hleft, hright, mul_zero, sub_zero, zero_sub] using
    hf.integral_weighted_deriv_mul hrho hphi hv hrhoDeriv

end AbsolutelyContinuousOnInterval

namespace DifferentialGeometry.Analysis

variable {X : Type*} [MeasurableSpace X] {mu : Measure X} [SFinite mu]
  {u rho phi v c : ℝ → X → ℝ} {a b : ℝ}

theorem integral_integral_weighted_time_deriv
    (hu : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => u t x) a b)
    (hrho : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => rho t x) a b)
    (hphi : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => phi t x) a b)
    (hv : ∀ᵐ x ∂mu, (fun t => v t x) =ᵐ[volume.restrict (uIoc a b)]
      deriv (fun t => u t x))
    (hrhoDeriv : ∀ᵐ x ∂mu, deriv (fun t => rho t x) =ᵐ[volume.restrict (uIoc a b)]
      fun t => c t x * rho t x)
    (hboundary : ∀ᵐ x ∂mu, phi a x = 0 ∧ phi b x = 0)
    (hleft : Integrable (fun p : ℝ × X =>
      rho p.1 p.2 * (v p.1 p.2 + c p.1 p.2 * u p.1 p.2) * phi p.1 p.2)
      ((volume.restrict (uIoc a b)).prod mu))
    (hright : Integrable (fun p : ℝ × X =>
      rho p.1 p.2 * u p.1 p.2 * deriv (fun t => phi t p.2) p.1)
      ((volume.restrict (uIoc a b)).prod mu)) :
    (∫ t in a..b, ∫ x, rho t x * (v t x + c t x * u t x) * phi t x ∂mu) =
      -(∫ t in a..b, ∫ x, rho t x * u t x * deriv (fun s => phi s x) t ∂mu) := by
  rw [intervalIntegral_integral_swap hleft, intervalIntegral_integral_swap hright,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hu, hrho, hphi, hv, hrhoDeriv, hboundary]
    with x hux hrhox hphix hvx hrhoDerivx hboundaryx
  exact hux.integral_weighted_deriv_mul_eq_neg hrhox hphix hvx hrhoDerivx
    hboundaryx.1 hboundaryx.2

theorem integral_integral_weighted_time_deriv_of_locallyLipschitzOn
    (hu : ∀ᵐ x ∂mu, LocallyLipschitzOn (uIcc a b) (fun t => u t x))
    (hrho : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => rho t x) a b)
    (hphi : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t => phi t x) a b)
    (hrhoDeriv : ∀ᵐ x ∂mu, deriv (fun t => rho t x) =ᵐ[volume.restrict (uIoc a b)]
      fun t => c t x * rho t x)
    (hboundary : ∀ᵐ x ∂mu, phi a x = 0 ∧ phi b x = 0)
    (hleft : Integrable (fun p : ℝ × X => rho p.1 p.2 *
      (deriv (fun t => u t p.2) p.1 + c p.1 p.2 * u p.1 p.2) * phi p.1 p.2)
      ((volume.restrict (uIoc a b)).prod mu))
    (hright : Integrable (fun p : ℝ × X =>
      rho p.1 p.2 * u p.1 p.2 * deriv (fun t => phi t p.2) p.1)
      ((volume.restrict (uIoc a b)).prod mu)) :
    (∫ t in a..b, ∫ x, rho t x *
      (deriv (fun s => u s x) t + c t x * u t x) * phi t x ∂mu) =
      -(∫ t in a..b, ∫ x, rho t x * u t x * deriv (fun s => phi s x) t ∂mu) :=
  integral_integral_weighted_time_deriv
    (hu.mono fun _ hx => hx.absolutelyContinuousOnInterval) hrho hphi
    (Eventually.of_forall fun _ => Filter.EventuallyEq.rfl) hrhoDeriv hboundary hleft hright

end DifferentialGeometry.Analysis

end
end

noncomputable section

namespace DifferentialGeometry.Analysis

open Filter MeasureTheory Set
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {mu : Measure E} [SFinite mu]

theorem integral_exp_neg_mul_time_deriv_add_cometric_nonneg
    {a b : ℝ} (hab : a ≤ b) {Ω : Set (ℝ × E)}
    (w c : ℝ → ℝ) (ell rho R phi : ℝ × E → ℝ)
    (B : ℝ × E → (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hw : ∀ z ∈ Ω, 0 ≤ w z.1)
    (hwLip : LocallyLipschitzOn Ω (fun z ↦ w z.1))
    (hellLip : LocallyLipschitzOn Ω ell)
    (hwTime : LocallyLipschitzOn (uIcc a b) w)
    (hellTime : ∀ᵐ x ∂mu,
      LocallyLipschitzOn (uIcc a b) (fun t ↦ ell (t, x)))
    (hwDeriv : ∀ᵐ t ∂volume.restrict (uIoc a b), HasDerivAt w (-c t * w t) t)
    (hellDiff : ∀ᵐ z ∂(volume.restrict (uIoc a b)).prod mu,
      DifferentiableAt ℝ (fun t ↦ ell (t, z.2)) z.1 ∧
      DifferentiableAt ℝ (fun x ↦ ell (z.1, x)) z.2)
    (hrho : ∀ᵐ x ∂mu, AbsolutelyContinuousOnInterval (fun t ↦ rho (t, x)) a b)
    (hrhoDeriv : ∀ᵐ x ∂mu,
      deriv (fun t ↦ rho (t, x)) =ᵐ[volume.restrict (uIoc a b)]
        fun t ↦ R (t, x) * rho (t, x))
    (hphi : ContDiff ℝ 1 phi) (hphiCompact : HasCompactSupport phi)
    (hphiSupport : tsupport phi ⊆ Ω) (hphiNonneg : ∀ z, 0 ≤ phi z)
    (hphiBoundary : ∀ᵐ x ∂mu, phi (a, x) = 0 ∧ phi (b, x) = 0)
    (hweak : ∀ psi : ℝ × E → ℝ, LocallyLipschitzOn Ω psi →
      HasCompactSupport psi → tsupport psi ⊆ Ω → (∀ z, 0 ≤ psi z) →
      Integrable (fun z ↦ rho z *
        ((deriv (fun t ↦ ell (t, z.2)) z.1 +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2) - R z + c z.1) * psi z +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ psi (z.1, x)) z.2)))
        ((volume.restrict (uIoc a b)).prod mu) →
      0 ≤ ∫ z, rho z *
        ((deriv (fun t ↦ ell (t, z.2)) z.1 +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2) - R z + c z.1) * psi z +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ psi (z.1, x)) z.2))
        ∂(volume.restrict (uIoc a b)).prod mu)
    (hspace : Integrable (fun z ↦ rho z * (w z.1 * Real.exp (-ell z)) *
      B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
        (fderiv ℝ (fun x ↦ phi (z.1, x)) z.2))
      ((volume.restrict (uIoc a b)).prod mu))
    (htime : Integrable (fun z ↦ rho z *
      (deriv (fun t ↦ w t * Real.exp (-ell (t, z.2))) z.1 +
        R z * (w z.1 * Real.exp (-ell z))) * phi z)
      ((volume.restrict (uIoc a b)).prod mu))
    (htest : Integrable (fun z ↦ rho z * (w z.1 * Real.exp (-ell z)) *
      deriv (fun t ↦ phi (t, z.2)) z.1)
      ((volume.restrict (uIoc a b)).prod mu)) :
    0 ≤ ∫ z, rho z * (w z.1 * Real.exp (-ell z)) *
      (deriv (fun t ↦ phi (t, z.2)) z.1 +
        B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
          (fderiv ℝ (fun x ↦ phi (z.1, x)) z.2))
      ∂(volume.restrict (uIoc a b)).prod mu := by
  let nu := (volume.restrict (uIoc a b)).prod mu
  let u : ℝ × E → ℝ := fun z ↦ w z.1 * Real.exp (-ell z)
  let psi : ℝ × E → ℝ := fun z ↦ u z * phi z
  let spatial : ℝ × E → ℝ := fun z ↦ rho z * u z *
    B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
      (fderiv ℝ (fun x ↦ phi (z.1, x)) z.2)
  let temporal : ℝ × E → ℝ := fun z ↦ rho z *
    (deriv (fun t ↦ u (t, z.2)) z.1 + R z * u z) * phi z
  let tested : ℝ × E → ℝ := fun z ↦ rho z * u z *
    deriv (fun t ↦ phi (t, z.2)) z.1
  let residual : ℝ × E → ℝ := fun z ↦ rho z *
    ((deriv (fun t ↦ ell (t, z.2)) z.1 +
      B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
        (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2) - R z + c z.1) * psi z +
      B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
        (fderiv ℝ (fun x ↦ psi (z.1, x)) z.2))
  have hpsiLip : LocallyLipschitzOn Ω psi :=
    locallyLipschitzOn_mul_exp_neg_mul hwLip hellLip
      hphi.locallyLipschitz.locallyLipschitzOn
  have hpsiCompact : HasCompactSupport psi := hphiCompact.mul_left
  have hpsiSupport : tsupport psi ⊆ Ω :=
    tsupport_mul_subset_right.trans hphiSupport
  have hpsiNonneg : ∀ z, 0 ≤ psi z :=
    mul_exp_neg_mul_nonneg_of_tsupport_subset hw hphiNonneg hphiSupport
  have hphiSpace (t : ℝ) (x : E) : DifferentiableAt ℝ (fun y ↦ phi (t, y)) x :=
    (hphi.differentiable (by norm_num)).differentiableAt.comp x
      ((differentiableAt_const (c := t)).prodMk differentiableAt_id)
  have hnormProd : ∀ᵐ z ∂nu, HasDerivAt w (-c z.1 * w z.1) z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hwDeriv
  have hresidual : residual =ᵐ[nu] fun z ↦ spatial z - temporal z := by
    filter_upwards [hellDiff, hnormProd] with z hz hwz
    have huSpace : DifferentiableAt ℝ (fun x ↦ u (z.1, x)) z.2 :=
      (differentiableAt_const (c := w z.1)).mul hz.2.neg.exp
    have huDeriv : fderiv ℝ (fun x ↦ u (z.1, x)) z.2 =
        -(u z • fderiv ℝ (fun x ↦ ell (z.1, x)) z.2) := by
      simpa only [u, fderiv_const_apply, smul_zero, zero_sub] using
        fderiv_mul_exp_neg (differentiableAt_const (c := w z.1)) hz.2
    have hpsiDeriv : fderiv ℝ (fun x ↦ psi (z.1, x)) z.2 =
        u z • fderiv ℝ (fun x ↦ phi (z.1, x)) z.2 +
          phi z • (-(u z • fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)) := by
      rw [show (fun x ↦ psi (z.1, x)) =
        (fun x ↦ u (z.1, x) * phi (z.1, x)) from rfl]
      rw [fderiv_fun_mul huSpace (hphiSpace z.1 z.2), huDeriv]
    have huTimeDeriv : deriv (fun t ↦ u (t, z.2)) z.1 =
        -u z * (deriv (fun t ↦ ell (t, z.2)) z.1 + c z.1) := by
      have hh := hwz.mul hz.1.hasDerivAt.neg.exp
      change HasDerivAt (fun t => u (t, z.2)) _ z.1 at hh
      rw [hh.deriv]
      dsimp only [u, Pi.neg_apply]
      ring
    dsimp only [residual, spatial, temporal]
    rw [hpsiDeriv, huTimeDeriv]
    dsimp only [psi]
    simp only [map_add, map_smul, map_neg, smul_eq_mul]
    ring
  have hspatial : Integrable spatial nu := hspace
  have htemporal : Integrable temporal nu := htime
  have htested : Integrable tested nu := htest
  have hresInt : Integrable residual nu :=
    (hspatial.sub htemporal).congr hresidual.symm
  have hnonneg : 0 ≤ ∫ z, residual z ∂nu :=
    hweak psi hpsiLip hpsiCompact hpsiSupport hpsiNonneg hresInt
  have huLip : ∀ᵐ x ∂mu,
      LocallyLipschitzOn (uIcc a b) (fun t ↦ u (t, x)) :=
    hellTime.mono fun x hx ↦ locallyLipschitzOn_mul_exp_neg hwTime hx
  have hphiTime : ∀ᵐ x ∂mu,
      AbsolutelyContinuousOnInterval (fun t ↦ phi (t, x)) a b := by
    apply Eventually.of_forall
    intro x
    have hc : ContDiff ℝ 1 (fun t ↦ phi (t, x)) :=
      hphi.comp (contDiff_id.prodMk contDiff_const)
    exact hc.locallyLipschitz.locallyLipschitzOn.absolutelyContinuousOnInterval
  have hparts := integral_integral_weighted_time_deriv_of_locallyLipschitzOn
    huLip hrho hphiTime hrhoDeriv hphiBoundary htime htest
  have htemporalEq : (∫ z, temporal z ∂nu) = -(∫ z, tested z ∂nu) := by
    rw [integral_prod temporal htemporal, integral_prod tested htested]
    simpa only [intervalIntegral.integral_of_le hab, uIoc_of_le hab,
      temporal, tested, u] using hparts
  have hresEq : (∫ z, residual z ∂nu) =
      (∫ z, spatial z ∂nu) + ∫ z, tested z ∂nu := by
    rw [integral_congr_ae hresidual, integral_sub hspatial htemporal,
      htemporalEq, sub_neg_eq_add]
  rw [hresEq] at hnonneg
  have hfinal : (∫ z, spatial z ∂nu) + ∫ z, tested z ∂nu =
      ∫ z, rho z * u z *
        (deriv (fun t ↦ phi (t, z.2)) z.1 +
          B z (fderiv ℝ (fun x ↦ ell (z.1, x)) z.2)
            (fderiv ℝ (fun x ↦ phi (z.1, x)) z.2)) ∂nu := by
    rw [← integral_add hspatial htested]
    apply integral_congr_ae
    exact Eventually.of_forall fun z ↦ by
      dsimp only [spatial, tested]
      ring
  rwa [hfinal] at hnonneg

end DifferentialGeometry.Analysis
