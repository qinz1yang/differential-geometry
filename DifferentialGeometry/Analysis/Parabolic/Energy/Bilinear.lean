module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.ForcedTimeH1Energy

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis.Parabolic.Energy

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private theorem energy_bound_of_coercivity_algebra
    (lam K C0 C1 Cf Cr e f b d s r u p : ℝ) (hlam : 0 < lam)
    (he : f ≤ (3 * K / 2) * b + d)
    (hcoer : lam / 2 * e ≤ f + C0 * u)
    (hnegative : d ≤ s)
    (hsource : s ≤ lam / 4 * e + Cf * p + Cr * u)
    (hmassbound : (3 * K / 2) * b ≤ (3 * K / 2) * (C1 * r)) :
    e ≤ (4 / lam) * ((3 * K / 2) * C1 * r + (C0 + Cr) * u + Cf * p) := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hlam).mpr
  have hb : lam * e ≤ 4 * ((3 * K / 2) * C1 * r + (C0 + Cr) * u + Cf * p) := by
    nlinarith only [he, hcoer, hnegative, hsource, hmassbound]
  nlinarith only [hb]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private theorem integral_neg_bilinear_comp_le_on
    {a b : ℝ} (hab : a ≤ b) (μ : Measure ℝ) (hμ : μ = volume.restrict (Icc a b))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) μ)
    {CF : ℝ} (hCF : ∀ᵐ t ∂μ, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : Lp X 2 μ)
    (ℓ β : Lp (X →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hwmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (u (a + s)))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp X 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (u t) (z t) ∂μ)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζb : ζ (b - a) = 0) :
    (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) ∂μ) ≤
      (3 * (K : ℝ) / 2) * (∫ t, -(B (u t) (L (u t))) ∂μ) +
        ∫ t, ζ (t - a) * -(β t (L (u t))) ∂μ := by
  have he := integral_neg_bilinear_comp_le_of_timeH1_mass_dual_integral_on hab μ hμ
    F hF hCF B u ℓ β w hwmass hwderiv hpair L hBL hBLpos
    hζsmooth hζ hζpos hζlip hζ0 hζb
  have hshift : MeasurePreserving (fun s : ℝ => a + s)
      (timeMeasure (b - a)) (volume.restrict (Icc a b)) := by
    have h := (measurePreserving_add_right volume a).restrict_image_emb
      (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (b - a))
    simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm a] using h
  have h1 : (∫ s, ζ s * -(F (a + s) (u (a + s)) (L (u (a + s))))
        ∂timeMeasure (b - a)) =
      ∫ t in Icc a b, ζ (t - a) * -(F t (u t) (L (u t))) := by
    simpa only [add_sub_cancel_left] using
      hshift.integral_comp (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
        (fun t => ζ (t - a) * -(F t (u t) (L (u t))))
  have h2 : (∫ s, -(B (u (a + s)) (L (u (a + s))))
        ∂timeMeasure (b - a)) =
      ∫ t in Icc a b, -(B (u t) (L (u t))) := by
    simpa only [add_sub_cancel_left] using
      hshift.integral_comp (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
        (fun t => -(B (u t) (L (u t))))
  have h3 : (∫ s, ζ s * -(β (a + s) (L (u (a + s))))
        ∂timeMeasure (b - a)) =
      ∫ t in Icc a b, ζ (t - a) * -(β t (L (u t))) := by
    simpa only [add_sub_cancel_left] using
      hshift.integral_comp (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
        (fun t => ζ (t - a) * -(β t (L (u t))))
  rw [h1, h2, h3] at he
  simpa only [hμ] using he

theorem integral_energy_le_of_coercivity
    {a b : ℝ} (hab : a ≤ b) {μ : Measure ℝ}
    (hμ : μ = volume.restrict (Icc a b))
    (F : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hF : ∀ x y, AEStronglyMeasurable (fun t => F t x y) μ)
    {CF : ℝ} (hCF : ∀ᵐ t ∂μ, ‖F t‖ ≤ CF)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (u : Lp X 2 μ)
    (ℓ β : Lp (X →L[ℝ] ℝ) 2 μ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hwmass : w.toFun =ᵐ[timeMeasure (b - a)] fun s => B (u (a + s)))
    (hwderiv : w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s))
    (hpair : ∀ z : Lp X 2 μ,
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, β t (z t) ∂μ) -
        ∫ t, F t (u t) (z t) ∂μ)
    (L : X →L[ℝ] X)
    (hBL : (-(B.bilinearComp (ContinuousLinearMap.id ℝ X) L)).flip =
      -(B.bilinearComp (ContinuousLinearMap.id ℝ X) L))
    (hBLpos : ∀ x, 0 ≤ -(B x (L x)))
    {ζ : ℝ → ℝ} (hζsmooth : ContDiff ℝ 1 ζ)
    (hζ : MemLp ζ ∞ volume) (hζpos : ∀ᵐ t ∂volume, 0 ≤ ζ t)
    {K : ℝ≥0} (hζlip : LipschitzWith K ζ) (hζ0 : ζ 0 = 0) (hζb : ζ (b - a) = 0)
    {E P : ℝ → ℝ} (hE : Integrable E μ) {lam C0 C1 Cf Cr : ℝ} (hlam : 0 < lam)
    (hcoer : ∀ᵐ t ∂μ, lam / 2 * E t ≤ -(F t (u t) (L (u t))) + C0 * ‖u t‖^2)
    (hmass : ∀ x, -(B x (L x)) ≤ C1 * ‖x‖^2)
    (hsource : |∫ t, ζ (t - a) * β t (L (u t)) ∂μ| ≤
      lam / 4 * (∫ t, ζ (t - a) * E t ∂μ) +
        Cf * (∫ t, ζ (t - a) * P t ∂μ) + Cr * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ)) :
    (∫ t, ζ (t - a) * E t ∂μ) ≤ (4 / lam) *
      ((3 * (K : ℝ) / 2) * C1 * (∫ t, ‖u t‖^2 ∂μ) +
        (C0 + Cr) * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ) +
          Cf * (∫ t, ζ (t - a) * P t ∂μ)) := by
  have he := integral_neg_bilinear_comp_le_on hab μ hμ F hF hCF B u ℓ β w
    hwmass hwderiv hpair L hBL hBLpos hζsmooth hζ hζpos hζlip hζ0 hζb
  have hshift : MeasurePreserving (fun t : ℝ => t - a) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right volume (-a)
  have hχ : MemLp (fun t => ζ (t - a)) ∞ μ := by
    rw [hμ]
    exact (hζ.comp_measurePreserving hshift).restrict _
  have hχpos : ∀ᵐ t ∂μ, 0 ≤ ζ (t - a) := by
    rw [hμ]
    exact (hshift.quasiMeasurePreserving.ae hζpos).filter_mono (ae_mono Measure.restrict_le_self)
  have huI : Integrable (fun t => ‖u t‖^2) μ := (Lp.memLp u).norm.integrable_sq
  have hLE : MemLp (fun t => L (u t)) 2 μ := (Lp.memLp u).continuousLinearMap_comp L
  have hFI : Integrable (fun t => -(F t (u t) (L (u t)))) μ :=
    (integrable_bilinear_of_apply_aestronglyMeasurable F hF hCF
      (Lp.memLp u) hLE).neg
  have hBI : Integrable (fun t => -(B (u t) (L (u t)))) μ :=
    (integrable_bilinear_of_apply_aestronglyMeasurable (fun _ => B)
      (fun _ _ => aestronglyMeasurable_const) (Eventually.of_forall fun _ => le_rfl)
      (Lp.memLp u) hLE).neg
  have hmassI := integral_mono_ae hBI (huI.const_mul C1)
    (Eventually.of_forall fun t => hmass (u t))
  rw [integral_const_mul] at hmassI
  have hcoerI := integral_mono_ae ((hE.mul_of_top_right hχ).const_mul (lam / 2))
    ((hFI.mul_of_top_right hχ).add ((huI.mul_of_top_right hχ).const_mul C0))
      (by
        filter_upwards [hcoer, hχpos] with t ht hζt
        simpa only [Pi.mul_apply, Pi.add_apply, mul_add, mul_assoc, mul_left_comm (ζ (t - a))]
          using mul_le_mul_of_nonneg_left ht hζt)
  simp only [Pi.mul_apply, Pi.add_apply] at hcoerI
  have hsum : (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) +
      C0 * (ζ (t - a) * ‖u t‖^2) ∂μ) =
      (∫ t, ζ (t - a) * -(F t (u t) (L (u t))) ∂μ) +
        C0 * (∫ t, ζ (t - a) * ‖u t‖^2 ∂μ) := by
    rw [integral_add (show Integrable (fun t => ζ (t - a) * -(F t (u t) (L (u t)))) μ from
      hFI.mul_of_top_right hχ)
      (show Integrable (fun t => C0 * (ζ (t - a) * ‖u t‖^2)) μ from
        (huI.mul_of_top_right hχ).const_mul C0), integral_const_mul]
  rw [hsum, integral_const_mul] at hcoerI
  have hnegative : (∫ t, ζ (t - a) * -(β t (L (u t))) ∂μ) ≤
      |∫ t, ζ (t - a) * β t (L (u t)) ∂μ| := by
    simpa only [mul_neg, integral_neg] using
      neg_le_abs (∫ t, ζ (t - a) * β t (L (u t)) ∂μ)
  have hmassbound := mul_le_mul_of_nonneg_left hmassI (show 0 ≤ 3 * (K : ℝ) / 2 by positivity)
  exact energy_bound_of_coercivity_algebra lam (K : ℝ) C0 C1 Cf Cr _ _ _ _ _ _ _ _
    hlam he hcoerI hnegative hsource hmassbound

end DifferentialGeometry.Analysis.Parabolic.Energy
