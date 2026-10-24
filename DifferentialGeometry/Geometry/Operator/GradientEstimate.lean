import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Geometry.Metric.Distance.Ball

set_option autoImplicit false
noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry.Analysis.Calculus
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Operator

private theorem forall_le_of_no_crossing {a b B C : ℝ} {f : ℝ → ℝ}
    (hBC : B < C) (hcont : ContinuousOn f (Icc a b))
    (hno : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (∀ w ∈ Icc u v, B ≤ f w) → f u ≤ max B (f a) → C ≤ f v → False) :
    ∀ t ∈ Icc a b, f t ≤ C := by
  intro t ht
  by_contra hcon
  push Not at hcon
  have hat : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  have hsubT : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl htb
  have hTclosed : IsClosed (Icc a t ∩ f ⁻¹' Ici C) :=
    (hcont.mono hsubT).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hTcompact : IsCompact (Icc a t ∩ f ⁻¹' Ici C) :=
    IsCompact.of_isClosed_subset isCompact_Icc hTclosed inter_subset_left
  have hTne : (Icc a t ∩ f ⁻¹' Ici C).Nonempty := ⟨t, ⟨hat, le_rfl⟩, hcon.le⟩
  obtain ⟨t0, ht0mem, ht0min⟩ := hTcompact.exists_isMinOn hTne continuousOn_id
  have ht0a : a ≤ t0 := ht0mem.1.1
  have ht0t : t0 ≤ t := ht0mem.1.2
  have ht0b : t0 ≤ b := le_trans ht0t htb
  have ht0C : C ≤ f t0 := ht0mem.2
  have hUclosed : IsClosed (Icc a t0 ∩ f ⁻¹' Iic B) :=
    (hcont.mono (Icc_subset_Icc le_rfl ht0b)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hUcompact : IsCompact (Icc a t0 ∩ f ⁻¹' Iic B) :=
    IsCompact.of_isClosed_subset isCompact_Icc hUclosed inter_subset_left
  rcases eq_empty_or_nonempty (Icc a t0 ∩ f ⁻¹' Iic B) with hUe | hUne
  · refine hno a t0 le_rfl ht0a ht0b ?_ (le_max_right _ _) ht0C
    intro w hw
    by_contra hlt
    push Not at hlt
    have hmem : w ∈ Icc a t0 ∩ f ⁻¹' Iic B := ⟨hw, hlt.le⟩
    rw [hUe] at hmem
    exact hmem.elim
  · obtain ⟨t1, ht1mem, ht1max⟩ := hUcompact.exists_isMaxOn hUne continuousOn_id
    have ht1a : a ≤ t1 := ht1mem.1.1
    have ht1t0 : t1 ≤ t0 := ht1mem.1.2
    have ht1B : f t1 ≤ B := ht1mem.2
    have ht1lt : t1 < t0 := by
      rcases lt_or_eq_of_le ht1t0 with h | h
      · exact h
      · rw [h] at ht1B
        linarith
    have habove : ∀ w : ℝ, t1 < w → w ≤ t0 → B < f w := by
      intro w h1 h2
      by_contra hw
      push Not at hw
      have hle : w ≤ t1 :=
        isMaxOn_iff.mp ht1max w ⟨⟨le_trans ht1a h1.le, h2⟩, hw⟩
      linarith
    have hBt1 : B ≤ f t1 := by
      have hsubIoc : Ioc t1 t0 ⊆ Icc a b := by
        intro w hw
        exact ⟨le_trans ht1a hw.1.le, le_trans hw.2 ht0b⟩
      have hcw : Tendsto f (nhdsWithin t1 (Ioc t1 t0)) (nhds (f t1)) :=
        (hcont t1 ⟨ht1a, le_trans ht1t0 ht0b⟩).mono hsubIoc
      have hmem : Ioc t1 t0 ∈ nhdsWithin t1 (Ioi t1) := Ioc_mem_nhdsGT ht1lt
      have htend : Tendsto f (nhdsWithin t1 (Ioi t1)) (nhds (f t1)) :=
        hcw.mono_left (nhdsWithin_le_of_mem hmem)
      refine ge_of_tendsto htend ?_
      filter_upwards [hmem] with w hw using (habove w hw.1 hw.2).le
    refine hno t1 t0 ht1a ht1t0 ht0b ?_ (le_trans ht1B (le_max_left _ _)) ht0C
    intro w hw
    rcases eq_or_lt_of_le hw.1 with h | h
    · rw [← h]
      exact hBt1
    · exact (habove w h hw.2).le

private theorem hasDerivAt_inv_sqrt {f : ℝ → ℝ} {fp tau : ℝ}
    (hf : HasDerivAt f fp tau) (hpos : 0 < f tau) :
    HasDerivAt (fun sigma : ℝ => (Real.sqrt (f sigma))⁻¹)
      (-(1 / (2 * Real.sqrt (f tau)) * fp) / Real.sqrt (f tau) ^ 2) tau := by
  have h1 : HasDerivAt (fun sigma : ℝ => Real.sqrt (f sigma))
      (1 / (2 * Real.sqrt (f tau)) * fp) tau :=
    (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp tau hf
  exact h1.inv (ne_of_gt (Real.sqrt_pos.2 hpos))

private theorem abs_deriv_inv_sqrt_le {R fp K : ℝ}
    (hpos : 0 < R) (hb : |fp| ≤ 2 * K * (R * Real.sqrt R)) :
    |-(1 / (2 * Real.sqrt R) * fp) / Real.sqrt R ^ 2| ≤ K := by
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.2 hpos
  have hsq : Real.sqrt R ^ 2 = R := Real.sq_sqrt hpos.le
  rw [abs_div, abs_neg, abs_mul, hsq, abs_of_pos hpos, div_le_iff₀ hpos,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.sqrt R)),
    div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt R)]
  have heq : 2 * K * (R * Real.sqrt R) = K * R * (2 * Real.sqrt R) := by
    ring
  linarith [hb, heq]

private theorem abs_sub_le_of_hasDerivAt_of_lintegral_le
    {f fp v : ℝ → ℝ} {a b c d K B : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc c d) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hderiv : ∀ w ∈ Icc a b, HasDerivAt f (fp w) w)
    (hbd : ∀ w ∈ Icc a b, |fp w| ≤ K * v w)
    (hint : (∫⁻ w in Icc c d, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B) :
    |f b - f a| ≤ K * B := by
  have hderiv' : ∀ w ∈ uIcc a b, HasDerivAt f (deriv f w) w := by
    intro w hw
    rw [uIcc_of_le hab] at hw
    have h := hderiv w hw
    rw [h.deriv]
    exact h
  have hbd' : ∀ w ∈ Icc a b, |deriv f w| ≤ K * v w := by
    intro w hw
    rw [(hderiv w hw).deriv]
    exact hbd w hw
  have hmono : (∫⁻ w in Ioc a b, ‖deriv f w‖ₑ) ≤
      ENNReal.ofReal K * ENNReal.ofReal B := by
    have h1 : (∫⁻ w in Ioc a b, ‖deriv f w‖ₑ) ≤
        ∫⁻ w in Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w) := by
      refine lintegral_mono_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with w hw
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hbd' w (Ioc_subset_Icc_self hw))
    have h2 : (∫⁻ w in Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w)) =
        ENNReal.ofReal K * ∫⁻ w in Ioc a b, ENNReal.ofReal (v w) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h3 : (∫⁻ w in Ioc a b, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B :=
      le_trans (lintegral_mono_set (Ioc_subset_Icc_self.trans hsub)) hint
    calc (∫⁻ w in Ioc a b, ‖deriv f w‖ₑ)
        ≤ ∫⁻ w in Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w) := h1
      _ = ENNReal.ofReal K * ∫⁻ w in Ioc a b, ENNReal.ofReal (v w) := h2
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := mul_le_mul' le_rfl h3
  have hfin : HasFiniteIntegral (deriv f) (volume.restrict (Ioc a b)) := by
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hintg : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ⟨(stronglyMeasurable_deriv f).aestronglyMeasurable, hfin⟩
  have hFTC : ∫ w in a..b, deriv f w = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hintg
  have hnorm : ‖f b - f a‖ ≤
      (∫⁻ w in Ioc a b, ENNReal.ofReal ‖deriv f w‖).toReal := by
    rw [← hFTC, intervalIntegral.integral_of_le hab]
    exact norm_integral_le_lintegral_norm _
  have heq : (∫⁻ w in Ioc a b, ENNReal.ofReal ‖deriv f w‖) =
      ∫⁻ w in Ioc a b, ‖deriv f w‖ₑ := by
    refine lintegral_congr fun w => ?_
    rw [ofReal_norm]
  rw [heq] at hnorm
  have htoReal : (∫⁻ w in Ioc a b, ‖deriv f w‖ₑ).toReal ≤ K * B := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne hmono
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hB] at h
  rw [Real.norm_eq_abs] at hnorm
  linarith

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_path_lintegral_speed_lt_of_mem_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : ℝ}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    ∃ gamma : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      (∫⁻ tau in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma tau) (mfderiv 𝓘(ℝ, ℝ) I gamma tau (realTangentOne tau))
          (mfderiv 𝓘(ℝ, ℝ) I gamma tau (realTangentOne tau))))) <
        ENNReal.ofReal (r + eta) := by
  have hball : riemannianEDistOf (I := I) g z y ≤ ENNReal.ofReal r := hy
  have hlt : riemannianEDistOf (I := I) g z y < ENNReal.ofReal (r + eta) :=
    lt_of_le_of_lt hball ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).2 (by linarith))
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hlt' : Manifold.riemannianEDist I z y < ENNReal.ofReal (r + eta) := hlt
  obtain ⟨gamma, h0, h1, hsm, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt' zero_lt_one
  refine ⟨gamma, hsm, h0, h1, ?_⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hlen
  refine lt_of_le_of_lt (le_of_eq ?_) hlen
  refine lintegral_congr fun tau => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2

theorem le_four_mul_max_of_gradient_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (u : M → ℝ)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {C q r : ℝ} {x y : M} (hC : 0 ≤ C)
    (hgrad : ∀ w, q < u w → ∀ v : TangentSpace I w,
      |NormedSpace.fromTangentSpace (u w) (mfderiv I 𝓘(ℝ, ℝ) u w v)| ≤
        C * u w * Real.sqrt (u w) * Real.sqrt (g.inner w v v))
    (hmax : 0 < max (u x) q)
    (hr : C * r * Real.sqrt (max (u x) q) ≤ 1 / 4)
    (hy : y ∈ riemannianClosedBallOf (I := I) g x r) :
    u y ≤ 4 * max (u x) q := by
  set N := max (u x) q with hNdef
  have hN : 0 < N := hmax
  set m := Real.sqrt N with hmdef
  have hm : 0 < m := Real.sqrt_pos.2 hN
  have hmsq : m ^ 2 = N := Real.sq_sqrt hN.le
  set r0 := max r 0 with hr0def
  have hr0 : 0 ≤ r0 := le_max_right _ _
  have hy0 : y ∈ riemannianClosedBallOf (I := I) g x r0 :=
    riemannianClosedBallOf_mono (I := I) g x (le_max_left _ _) hy
  have hr0b : C * r0 * m ≤ 1 / 4 := by
    rcases le_total r 0 with h | h
    · rw [hr0def, max_eq_right h]
      norm_num
    · rwa [hr0def, max_eq_left h]
  set eta := 1 / (16 * (C + 1) * m) with heta_def
  have heta : 0 < eta := by positivity
  have hetab : C * eta * m ≤ 1 / 16 := by
    rw [heta_def, show C * (1 / (16 * (C + 1) * m)) * m =
      C / (16 * (C + 1)) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hC]
  obtain ⟨gam, hgam, hgam0, hgam1, hspeed⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I) g hr0 heta hy0
  have hcont : ContinuousOn (fun sig : ℝ => u (gam sig)) (Icc 0 1) :=
    (hu.continuous.comp hgam.continuous).continuousOn
  have hkey : ∀ tau ∈ Icc (0 : ℝ) 1, (fun sig : ℝ => u (gam sig)) tau ≤ 4 * N := by
    refine forall_le_of_no_crossing (B := 9 / 4 * N) (by linarith only [hN]) hcont ?_
    intro uu vv h0u huv hv1 hge hstart hend
    have hsub : Icc uu vv ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0u hv1
    have hpos : ∀ w ∈ Icc uu vv, 0 < u (gam w) := fun w hw =>
      lt_of_lt_of_le (by positivity) (hge w hw)
    have hqw : ∀ w ∈ Icc uu vv, q < u (gam w) := fun w hw =>
      lt_of_lt_of_le (by linarith only [hN, le_max_right (u x) q]) (hge w hw)
    have hderiv : ∀ w ∈ Icc uu vv,
        HasDerivAt (fun sig : ℝ => (Real.sqrt (u (gam sig)))⁻¹)
          (-(1 / (2 * Real.sqrt (u (gam w))) *
              NormedSpace.fromTangentSpace (u (gam w))
                (mfderiv I 𝓘(ℝ, ℝ) u (gam w)
                  (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) /
              Real.sqrt (u (gam w)) ^ 2) w := fun w hw =>
      hasDerivAt_inv_sqrt
        (hasDerivAt_comp_mfderiv_along I u gam w
          (hu.mdifferentiableAt (by simp)) (hgam.mdifferentiableAt (by simp)))
        (hpos w hw)
    have hbdd : ∀ w ∈ Icc uu vv,
        |-(1 / (2 * Real.sqrt (u (gam w))) *
            NormedSpace.fromTangentSpace (u (gam w))
              (mfderiv I 𝓘(ℝ, ℝ) u (gam w)
                (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) /
            Real.sqrt (u (gam w)) ^ 2| ≤
          C / 2 * Real.sqrt ((g.inner (gam w)
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) := by
      intro w hw
      refine abs_deriv_inv_sqrt_le (hpos w hw) ?_
      have hgd := hgrad (gam w) (hqw w hw)
        (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
      refine hgd.trans_eq ?_
      ring
    let speed : ℝ → ℝ := fun w => Real.sqrt (g.inner (gam w)
      (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
      (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))
    have hbud := abs_sub_le_of_hasDerivAt_of_lintegral_le
      (f := fun sig : ℝ => (Real.sqrt (u (gam sig)))⁻¹)
      (a := uu) (b := vv) (v := speed)
      huv hsub (by positivity) (by positivity) hderiv hbdd hspeed.le
    have hstart' : u (gam uu) ≤ max (9 / 4 * N) (u (gam 0)) := hstart
    rw [hgam0] at hstart'
    have hstart2 : u (gam uu) ≤ 9 / 4 * N :=
      hstart'.trans (max_le le_rfl ((le_max_left (u x) q).trans (by linarith only [hN])))
    have hend' : 4 * N ≤ u (gam vv) := hend
    have hsu : Real.sqrt (u (gam uu)) ≤ 3 / 2 * m := by
      calc Real.sqrt (u (gam uu)) ≤ Real.sqrt ((3 / 2 * m) ^ 2) :=
            Real.sqrt_le_sqrt (by rw [mul_pow, hmsq]; linarith only [hstart2])
        _ = 3 / 2 * m := Real.sqrt_sq (by positivity)
    have hsv : 2 * m ≤ Real.sqrt (u (gam vv)) := by
      calc 2 * m = Real.sqrt ((2 * m) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (u (gam vv)) :=
            Real.sqrt_le_sqrt (by rw [mul_pow, hmsq]; linarith only [hend'])
    have hA : (3 / 2 * m)⁻¹ ≤ (Real.sqrt (u (gam uu)))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (hpos uu (left_mem_Icc.2 huv))) hsu
    have hB : (Real.sqrt (u (gam vv)))⁻¹ ≤ (2 * m)⁻¹ :=
      inv_anti₀ (by positivity) hsv
    have hgap : (3 / 2 * m)⁻¹ - (2 * m)⁻¹ ≤ C / 2 * (r0 + eta) := by
      have habs := neg_abs_le ((Real.sqrt (u (gam vv)))⁻¹ -
        (Real.sqrt (u (gam uu)))⁻¹)
      linarith only [hA, hB, habs, hbud]
    have hgapm : (3 / 2 * m)⁻¹ - (2 * m)⁻¹ = 1 / 6 * m⁻¹ := by
      field_simp
      ring
    rw [hgapm] at hgap
    have hmul := mul_le_mul_of_nonneg_right hgap hm.le
    rw [mul_assoc, inv_mul_cancel₀ hm.ne'] at hmul
    nlinarith only [hmul, hr0b, hetab]
  have h1 := hkey 1 ⟨by norm_num, le_rfl⟩
  simp only [hgam1] at h1
  exact h1

end DifferentialGeometry.Geometry.Operator
