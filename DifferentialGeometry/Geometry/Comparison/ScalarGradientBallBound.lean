import DifferentialGeometry.Geometry.Metric.PathLength
import DifferentialGeometry.Analysis.Calculus.Derivative.Curve

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Analysis.Calculus

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def localPropagationRadius (C : ℝ) : ℝ := 1 / (20 * (C + 1))

private theorem localPropagationRadius_pos {C : ℝ} (h : 0 ≤ C) :
    0 < localPropagationRadius C := by
  unfold localPropagationRadius
  positivity

private theorem mul_localPropagationRadius_lt {C : ℝ} (h : 0 ≤ C) :
    C * localPropagationRadius C < 1 / 20 := by
  unfold localPropagationRadius
  rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

private theorem one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three :
    (1 : ℝ) / 10 < (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹ := by
  have h2p : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h2 : Real.sqrt 2 ≤ 1.415 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg (3 : ℝ)]
  have hA : (1 : ℝ) / 1.415 ≤ 1 / Real.sqrt 2 := one_div_le_one_div_of_le h2p h2
  have hB : (1 : ℝ) / Real.sqrt 3 ≤ 1 / 1.732 := one_div_le_one_div_of_le (by norm_num) h3
  have hnum : (1 : ℝ) / 10 < 1 / 1.415 - 1 / 1.732 := by norm_num
  rw [inv_eq_one_div, inv_eq_one_div]
  linarith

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
    (hint : (∫⁻ w in Ioo c d, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B) :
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
  have hsub' : Ioo a b ⊆ Ioo c d := by
    intro w hw
    have hwI : w ∈ Icc a b := ⟨hw.1.le, hw.2.le⟩
    have hca : c ≤ a := (hsub ⟨le_rfl, hab⟩).1
    have hbd : b ≤ d := (hsub ⟨hab, le_rfl⟩).2
    exact ⟨lt_of_le_of_lt hca hw.1, lt_of_lt_of_le hw.2 hbd⟩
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
    have h3 : (∫⁻ w in Ioc a b, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B := by
      calc (∫⁻ w in Ioc a b, ENNReal.ofReal (v w))
          = ∫⁻ w in Ioo a b, ENNReal.ofReal (v w) :=
            setLIntegral_congr Ioo_ae_eq_Ioc.symm
        _ ≤ ∫⁻ w in Ioo c d, ENNReal.ofReal (v w) :=
            lintegral_mono_set hsub'
        _ ≤ ENNReal.ofReal B := hint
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

theorem scalar_le_on_ball_of_gradient_bound
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {C Q : ℝ} {z y : M} (hC : 0 ≤ C) (hQ : 0 < Q) (U : Set M)
    (hU : riemannianBallOf g z (2 * (localPropagationRadius C / Real.sqrt Q)) ⊆ U)
    (hgrad : ∀ w ∈ U, 2 * Q ≤ f w → ∀ v : TangentSpace I w,
      |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f w v)| ≤
        2 * C * (f w * Real.sqrt (f w)) * Real.sqrt (g.inner w v v))
    (hz : f z ≤ Q)
    (hy : y ∈ riemannianClosedBallOf g z (localPropagationRadius C / Real.sqrt Q)) :
    f y ≤ 3 * Q := by
  have hcpos : 0 < localPropagationRadius C := localPropagationRadius_pos hC
  have hcsmall : C * localPropagationRadius C < 1 / 20 := mul_localPropagationRadius_lt hC
  have hradpos : 0 < localPropagationRadius C / Real.sqrt Q :=
    div_pos hcpos (Real.sqrt_pos.2 hQ)
  have hsqP : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  obtain ⟨gamma, hgamma, hgamma0, hgamma1, hlen, hdist⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_path_pathELength_lt_and_edist_lt_of_mem_closedBall
      g hradpos.le hradpos hy
  have hlen2 : metricPathELength g gamma 0 1 <
      ENNReal.ofReal (2 * (localPropagationRadius C / Real.sqrt Q)) := by
    convert hlen using 2
    ring
  have hdist2 : ∀ t ∈ Icc (0 : ℝ) 1,
      riemannianEDistOf g z (gamma t) <
        ENNReal.ofReal (2 * (localPropagationRadius C / Real.sqrt Q)) := by
    intro t ht
    convert hdist t ht using 2
    ring
  have hgammaU : ∀ t ∈ Icc (0 : ℝ) 1, gamma t ∈ U := by
    intro t ht
    apply hU
    change riemannianEDistOf g z (gamma t) <
      ENNReal.ofReal (2 * (localPropagationRadius C / Real.sqrt Q))
    exact hdist2 t ht
  have hspeed2 : (∫⁻ w in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
      (g.inner (gamma w) (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)
        (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)))) ≤
      ENNReal.ofReal (2 * (localPropagationRadius C / Real.sqrt Q)) := by
    rw [← metricPathELength_eq]
    exact hlen2.le
  have hbudnn : (0 : ℝ) ≤ 2 * (localPropagationRadius C / Real.sqrt Q) := by
    positivity
  have hcont : ContinuousOn (fun sig : ℝ => f (gamma sig)) (Icc 0 1) :=
    (hf.continuous.comp hgamma.continuous).continuousOn
  have hkey : ∀ t ∈ Icc (0 : ℝ) 1, f (gamma t) ≤ 3 * Q := by
    refine forall_le_of_no_crossing (B := 2 * Q) (C := 3 * Q) (by linarith) hcont ?_
    intro uu vv h0u huv hv1 hge hstart hend
    have hsub : Icc uu vv ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0u hv1
    have hpos : ∀ w ∈ Icc uu vv, 0 < f (gamma w) := by
      intro w hw
      exact lt_of_lt_of_le (by linarith) (hge w hw)
    have hderiv : ∀ w ∈ Icc uu vv,
        HasDerivAt (fun sig : ℝ => (Real.sqrt (f (gamma sig)))⁻¹)
          (-(1 / (2 * Real.sqrt (f (gamma w))) *
              (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f (gamma w)
                (mfderiv 𝓘(ℝ, ℝ) I gamma w 1))) /
              Real.sqrt (f (gamma w)) ^ 2) w := by
      intro w hw
      exact hasDerivAt_inv_sqrt
        (hasDerivAt_comp_mfderiv_along I f gamma w
          (hf.mdifferentiableAt (by norm_num))
          (hgamma.mdifferentiableAt (by norm_num)))
        (hpos w hw)
    have hbdd : ∀ w ∈ Icc uu vv,
        |-(1 / (2 * Real.sqrt (f (gamma w))) *
            (show ℝ from mfderiv I 𝓘(ℝ, ℝ) f (gamma w)
              (mfderiv 𝓘(ℝ, ℝ) I gamma w 1))) /
            Real.sqrt (f (gamma w)) ^ 2| ≤
          C * Real.sqrt (g.inner (gamma w)
            (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)
            (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)) := by
      intro w hw
      refine abs_deriv_inv_sqrt_le (hpos w hw) ?_
      have hgd := hgrad (gamma w) (hgammaU w (hsub hw)) (hge w hw)
        (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)
      have hring : 2 * (C * Real.sqrt (g.inner (gamma w)
            (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)
            (mfderiv 𝓘(ℝ, ℝ) I gamma w 1))) *
          (f (gamma w) * Real.sqrt (f (gamma w))) =
        2 * C * (f (gamma w) * Real.sqrt (f (gamma w))) *
          Real.sqrt (g.inner (gamma w)
            (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)
            (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)) := by
        ring
      rw [hring]
      exact hgd
    have hbud : |(Real.sqrt (f (gamma vv)))⁻¹ -
        (Real.sqrt (f (gamma uu)))⁻¹| ≤
          C * (2 * (localPropagationRadius C / Real.sqrt Q)) :=
      abs_sub_le_of_hasDerivAt_of_lintegral_le
        (f := fun sig : ℝ => (Real.sqrt (f (gamma sig)))⁻¹)
        (a := uu) (b := vv)
        (v := fun w : ℝ => Real.sqrt (g.inner (gamma w)
          (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)
          (mfderiv 𝓘(ℝ, ℝ) I gamma w 1)))
        huv hsub hC hbudnn hderiv hbdd hspeed2
    have huupos : 0 < f (gamma uu) := hpos uu (left_mem_Icc.2 huv)
    have hstart' : f (gamma uu) ≤ max (2 * Q) (f (gamma 0)) := hstart
    rw [hgamma0] at hstart'
    have hstart2 : f (gamma uu) ≤ 2 * Q := by
      exact hstart'.trans (max_le le_rfl (hz.trans (by linarith)))
    have hA : (Real.sqrt (2 * Q))⁻¹ ≤ (Real.sqrt (f (gamma uu)))⁻¹ := by
      have h2 := one_div_le_one_div_of_le (Real.sqrt_pos.2 huupos)
        (Real.sqrt_le_sqrt hstart2)
      rwa [one_div, one_div] at h2
    have hB : (Real.sqrt (f (gamma vv)))⁻¹ ≤ (Real.sqrt (3 * Q))⁻¹ := by
      have h2 := one_div_le_one_div_of_le
        (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 3 * Q))
        (Real.sqrt_le_sqrt hend)
      rwa [one_div, one_div] at h2
    have hgapEq : (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ =
        ((Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹) * (Real.sqrt Q)⁻¹ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_inv, mul_inv]
      ring
    have hbudEq : C * (2 * (localPropagationRadius C / Real.sqrt Q)) =
        2 * (C * localPropagationRadius C) * (Real.sqrt Q)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    have hnum : 2 * (C * localPropagationRadius C) <
        (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹ := by
      linarith [one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three, hcsmall]
    have hfin : C * (2 * (localPropagationRadius C / Real.sqrt Q)) <
        (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ := by
      rw [hgapEq, hbudEq]
      exact mul_lt_mul_of_pos_right hnum (inv_pos.2 hsqP)
    have hdrop : (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ ≤
        C * (2 * (localPropagationRadius C / Real.sqrt Q)) := by
      refine le_trans ?_ hbud
      linarith [hA, hB, neg_le_abs ((Real.sqrt (f (gamma vv)))⁻¹ -
        (Real.sqrt (f (gamma uu)))⁻¹)]
    linarith
  have h1 : f (gamma 1) ≤ 3 * Q := hkey 1 ⟨by norm_num, le_rfl⟩
  rwa [hgamma1] at h1

end DifferentialGeometry.Geometry.Comparison
