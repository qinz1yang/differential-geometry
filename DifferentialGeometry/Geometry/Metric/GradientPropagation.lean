import DifferentialGeometry.Analysis.Calculus.Derivative.Curve
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
noncomputable section
open Set Bundle Filter MeasureTheory
open DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
  [SigmaCompactSpace M] in
private theorem exists_path_lintegral_speed_lt_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : ℝ}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    ∃ gamma : ℝ → M, ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      (∫⁻ tau in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma tau) (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma tau (realTangentOne tau))
          (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma tau (realTangentOne tau))))) <
        ENNReal.ofReal (r + eta) ∧
      ∀ tau ∈ Set.Icc (0 : ℝ) 1,
        riemannianEDistOf (I := I) g z (gamma tau) < ENNReal.ofReal (r + eta) := by
  have hball : riemannianEDistOf (I := I) g z y ≤ ENNReal.ofReal r := hy
  have hlt : riemannianEDistOf (I := I) g z y < ENNReal.ofReal (r + eta) :=
    lt_of_le_of_lt hball ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).2 (by linarith))
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hlt' : Manifold.riemannianEDist I z y < ENNReal.ofReal (r + eta) := hlt
  obtain ⟨gamma, h0, h1, hsm, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt' zero_lt_one
  refine ⟨gamma, hsm, h0, h1, ?_, ?_⟩
  · have hlen' := hlen
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hlen'
    refine lt_of_le_of_lt (le_of_eq ?_) hlen'
    refine lintegral_congr fun tau => ?_
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  · intro tau htau
    have hd : Manifold.riemannianEDist I z (gamma tau) ≤ Manifold.pathELength I gamma 0 tau :=
      Manifold.riemannianEDist_le_pathELength hsm.contMDiffOn h0 rfl htau.1
    have hm : Manifold.pathELength I gamma 0 tau ≤ Manifold.pathELength I gamma 0 1 :=
      Manifold.pathELength_mono le_rfl htau.2
    have hfin : Manifold.riemannianEDist I z (gamma tau) < ENNReal.ofReal (r + eta) :=
      (hd.trans hm).trans_lt hlen
    exact hfin

private theorem forall_le_of_no_crossing {a b B C : ℝ} {f : ℝ → ℝ}
    (hBC : B < C) (hcont : ContinuousOn f (Set.Icc a b))
    (hno : ∀ u v : ℝ, a ≤ u → u ≤ v → v ≤ b →
      (∀ w ∈ Set.Icc u v, B ≤ f w) → f u ≤ max B (f a) → C ≤ f v → False) :
    ∀ t ∈ Set.Icc a b, f t ≤ C := by
  intro t ht
  by_contra hcon
  push Not at hcon
  have hat : a ≤ t := ht.1
  have htb : t ≤ b := ht.2
  have hsubT : Set.Icc a t ⊆ Set.Icc a b := Set.Icc_subset_Icc le_rfl htb
  have hTclosed : IsClosed (Set.Icc a t ∩ f ⁻¹' Set.Ici C) :=
    (hcont.mono hsubT).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hTcompact : IsCompact (Set.Icc a t ∩ f ⁻¹' Set.Ici C) :=
    IsCompact.of_isClosed_subset isCompact_Icc hTclosed Set.inter_subset_left
  have hTne : (Set.Icc a t ∩ f ⁻¹' Set.Ici C).Nonempty := ⟨t, ⟨hat, le_rfl⟩, hcon.le⟩
  obtain ⟨t0, ht0mem, ht0min⟩ := hTcompact.exists_isMinOn hTne continuousOn_id
  have ht0a : a ≤ t0 := ht0mem.1.1
  have ht0t : t0 ≤ t := ht0mem.1.2
  have ht0b : t0 ≤ b := le_trans ht0t htb
  have ht0C : C ≤ f t0 := ht0mem.2
  have hUclosed : IsClosed (Set.Icc a t0 ∩ f ⁻¹' Set.Iic B) :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl ht0b)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hUcompact : IsCompact (Set.Icc a t0 ∩ f ⁻¹' Set.Iic B) :=
    IsCompact.of_isClosed_subset isCompact_Icc hUclosed Set.inter_subset_left
  rcases Set.eq_empty_or_nonempty (Set.Icc a t0 ∩ f ⁻¹' Set.Iic B) with hUe | hUne
  · refine hno a t0 le_rfl ht0a ht0b ?_ (le_max_right _ _) ht0C
    intro w hw
    by_contra hlt
    push Not at hlt
    have hmem : w ∈ Set.Icc a t0 ∩ f ⁻¹' Set.Iic B := ⟨hw, hlt.le⟩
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
      have hsubIoc : Set.Ioc t1 t0 ⊆ Set.Icc a b := by
        intro w hw
        exact ⟨le_trans ht1a hw.1.le, le_trans hw.2 ht0b⟩
      have hcw : Filter.Tendsto f (nhdsWithin t1 (Set.Ioc t1 t0)) (nhds (f t1)) :=
        (hcont t1 ⟨ht1a, le_trans ht1t0 ht0b⟩).mono hsubIoc
      have hmem : Set.Ioc t1 t0 ∈ nhdsWithin t1 (Set.Ioi t1) := Ioc_mem_nhdsGT ht1lt
      have htend : Filter.Tendsto f (nhdsWithin t1 (Set.Ioi t1)) (nhds (f t1)) :=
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
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Set.Icc c d) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hderiv : ∀ w ∈ Set.Icc a b, HasDerivAt f (fp w) w)
    (hbd : ∀ w ∈ Set.Icc a b, |fp w| ≤ K * v w)
    (hint : (∫⁻ w in Set.Icc c d, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B) :
    |f b - f a| ≤ K * B := by
  have hderiv' : ∀ w ∈ Set.uIcc a b, HasDerivAt f (deriv f w) w := by
    intro w hw
    rw [Set.uIcc_of_le hab] at hw
    have h := hderiv w hw
    rw [h.deriv]
    exact h
  have hbd' : ∀ w ∈ Set.Icc a b, |deriv f w| ≤ K * v w := by
    intro w hw
    rw [(hderiv w hw).deriv]
    exact hbd w hw
  have hmono : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ) ≤
      ENNReal.ofReal K * ENNReal.ofReal B := by
    have h1 : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ) ≤
        ∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w) := by
      refine lintegral_mono_ae ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with w hw
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hbd' w (Set.Ioc_subset_Icc_self hw))
    have h2 : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w)) =
        ENNReal.ofReal K * ∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h3 : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w)) ≤ ENNReal.ofReal B :=
      le_trans (lintegral_mono_set (Set.Ioc_subset_Icc_self.trans hsub)) hint
    calc (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ)
        ≤ ∫⁻ w in Set.Ioc a b, ENNReal.ofReal K * ENNReal.ofReal (v w) := h1
      _ = ENNReal.ofReal K * ∫⁻ w in Set.Ioc a b, ENNReal.ofReal (v w) := h2
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal B := mul_le_mul' le_rfl h3
  have hfin : HasFiniteIntegral (deriv f) (volume.restrict (Set.Ioc a b)) := by
    rw [hasFiniteIntegral_iff_enorm]
    exact lt_of_le_of_lt hmono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hintg : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ⟨(stronglyMeasurable_deriv f).aestronglyMeasurable, hfin⟩
  have hFTC : ∫ w in a..b, deriv f w = f b - f a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv' hintg
  have hnorm : ‖f b - f a‖ ≤
      (∫⁻ w in Set.Ioc a b, ENNReal.ofReal ‖deriv f w‖).toReal := by
    rw [← hFTC, intervalIntegral.integral_of_le hab]
    exact norm_integral_le_lintegral_norm _
  have heq : (∫⁻ w in Set.Ioc a b, ENNReal.ofReal ‖deriv f w‖) =
      ∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ := by
    refine lintegral_congr fun w => ?_
    rw [ofReal_norm]
  rw [heq] at hnorm
  have htoReal : (∫⁻ w in Set.Ioc a b, ‖deriv f w‖ₑ).toReal ≤ K * B := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne hmono
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, ENNReal.toReal_ofReal hB] at h
  rw [Real.norm_eq_abs] at hnorm
  linarith

theorem one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three :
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

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [IsManifold I 1 M]
  [T2Space M] [SigmaCompactSpace M] in
private theorem hasDerivAt_comp {f : M → ℝ} {gamma : ℝ → M} {tau : ℝ}
    (hf : MDifferentiableAt I (modelWithCornersSelf ℝ ℝ) f (gamma tau))
    (hgamma : MDifferentiableAt (modelWithCornersSelf ℝ ℝ) I gamma tau) :
    HasDerivAt (fun sigma : ℝ => f (gamma sigma))
      ((NormedSpace.fromTangentSpace (f (gamma tau)))
        (mfderiv I (modelWithCornersSelf ℝ ℝ) f (gamma tau)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I gamma tau (realTangentOne tau)))) tau := by
  exact hasDerivAt_comp_mfderiv_along I f gamma tau hf hgamma

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 1 M] [T2Space M]
  [SigmaCompactSpace M] in
theorem le_on_ball_of_gradient_bound_on_open
    {g : SmoothRiemannianMetric I M} {f : M → ℝ} (hf : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ f)
    {C Q r : ℝ} {z y : M} (hC : 0 ≤ C) (hQ : 0 < Q) (hr : 0 < r)
    (hsmall : C * (2 * r) * Real.sqrt Q < (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹) (U : Set M)
    (hU : riemannianBallOf (I := I) g z (2 * r) ⊆ U)
    (hgrad : ∀ w ∈ U, 2 * Q ≤ f w → ∀ v : TangentSpace I w,
      |(NormedSpace.fromTangentSpace (f w))
        (mfderiv I (modelWithCornersSelf ℝ ℝ) f w v)| ≤
        2 * C * (f w * Real.sqrt (f w)) * Real.sqrt (g.inner w v v))
    (hz : f z ≤ Q)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    f y ≤ 3 * Q := by
  have hradpos : 0 < r := hr
  have hsqP : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  obtain ⟨gam, hgam, hgam0, hgam1, hspeed, hgamdist⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I) g (r := r)
      (eta := r) hr.le hr hy
  have hgamU : ∀ w ∈ Set.Icc (0 : ℝ) 1, gam w ∈ U := by
    intro w hw
    apply hU
    change riemannianEDistOf (I := I) g z (gam w) < ENNReal.ofReal (2 * r)
    rw [two_mul]
    exact hgamdist w hw
  have hspeed2 := hspeed.le
  rw [show r + r = 2 * r from by ring] at hspeed2
  have hbudnn : (0 : ℝ) ≤ 2 * r := by positivity
  have hkey : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (gam t) ≤ 3 * Q := by
    have hcont : ContinuousOn (fun sig : ℝ => f (gam sig)) (Set.Icc 0 1) :=
      (hf.continuous.comp hgam.continuous).continuousOn
    refine forall_le_of_no_crossing (B := 2 * Q) (by linarith) hcont ?_
    intro uu vv h0u huv hv1 hge hstart hend
    have hsub : Set.Icc uu vv ⊆ Set.Icc (0 : ℝ) 1 := Icc_subset_Icc h0u hv1
    have hpos : ∀ w ∈ Set.Icc uu vv, 0 < f (gam w) := by
      intro w hw
      exact lt_of_lt_of_le (by linarith) (hge w hw)
    have hderiv : ∀ w ∈ Set.Icc uu vv,
        HasDerivAt (fun sig : ℝ => (Real.sqrt (f (gam sig)))⁻¹)
          (-(1 / (2 * Real.sqrt (f (gam w))) *
              (NormedSpace.fromTangentSpace (f (gam w)))
                (mfderiv I (modelWithCornersSelf ℝ ℝ) f (gam w)
                  (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w)))) /
              Real.sqrt (f (gam w)) ^ 2) w := by
      intro w hw
      exact hasDerivAt_inv_sqrt
        (hasDerivAt_comp (hf.mdifferentiableAt (by simp)) (hgam.mdifferentiableAt (by simp)))
        (hpos w hw)
    have hbdd : ∀ w ∈ Set.Icc uu vv,
        |-(1 / (2 * Real.sqrt (f (gam w))) *
            (NormedSpace.fromTangentSpace (f (gam w)))
              (mfderiv I (modelWithCornersSelf ℝ ℝ) f (gam w)
                (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w)))) /
            Real.sqrt (f (gam w)) ^ 2| ≤
          C * Real.sqrt (g.inner (gam w)
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))) := by
      intro w hw
      refine abs_deriv_inv_sqrt_le (hpos w hw) ?_
      have hgd := hgrad (gam w) (hgamU w (hsub hw)) (hge w hw)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
      have hring : 2 * (C * Real.sqrt (g.inner (gam w)
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w)))) *
          (f (gam w) * Real.sqrt (f (gam w))) =
        2 * C * (f (gam w) * Real.sqrt (f (gam w))) *
          Real.sqrt (g.inner (gam w)
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
            (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))) := by
        ring
      rw [hring]
      exact hgd
    have hbud : |(Real.sqrt (f (gam vv)))⁻¹ -
        (Real.sqrt (f (gam uu)))⁻¹| ≤ C * (2 * r) :=
      abs_sub_le_of_hasDerivAt_of_lintegral_le
        (f := fun sig : ℝ => (Real.sqrt (f (gam sig)))⁻¹)
        (a := uu) (b := vv)
        (v := fun w : ℝ => Real.sqrt (g.inner (gam w)
          (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))
          (mfderiv (modelWithCornersSelf ℝ ℝ) I gam w (realTangentOne w))))
        huv hsub hC hbudnn hderiv hbdd hspeed2
    have huupos : 0 < f (gam uu) := hpos uu (Set.left_mem_Icc.2 huv)
    have hstart' : f (gam uu) ≤ max (2 * Q) (f (gam 0)) := hstart
    rw [hgam0] at hstart'
    have hend' : 3 * Q ≤ f (gam vv) := hend
    have hstart2 : f (gam uu) ≤ 2 * Q := by
      exact hstart'.trans (max_le le_rfl (hz.trans (by linarith)))
    have hA : (Real.sqrt (2 * Q))⁻¹ ≤ (Real.sqrt (f (gam uu)))⁻¹ := by
      have h2 := one_div_le_one_div_of_le (Real.sqrt_pos.2 huupos)
        (Real.sqrt_le_sqrt hstart2)
      rwa [one_div, one_div] at h2
    have hB : (Real.sqrt (f (gam vv)))⁻¹ ≤ (Real.sqrt (3 * Q))⁻¹ := by
      have h2 := one_div_le_one_div_of_le
        (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < 3 * Q))
        (Real.sqrt_le_sqrt hend')
      rwa [one_div, one_div] at h2
    have hgapEq : (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ =
        ((Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹) * (Real.sqrt Q)⁻¹ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), mul_inv, mul_inv]
      ring
    have hfin : C * (2 * r) < (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ := by
      rw [hgapEq, ← div_eq_mul_inv]
      exact (lt_div_iff₀ hsqP).mpr hsmall
    have hdrop : (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ ≤ C * (2 * r) := by
      refine le_trans ?_ hbud
      linarith [hA, hB, neg_le_abs ((Real.sqrt (f (gam vv)))⁻¹ -
        (Real.sqrt (f (gam uu)))⁻¹)]
    linarith
  have h1 := hkey 1 ⟨by norm_num, le_rfl⟩
  rwa [hgam1] at h1

end DifferentialGeometry.Geometry.Metric
