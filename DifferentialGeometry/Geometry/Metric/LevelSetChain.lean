module

public import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
public import DifferentialGeometry.Geometry.Metric.GradientPropagation
public import DifferentialGeometry.Geometry.Comparison.ScalarGradientBallBound

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Calculus
open scoped Manifold ContDiff Topology ENNReal NNReal Bundle

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem propagationRadius_pos {C : ℝ} (hC : 0 ≤ C) : 0 < localPropagationRadius C := by
  unfold localPropagationRadius
  positivity

theorem mul_propagationRadius_lt {C : ℝ} (hC : 0 ≤ C) :
    C * localPropagationRadius C < 1 / 20 := by
  unfold localPropagationRadius
  rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem exists_path_lintegral_speed_lt_of_mem_closedBall
    (g : SmoothRiemannianMetric I M) {z y : M} {r eta : ℝ}
    (hr : 0 ≤ r) (heta : 0 < eta)
    (hy : y ∈ riemannianClosedBallOf (I := I) g z r) :
    ∃ gamma : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 gamma ∧ gamma 0 = z ∧ gamma 1 = y ∧
      (∫⁻ tau in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
        (g.inner (gamma tau) (mfderiv 𝓘(ℝ, ℝ) I gamma tau (realTangentOne tau))
          (mfderiv 𝓘(ℝ, ℝ) I gamma tau (realTangentOne tau))))) <
        ENNReal.ofReal (r + eta) := by
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hball : riemannianEDistOf (I := I) g z y ≤ ENNReal.ofReal r := hy
  have hlt : riemannianEDistOf (I := I) g z y < ENNReal.ofReal (r + eta) :=
    lt_of_le_of_lt hball ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).2 (by linarith))
  have hlt' : Manifold.riemannianEDist I z y < ENNReal.ofReal (r + eta) := hlt
  obtain ⟨gamma, h0, h1, hsm, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt' zero_lt_one
  refine ⟨gamma, hsm, h0, h1, ?_⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hlen
  refine lt_of_le_of_lt (le_of_eq ?_) hlen
  refine lintegral_congr fun tau => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
private theorem hasDerivAt_comp_mfderiv_scalar
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f)
    {gamma : ℝ → M} (hgamma : ContMDiff 𝓘(ℝ, ℝ) I 1 gamma) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (gamma s))
      ((NormedSpace.fromTangentSpace (f (gamma t)))
        (mfderiv I 𝓘(ℝ, ℝ) f (gamma t)
          (mfderiv 𝓘(ℝ, ℝ) I gamma t (realTangentOne t)))) t := by
  exact hasDerivAt_comp_mfderiv_along I f gamma t
    (hf.mdifferentiableAt (by simp)) (hgamma.mdifferentiableAt (by simp))

private theorem hasDerivAt_inv_sqrt {F : ℝ → ℝ} {fp tau : ℝ} (hF : HasDerivAt F fp tau) (hpos : 0 < F tau) :
    HasDerivAt (fun sigma : ℝ => (Real.sqrt (F sigma))⁻¹)
      (-(1 / (2 * Real.sqrt (F tau)) * fp) / Real.sqrt (F tau) ^ 2) tau := by
  have h1 : HasDerivAt (fun sigma : ℝ => Real.sqrt (F sigma))
      (1 / (2 * Real.sqrt (F tau)) * fp) tau :=
    (Real.hasDerivAt_sqrt (ne_of_gt hpos)).comp tau hF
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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private theorem scalar_le_three_mul_of_gradient_bound
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {C Q : ℝ} (hC : 0 ≤ C) (hQ : 0 < Q)
    (hgrad : ∀ w, 2 * Q ≤ f w → ∀ v : TangentSpace I w,
      |(NormedSpace.fromTangentSpace (f w)) (mfderiv I 𝓘(ℝ, ℝ) f w v)| ≤
        2 * C * (f w * Real.sqrt (f w)) * Real.sqrt (g.inner w v v))
    {z y : M} (hz : f z ≤ Q)
    (hy : y ∈ riemannianClosedBallOf g z (localPropagationRadius C / Real.sqrt Q)) :
    f y ≤ 3 * Q := by
  have hcpos : 0 < localPropagationRadius C := propagationRadius_pos hC
  have hcsmall : C * localPropagationRadius C < 1 / 20 := mul_propagationRadius_lt hC
  have hradpos : 0 < localPropagationRadius C / Real.sqrt Q :=
    div_pos hcpos (Real.sqrt_pos.2 hQ)
  have hsqP : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ
  obtain ⟨gam, hgam, hgam0, hgam1, hspeed⟩ :=
    exists_path_lintegral_speed_lt_of_mem_closedBall (I := I) g hradpos.le hradpos hy
  have hspeed2 := hspeed.le
  rw [show localPropagationRadius C / Real.sqrt Q + localPropagationRadius C / Real.sqrt Q =
      2 * (localPropagationRadius C / Real.sqrt Q) from by ring] at hspeed2
  have hbudnn : (0 : ℝ) ≤ 2 * (localPropagationRadius C / Real.sqrt Q) := by positivity
  have hcont : ContinuousOn (fun sig : ℝ => f (gam sig)) (Icc 0 1) :=
    (hf.continuous.comp hgam.continuous).continuousOn
  have hkey : ∀ t ∈ Icc (0 : ℝ) 1, f (gam t) ≤ 3 * Q := by
    refine Analysis.le_of_no_crossing (B := 2 * Q) (by linarith) hcont ?_
    intro uu vv h0u huv hv1 hge hstart hend
    have hsub : Icc uu vv ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0u hv1
    have hpos : ∀ w ∈ Icc uu vv, 0 < f (gam w) := by
      intro w hw
      exact lt_of_lt_of_le (by linarith) (hge w hw)
    have hderiv : ∀ w ∈ Icc uu vv,
        HasDerivAt (fun sig : ℝ => (Real.sqrt (f (gam sig)))⁻¹)
          (-(1 / (2 * Real.sqrt (f (gam w))) *
              (NormedSpace.fromTangentSpace (f (gam w)))
                (mfderiv I 𝓘(ℝ, ℝ) f (gam w)
                  (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) /
              Real.sqrt (f (gam w)) ^ 2) w := by
      intro w hw
      exact hasDerivAt_inv_sqrt (hasDerivAt_comp_mfderiv_scalar f hf hgam w) (hpos w hw)
    have hbdd : ∀ w ∈ Icc uu vv,
        |-(1 / (2 * Real.sqrt (f (gam w))) *
            (NormedSpace.fromTangentSpace (f (gam w)))
              (mfderiv I 𝓘(ℝ, ℝ) f (gam w)
                (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) /
            Real.sqrt (f (gam w)) ^ 2| ≤
          C * Real.sqrt (g.inner (gam w)
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))) := by
      intro w hw
      refine abs_deriv_inv_sqrt_le (hpos w hw) ?_
      have hgd := hgrad (gam w) (hge w hw)
        (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
      have hring : 2 * (C * Real.sqrt (g.inner (gam w)
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w)))) *
          (f (gam w) * Real.sqrt (f (gam w))) =
        2 * C * (f (gam w) * Real.sqrt (f (gam w))) *
          Real.sqrt (g.inner (gam w)
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
            (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))) := by
        ring
      rw [hring]
      exact hgd
    have hbud : |(Real.sqrt (f (gam vv)))⁻¹ -
        (Real.sqrt (f (gam uu)))⁻¹| ≤
          C * (2 * (localPropagationRadius C / Real.sqrt Q)) :=
      Analysis.abs_sub_le_of_abs_deriv_le_mul_of_lintegral_le
        (f := fun sig : ℝ => (Real.sqrt (f (gam sig)))⁻¹)
        (a := uu) (b := vv)
        (v := fun w : ℝ => Real.sqrt (g.inner (gam w)
          (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))
          (mfderiv 𝓘(ℝ, ℝ) I gam w (realTangentOne w))))
        huv hsub hC hbudnn hderiv hbdd hspeed2
    have huupos : 0 < f (gam uu) := hpos uu (left_mem_Icc.2 huv)
    have hstart' : f (gam uu) ≤ max (2 * Q) (f (gam 0)) := hstart
    rw [hgam0] at hstart'
    have hend' : 3 * Q ≤ f (gam vv) := hend
    have hstart2 : f (gam uu) ≤ 2 * Q :=
      hstart'.trans (max_le le_rfl (hz.trans (by linarith)))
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
    have hbudEq : C * (2 * (localPropagationRadius C / Real.sqrt Q)) =
        2 * (C * localPropagationRadius C) * (Real.sqrt Q)⁻¹ := by
      rw [div_eq_mul_inv]
      ring
    have hnum : 2 * (C * localPropagationRadius C) <
        (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹ := by
      linarith [one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three]
    have hfin : C * (2 * (localPropagationRadius C / Real.sqrt Q)) <
        (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ := by
      rw [hgapEq, hbudEq]
      exact mul_lt_mul_of_pos_right hnum (inv_pos.2 hsqP)
    have hdrop : (Real.sqrt (2 * Q))⁻¹ - (Real.sqrt (3 * Q))⁻¹ ≤
        C * (2 * (localPropagationRadius C / Real.sqrt Q)) := by
      refine le_trans ?_ hbud
      linarith [hA, hB, neg_le_abs ((Real.sqrt (f (gam vv)))⁻¹ -
        (Real.sqrt (f (gam uu)))⁻¹)]
    linarith
  have h1 : f (gam 1) ≤ 3 * Q := hkey 1 ⟨by norm_num, le_rfl⟩
  rwa [hgam1] at h1

theorem ceil_div_add_one_mul_le {l r0 : ℝ} (hl : 0 ≤ l) (hr0 : 0 < r0) :
    ((⌈l / (r0 / 2)⌉₊ + 1 : ℕ) : ℝ) * r0 ≤ 2 * l + 2 * r0 := by
  have h1 : ((⌈l / (r0 / 2)⌉₊ : ℕ) : ℝ) < l / (r0 / 2) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hl (by positivity))
  have h2 : l / (r0 / 2) * r0 = 2 * l := by field_simp
  push_cast
  nlinarith

theorem div_lt_of_ceil_div_add_one {l r0 : ℝ} (hr0 : 0 < r0) :
    l / ((⌈l / (r0 / 2)⌉₊ + 1 : ℕ) : ℝ) < r0 := by
  have hN : (0 : ℝ) < ((⌈l / (r0 / 2)⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hN]
  have h1 : l / (r0 / 2) ≤ ((⌈l / (r0 / 2)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : l = l / (r0 / 2) * (r0 / 2) := by field_simp
  push_cast
  nlinarith

theorem exists_chain_to_level_set_of_gradient_bound
    (g : SmoothRiemannianMetric I M) (_hg : RiemannianMetricComplete g)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hsub : IsCompact {x : M | f x ≤ q})
    (hgrad : ∀ x : M, q < f x → ∀ v : TangentSpace I x,
      |(NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x v)| ≤
        C * f x * Real.sqrt (f x) * Real.sqrt (g.inner x v v))
    {y z : M} {r : ℝ} (hyz : riemannianEDistOf g y z < ENNReal.ofReal r)
    (hz : max q (f y) ≤ f z) :
    ∃ (x : M) (N : ℕ) (p : ℕ → M),
      f x = max q (f y) ∧
      riemannianEDistOf g y x < ENNReal.ofReal r ∧
      p 0 = y ∧ p N = x ∧
      (∀ k < N, riemannianEDistOf g (p k) (p (k + 1)) <
        ENNReal.ofReal (localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y))))) ∧
      (∀ k < N, ∀ w, riemannianEDistOf g (p k) w <
        ENNReal.ofReal (localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y)))) →
        f w ≤ 6 * max q (f y)) ∧
      (N : ℝ) * (localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y)))) ≤
        2 * r + 2 * (localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y)))) := by
  classical
  have hmpos : 0 < max q (f y) := lt_of_lt_of_le hq (le_max_left _ _)
  have hr0pos : 0 < localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y))) :=
    div_pos (propagationRadius_pos hC)
      (mul_pos two_pos (Real.sqrt_pos.2 (mul_pos two_pos hmpos)))
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hyz)
  by_cases hyq : q ≤ f y
  · refine ⟨y, 0, fun _ => y, (max_eq_right hyq).symm, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hr
    · intro k hk
      exact absurd hk (Nat.not_lt_zero k)
    · intro k hk
      exact absurd hk (Nat.not_lt_zero k)
    · push_cast
      linarith
  · push Not at hyq
    set m := max q (f y) with hmdef
    have hm : 0 < m := hmpos
    have hmq : m = q := max_eq_left hyq.le
    have hfinite : riemannianEDistOf g y z ≠ ⊤ := ne_top_of_lt hyz
    have hzq : q ≤ f z := by
      rw [hmq] at hz
      exact hz
    obtain ⟨x, gamma, hxq, hfin, hxz, hg0, hgl, _, _, hbelow, hiso⟩ :=
      Geometry.exists_minimizing_segment_to_level_of_isCompact_sublevel g f hf.continuous hsub y z
        hyq hzq hfinite
    set l := (riemannianEDistOf g y x).toReal with hldef
    have hl : 0 ≤ l := ENNReal.toReal_nonneg
    set N := ⌈l / (localPropagationRadius C / (2 * Real.sqrt (2 * m)) / 2)⌉₊ + 1 with hNdef
    have hN : (0 : ℝ) < N := by positivity
    let p : ℕ → M := fun k => gamma (min (k * l / N) l)
    have hmem (k : ℕ) : min (k * l / N) l ∈ Icc 0 l :=
      ⟨le_min (by positivity) hl, min_le_right _ _⟩
    have hlz : l < r := by
      have h := hxz.trans_lt hyz
      exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr h |>.trans_le
        (le_of_eq (ENNReal.toReal_ofReal hr.le))
    have hgrad2 : ∀ w : M, 2 * (2 * m) ≤ f w → ∀ v : TangentSpace I w,
        |(NormedSpace.fromTangentSpace (f w)) (mfderiv I 𝓘(ℝ, ℝ) f w v)| ≤
          2 * C * (f w * Real.sqrt (f w)) * Real.sqrt (g.inner w v v) := by
      intro w hw v
      have hq_lt : q < f w := by
        have h1 : q ≤ m := le_max_left _ _
        have h2 : m < 2 * (2 * m) := by nlinarith only [hm]
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hw)
      have h0 : 0 ≤ f w := (mul_pos two_pos (mul_pos two_pos hm)).le.trans hw
      have hnn : 0 ≤ f w * Real.sqrt (f w) * Real.sqrt (g.inner w v v) := by positivity
      have h := hgrad w hq_lt v
      calc
        |(NormedSpace.fromTangentSpace (f w)) (mfderiv I 𝓘(ℝ, ℝ) f w v)|
            ≤ C * f w * Real.sqrt (f w) * Real.sqrt (g.inner w v v) := h
        _ = C * (f w * Real.sqrt (f w) * Real.sqrt (g.inner w v v)) := by ring
        _ ≤ 2 * C * (f w * Real.sqrt (f w) * Real.sqrt (g.inner w v v)) := by
          nlinarith only [hC, hnn]
        _ = 2 * C * (f w * Real.sqrt (f w)) * Real.sqrt (g.inner w v v) := by ring
    refine ⟨x, N, p, by exact (hxq.trans hmq.symm).trans hmdef, hxz.trans_lt hyz, ?_, ?_, ?_, ?_, ?_⟩
    · change gamma (min ((0 : ℕ) * l / N) l) = y
      rw [Nat.cast_zero, zero_mul, zero_div, min_eq_left hl, hg0]
    · change gamma (min ((N : ℕ) * l / N) l) = x
      rw [mul_div_cancel_left₀ _ hN.ne', min_self, hgl]
    · intro k hk
      change riemannianEDistOf _ (gamma (min (k * l / N) l))
        (gamma (min (((k + 1 : ℕ) : ℝ) * l / N) l)) < _
      rw [hiso _ (hmem k) _ (hmem (k + 1))]
      have h1 : (k : ℝ) * l / N ≤ l := by
        rw [div_le_iff₀ hN]
        have : (k : ℝ) ≤ N := by exact_mod_cast hk.le
        nlinarith
      have h2 : ((k + 1 : ℕ) : ℝ) * l / N ≤ l := by
        rw [div_le_iff₀ hN]
        have : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        nlinarith
      rw [min_eq_left h1, min_eq_left h2]
      have hstep : |(k : ℝ) * l / N - ((k + 1 : ℕ) : ℝ) * l / N| <
          localPropagationRadius C / (2 * Real.sqrt (2 * m)) := by
        have heq : (k : ℝ) * l / N - ((k + 1 : ℕ) : ℝ) * l / N = -(l / N) := by
          push_cast
          ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        have hdiv := div_lt_of_ceil_div_add_one (l := l)
          (r0 := localPropagationRadius C / (2 * Real.sqrt (2 * m))) hr0pos
        simpa only [hNdef] using hdiv
      exact (ENNReal.ofReal_lt_ofReal_iff hr0pos).mpr hstep
    · intro k hk w hw
      have hpk : f (p k) ≤ m := by
        exact (hbelow _ (hmem k)).trans (le_max_left _ _)
      have hQ : f (p k) ≤ 2 * m := by linarith only [hpk, hm]
      have hwclosed : w ∈ riemannianClosedBallOf g (p k) (localPropagationRadius C / Real.sqrt (2 * m)) := by
        change riemannianEDistOf g (p k) w ≤ ENNReal.ofReal (localPropagationRadius C / Real.sqrt (2 * m))
        refine le_of_lt (lt_of_lt_of_le hw ?_)
        apply ENNReal.ofReal_le_ofReal
        have hden : Real.sqrt (2 * m) ≤ 2 * Real.sqrt (2 * m) := by
          nlinarith only [Real.sqrt_pos.2 (mul_pos two_pos hm)]
        exact div_le_div_of_nonneg_left (propagationRadius_pos hC).le
          (Real.sqrt_pos.2 (mul_pos two_pos hm)) hden
      have hscalar := scalar_le_three_mul_of_gradient_bound g f hf hC
        (mul_pos two_pos hm) hgrad2 hQ hwclosed
      have h6 : f w ≤ 6 * m := by nlinarith only [hscalar]
      simpa only [← hmdef] using h6
    · have hmul := ceil_div_add_one_mul_le hl hr0pos
      rw [← hNdef] at hmul
      nlinarith only [hmul, hlz.le]

theorem exists_chain_to_level_set_of_scalar_bound
    (g : SmoothRiemannianMetric I M) (_hg : RiemannianMetricComplete g)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hsub : IsCompact {x : M | f x ≤ q})
    (hball : ∀ (z : M) (Q : ℝ), 0 < Q → q ≤ Q → f z ≤ Q →
      ∀ y : M, riemannianEDistOf g z y <
        ENNReal.ofReal (localPropagationRadius C / (2 * Real.sqrt (2 * Q))) → f y ≤ 6 * Q)
    {y z : M} {r : ℝ} (hyz : riemannianEDistOf g y z < ENNReal.ofReal r)
    (hz : max q (f y) ≤ f z) :
    ∃ (x : M) (N : ℕ) (p : ℕ → M),
      f x = max q (f y) ∧
      riemannianEDistOf g y x < ENNReal.ofReal r ∧
      p 0 = y ∧ p N = x ∧
      (∀ k < N, riemannianEDistOf g (p k) (p (k + 1)) <
        ENNReal.ofReal (localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y))))) ∧
      (∀ k < N, ∀ w, riemannianEDistOf g (p k) w <
        ENNReal.ofReal (localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y)))) →
        f w ≤ 6 * max q (f y)) ∧
      (N : ℝ) * (localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y)))) ≤
        2 * r + 2 * (localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y)))) := by
  classical
  have hmpos : 0 < max q (f y) := lt_of_lt_of_le hq (le_max_left _ _)
  have hr0pos : 0 < localPropagationRadius C / (2 * Real.sqrt (2 * max q (f y))) :=
    div_pos (propagationRadius_pos hC)
      (mul_pos two_pos (Real.sqrt_pos.2 (mul_pos two_pos hmpos)))
  have hr : 0 < r := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hyz)
  by_cases hyq : q ≤ f y
  · refine ⟨y, 0, fun _ => y, (max_eq_right hyq).symm, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr hr
    · intro k hk
      exact absurd hk (Nat.not_lt_zero k)
    · intro k hk
      exact absurd hk (Nat.not_lt_zero k)
    · push_cast
      linarith
  · push Not at hyq
    set m := max q (f y) with hmdef
    have hm : 0 < m := hmpos
    have hmq : m = q := max_eq_left hyq.le
    have hfinite : riemannianEDistOf g y z ≠ ⊤ := ne_top_of_lt hyz
    have hzq : q ≤ f z := by
      rw [hmq] at hz
      exact hz
    obtain ⟨x, gamma, hxq, hfin, hxz, hg0, hgl, _, _, hbelow, hiso⟩ :=
      Geometry.exists_minimizing_segment_to_level_of_isCompact_sublevel g f hf.continuous hsub y z
        hyq hzq hfinite
    set l := (riemannianEDistOf g y x).toReal with hldef
    have hl : 0 ≤ l := ENNReal.toReal_nonneg
    set N := ⌈l / (localPropagationRadius C / (2 * Real.sqrt (2 * m)) / 2)⌉₊ + 1 with hNdef
    have hN : (0 : ℝ) < N := by positivity
    let p : ℕ → M := fun k => gamma (min (k * l / N) l)
    have hmem (k : ℕ) : min (k * l / N) l ∈ Icc 0 l :=
      ⟨le_min (by positivity) hl, min_le_right _ _⟩
    have hlz : l < r := by
      have h := hxz.trans_lt hyz
      exact (ENNReal.toReal_lt_toReal hfin ENNReal.ofReal_ne_top).mpr h |>.trans_le
        (le_of_eq (ENNReal.toReal_ofReal hr.le))
    refine ⟨x, N, p, by exact (hxq.trans hmq.symm).trans hmdef, hxz.trans_lt hyz, ?_, ?_, ?_, ?_, ?_⟩
    · change gamma (min ((0 : ℕ) * l / N) l) = y
      rw [Nat.cast_zero, zero_mul, zero_div, min_eq_left hl, hg0]
    · change gamma (min ((N : ℕ) * l / N) l) = x
      rw [mul_div_cancel_left₀ _ hN.ne', min_self, hgl]
    · intro k hk
      change riemannianEDistOf _ (gamma (min (k * l / N) l))
        (gamma (min (((k + 1 : ℕ) : ℝ) * l / N) l)) < _
      rw [hiso _ (hmem k) _ (hmem (k + 1))]
      have h1 : (k : ℝ) * l / N ≤ l := by
        rw [div_le_iff₀ hN]
        have : (k : ℝ) ≤ N := by exact_mod_cast hk.le
        nlinarith
      have h2 : ((k + 1 : ℕ) : ℝ) * l / N ≤ l := by
        rw [div_le_iff₀ hN]
        have : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        nlinarith
      rw [min_eq_left h1, min_eq_left h2]
      have hstep : |(k : ℝ) * l / N - ((k + 1 : ℕ) : ℝ) * l / N| <
          localPropagationRadius C / (2 * Real.sqrt (2 * m)) := by
        have heq : (k : ℝ) * l / N - ((k + 1 : ℕ) : ℝ) * l / N = -(l / N) := by
          push_cast
          ring
        rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        have hdiv := div_lt_of_ceil_div_add_one (l := l)
          (r0 := localPropagationRadius C / (2 * Real.sqrt (2 * m))) hr0pos
        simpa only [hNdef] using hdiv
      exact (ENNReal.ofReal_lt_ofReal_iff hr0pos).mpr hstep
    · intro k hk w hw
      have hpk : f (p k) ≤ m := (hbelow _ (hmem k)).trans (le_max_left _ _)
      have hQle : q ≤ m := le_max_left _ _
      have hscalar := hball (p k) m hm hQle hpk w hw
      simpa only [← hmdef] using hscalar
    · have hmul := ceil_div_add_one_mul_le hl hr0pos
      rw [← hNdef] at hmul
      nlinarith only [hmul, hlz.le]

end DifferentialGeometry.Geometry.Metric
