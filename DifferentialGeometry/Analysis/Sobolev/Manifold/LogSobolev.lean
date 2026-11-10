module

public import DifferentialGeometry.Analysis.Integration.EntropyJensen
public import DifferentialGeometry.Analysis.Sobolev.Manifold.Embedding.Intrinsic

@[expose] public section

open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Sobolev

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration
open scoped _root_.Manifold ContDiff ENNReal

theorem logSobolev_closed_of_three_le_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hn : 3 ≤ Module.finrank Real E)
    (tauMax : Real) :
    ∃ L : Real, ∀ {tau : Real}, tau ∈ Ioc 0 tauMax ->
      ∀ {v : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ v ->
        (∀ x : M, 0 < v x) ->
        (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ->
        (∫ x, v x ^ 2 * Real.log (v x ^ 2)
            ∂(riemannianVolumeMeasure I M g)) ≤
          ((Module.finrank Real E : Real) / 2) * tau *
              (∫ x, g.inner x
                  (gradFun (I := I) g v x)
                  (gradFun (I := I) g v x)
                ∂(riemannianVolumeMeasure I M g)) -
            ((Module.finrank Real E : Real) / 2) * Real.log tau + L := by
  classical
  set n : ℕ := Module.finrank Real E with hn_def
  set q : Real := (n : Real) * 2 / ((n : Real) - 2) with hq_def
  have hn3 : 3 ≤ n := hn
  have hnR : 3 ≤ (n : Real) := by exact_mod_cast hn3
  have hn2 : 0 < (n : Real) - 2 := by linarith
  have hnpos : 0 < n := by omega
  let _ : NeZero (Module.finrank Real E) := ⟨by omega⟩
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let μ := riemannianVolumeMeasure I M g
  let _ : IsFiniteMeasure μ := by
    dsimp only [μ]
    exact riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  have hpdim : (2 : Real) < (Module.finrank Real E : Real) := by
    exact_mod_cast (by omega : 2 < Module.finrank Real E)
  have hq2 : 2 < q := by
    dsimp [q]
    rw [lt_div_iff₀ hn2]
    linarith
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := hqpos.ne'
  have hqsub : 0 < q - 2 := by linarith
  obtain ⟨C, hC, hSob⟩ :=
    sobolev_lpNorm (I := I) (M := M) g (p := (2 : Real)) (by norm_num) hpdim
  let C0 := max 1 C
  have hC0 : 0 < C0 := by
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 C)
  have hcoef : 2 * q / (q - 2) = (n : Real) := by
    dsimp [q]
    field_simp [hn2.ne']
    ring
  refine ⟨(n : Real) * Real.log C0 + ((n : Real) / 2) * Real.log 2 +
      ((n : Real) / 2) * tauMax - (n : Real) / 2, ?_⟩
  intro tau htau v hv hpos hmass
  have htau0 : 0 < tau := htau.1
  have htau_le : tau ≤ tauMax := htau.2
  set gradNorm : M -> Real := fun x => Real.sqrt
    (g.inner x
      (gradFun (I := I) g v x)
      (gradFun (I := I) g v x)) with hgradNorm_def
  let energy : M -> Real := fun x =>
    g.inner x
      (gradFun (I := I) g v x)
      (gradFun (I := I) g v x)
  let A : Real := ∫ x, energy x ∂μ
  have henergy0 (x : M) : 0 ≤ energy x := by
    by_cases hzero : gradFun (I := I) g v x = 0
    · change 0 ≤ g.inner x
        (gradFun (I := I) g v x) (gradFun (I := I) g v x)
      rw [hzero]
      simpa only [map_zero] using (le_refl (0 : Real))
    · exact (g.pos x (gradFun (I := I) g v x) hzero).le
  have hA0 : 0 ≤ A := integral_nonneg henergy0
  have hmass' : (∫ x, v x ^ 2 ∂μ) = 1 := by
    simpa only [μ] using hmass
  have hgrad_cont : Continuous gradNorm := by
    have hinner := TangentBundle.continuous_g_inner_of_smooth_sections
      (I := I) (M := M) g
      (gradG (I := I) g ⟨_, hv⟩) (gradG (I := I) g ⟨_, hv⟩)
    have hinner' : Continuous (fun x ↦
        g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g v x)) :=
      hinner.congr (fun _ ↦ rfl)
    exact Real.continuous_sqrt.comp hinner'
  have hv_mem2 : MemLp v (2 : ENNReal) μ := by
    exact hv.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv_memq : MemLp v (ENNReal.ofReal q) μ := by
    exact hv.continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgrad_mem2 : MemLp gradNorm (2 : ENNReal) μ := by
    exact hgrad_cont.memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv2 : Integrable (fun x => v x ^ 2) μ := by
    exact (hv.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlog : Integrable (fun x => v x ^ 2 * Real.log (v x)) μ := by
    have hlogv : Continuous (fun x => Real.log (v x)) :=
      hv.continuous.log fun x => (hpos x).ne'
    exact ((hv.continuous.pow 2).mul hlogv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmomq : Integrable (fun x => v x ^ q) μ := by
    have hcont : Continuous (fun x => v x ^ q) :=
      hv.continuous.rpow_const fun x => Or.inl (hpos x).ne'
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hv_ne : ¬v =ᵐ[μ] (0 : M -> Real) := by
    intro hzero
    have hsquare : (fun x => v x ^ 2) =ᵐ[μ] (0 : M -> Real) := by
      filter_upwards [hzero] with x hx
      simp [hx]
    have hz := integral_congr_ae hsquare
    have hz0 : (∫ x, v x ^ 2 ∂μ) = 0 := by
      simpa using hz
    rw [hmass'] at hz0
    norm_num at hz0
  have hlp2 : lpNorm v (2 : ENNReal) μ = 1 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hv.continuous.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    simp_rw [Real.norm_eq_abs, abs_of_pos (hpos _)]
    simp [hmass']
  have hlpqpos : 0 < lpNorm v (ENNReal.ofReal q) μ := by
    have hne : lpNorm v (ENNReal.ofReal q) μ ≠ 0 := by
      exact (lpNorm_eq_zero hv_memq (ENNReal.ofReal_pos.mpr hqpos).ne').not.mpr hv_ne
    exact lt_of_le_of_ne lpNorm_nonneg (Ne.symm hne)
  have hgrad_sq : (∫ x, ‖gradNorm x‖ ^ (2 : Real) ∂μ) = A := by
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      (Real.sqrt (energy x)) ^ (2 : Real) =
          (Real.sqrt (energy x)) ^ (2 : Nat) := Real.rpow_natCast _ 2
      _ = energy x := Real.sq_sqrt (henergy0 x)
  have hgrad_lp2 : lpNorm gradNorm (2 : ENNReal) μ = Real.sqrt A := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hgrad_cont.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    rw [hgrad_sq]
    norm_num [Real.sqrt_eq_rpow]
  have hlpmoment :
      lpNorm v (ENNReal.ofReal q) μ =
        (∫ x, v x ^ q ∂μ) ^ q⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_pos.mpr hqpos).ne' ENNReal.ofReal_ne_top
      hv.continuous.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hqpos.le]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (hpos x)]
  have hmoment0 : 0 ≤ ∫ x, v x ^ q ∂μ := by
    exact integral_nonneg fun x => Real.rpow_nonneg (hpos x).le _
  have hmoment_eq :
      (∫ x, v x ^ q ∂μ) = (lpNorm v (ENNReal.ofReal q) μ) ^ q := by
    rw [hlpmoment]
    exact (Real.rpow_inv_rpow hmoment0 hqne).symm
  have hentropy := entropy_le_moment μ (q := q) hq2
    (Filter.Eventually.of_forall hpos) hv2 hmass' hlog hmomq
  rw [hmoment_eq] at hentropy
  have hentropy' :
      (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) ≤
        (n : Real) * Real.log (lpNorm v (ENNReal.ofReal q) μ) := by
    calc
      (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) ≤
          2 * (Real.log ((lpNorm v (ENNReal.ofReal q) μ) ^ q) / (q - 2)) := hentropy
      _ = (2 * q / (q - 2)) *
            Real.log (lpNorm v (ENNReal.ofReal q) μ) := by
          rw [Real.log_rpow hlpqpos q]
          ring
      _ = (n : Real) * Real.log (lpNorm v (ENNReal.ofReal q) μ) := by rw [hcoef]
  have hSobq : lpNorm v (ENNReal.ofReal q) μ ≤
      C * (lpNorm v (2 : ENNReal) μ + lpNorm gradNorm (2 : ENNReal) μ) := by
    have h := hSob hv
    rw [← hq_def, ← hgradNorm_def] at h
    simpa only [ENNReal.ofReal_ofNat] using h
  rw [hlp2, hgrad_lp2] at hSobq
  have hfactor0 : 0 ≤ 1 + Real.sqrt A := by positivity
  have hSob0 :
      lpNorm v (ENNReal.ofReal q) μ ≤ C0 * (1 + Real.sqrt A) := by
    exact hSobq.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) hfactor0)
  have hlogSob :
      Real.log (lpNorm v (ENNReal.ofReal q) μ) ≤
        Real.log (C0 * (1 + Real.sqrt A)) :=
    Real.log_le_log hlpqpos hSob0
  have hentropyB :
      (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) ≤
        (n : Real) * Real.log (C0 * (1 + Real.sqrt A)) := by
    exact hentropy'.trans (mul_le_mul_of_nonneg_left hlogSob (by positivity))
  have hsquare_le : (1 + Real.sqrt A) ^ 2 ≤ 2 * (1 + A) := by
    nlinarith only [Real.sq_sqrt hA0, sq_nonneg (Real.sqrt A - 1)]
  have hlog_square :
      2 * Real.log (1 + Real.sqrt A) ≤
        Real.log 2 + Real.log (1 + A) := by
    have h := Real.log_le_log (sq_pos_of_pos (by positivity)) hsquare_le
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h
    norm_num at h ⊢
    exact h
  have hlog_scale :
      Real.log (1 + A) ≤ tau * (1 + A) - 1 - Real.log tau := by
    have h := Real.log_le_sub_one_of_pos
      (mul_pos htau0 (by positivity : 0 < 1 + A))
    rw [Real.log_mul htau0.ne' (by positivity : (1 + A) ≠ 0)] at h
    linarith
  rw [Real.log_mul hC0.ne' (by positivity : (1 + Real.sqrt A) ≠ 0)] at hentropyB
  change (∫ x, v x ^ 2 * Real.log (v x ^ 2) ∂μ) ≤
    ((n : Real) / 2) * tau * A - ((n : Real) / 2) * Real.log tau +
      ((n : Real) * Real.log C0 + ((n : Real) / 2) * Real.log 2 +
        ((n : Real) / 2) * tauMax - (n : Real) / 2)
  have hn_half : 0 ≤ (n : Real) / 2 := div_nonneg (Nat.cast_nonneg n) zero_le_two
  linarith only [hentropyB, mul_le_mul_of_nonneg_left hlog_square hn_half,
    mul_le_mul_of_nonneg_left hlog_scale hn_half,
    mul_le_mul_of_nonneg_left htau_le hn_half]

theorem logSobolev_closed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
    [FiniteDimensional Real E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank Real E = 3)
    (tauMax : Real) :
    ∃ L : Real, ∀ {tau : Real}, tau ∈ Ioc 0 tauMax ->
      ∀ {v : M -> Real}, ContMDiff I 𝓘(Real, Real) ∞ v ->
        (∀ x : M, 0 < v x) ->
        (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1 ->
        (∫ x, v x ^ 2 * Real.log (v x ^ 2)
            ∂(riemannianVolumeMeasure I M g)) ≤
          2 * tau *
              (∫ x, g.inner x
                  (gradFun (I := I) g v x)
                  (gradFun (I := I) g v x)
                ∂(riemannianVolumeMeasure I M g)) -
            ((3 : Real) / 2) * Real.log tau + L := by
  classical
  obtain ⟨L, hL⟩ :=
    logSobolev_closed_of_three_le_finrank (I := I) (M := M) g
      (by rw [hdim]) tauMax
  refine ⟨L, ?_⟩
  intro tau htau v hv hpos hmass
  have htau0 : 0 < tau := htau.1
  let energy : M → Real := fun x =>
    g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g v x)
  have henergy0 (x : M) : 0 ≤ energy x := by
    by_cases hzero : gradFun (I := I) g v x = 0
    · change 0 ≤ g.inner x (gradFun (I := I) g v x) (gradFun (I := I) g v x)
      rw [hzero]
      simpa only [map_zero] using (le_refl (0 : Real))
    · exact (g.pos x (gradFun (I := I) g v x) hzero).le
  have hA0 : 0 ≤ ∫ x, energy x ∂(riemannianVolumeMeasure I M g) :=
    integral_nonneg henergy0
  have h := hL htau hv hpos hmass
  have hdim' : (Module.finrank Real E : Real) = 3 := by exact_mod_cast hdim
  rw [hdim'] at h
  have hcoef : ((3 : Real) / 2) * tau *
        (∫ x, energy x ∂(riemannianVolumeMeasure I M g)) ≤
      2 * tau * (∫ x, energy x ∂(riemannianVolumeMeasure I M g)) := by
    have hfac : ((3 : Real) / 2) * tau ≤ 2 * tau :=
      mul_le_mul_of_nonneg_right (by norm_num) htau0.le
    exact mul_le_mul_of_nonneg_right hfac hA0
  calc
    (∫ x, v x ^ 2 * Real.log (v x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) ≤
        ((3 : Real) / 2) * tau *
            (∫ x, energy x ∂(riemannianVolumeMeasure I M g)) -
          ((3 : Real) / 2) * Real.log tau + L := h
    _ ≤ 2 * tau *
            (∫ x, energy x ∂(riemannianVolumeMeasure I M g)) -
          ((3 : Real) / 2) * Real.log tau + L :=
        add_le_add (sub_le_sub_right hcoef _) le_rfl

end

end DifferentialGeometry.Analysis.Sobolev

