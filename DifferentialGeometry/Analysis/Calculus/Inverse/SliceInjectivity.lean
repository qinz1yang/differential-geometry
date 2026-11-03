module

public import DifferentialGeometry.Analysis.Calculus.Derivative.ParametricIntervalIntegral
public import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Basic

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis

open Bundle Filter Set _root_.Topology
open scoped ContDiff _root_.Manifold _root_.Topology

universe uE

theorem exists_injOn_slice_of_fderiv_snd_eq_id
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Φ : E × ℝ → E} {K V : Set E} {S : Set ℝ}
    (hK : IsCompact K) (hconv : Convex ℝ K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hS : IsOpen S) (h0 : (0 : ℝ) ∈ S)
    (hPhi : ContDiffOn ℝ 2 Φ (V ×ˢ S))
    (hzero : ∀ z ∈ V, Φ (z, 0) = 0)
    (hlaunch : ∀ z ∈ V, fderiv ℝ Φ (z, 0) (0, 1) = z) :
    ∃ ε > 0, ∀ b : ℝ, 0 < b → b < ε → Set.InjOn (fun z : E => Φ (z, b)) K := by
  let G : E × Real → E := fun p ↦
    (fderiv Real Φ p) ((0 : E), (1 : Real))
  let B : E × Real → E →L[Real] E := fun p ↦
    fderiv Real (fun z : E ↦ G (z, p.2)) p.1
  have hVS : IsOpen (V ×ˢ S) := hV.prod hS
  have hG : ContDiffOn Real 1 G (V ×ˢ S) := by
    exact (hPhi.fderiv_of_isOpen hVS (by norm_num)).clm_apply contDiffOn_const
  have hB : ContinuousOn B (V ×ˢ S) := by
    have hBc : ContDiffOn Real 0 B (V ×ˢ S) := by
      rw [hVS.contDiffOn_iff] at hG ⊢
      intro p hp
      apply ContDiffAt.fderiv (n := (1 : WithTop ℕ∞))
          (m := (0 : WithTop ℕ∞))
      · exact (hG hp).comp _
          (by
            fun_prop : ContDiffAt Real 1
              (fun w : (E × Real) × E ↦ (w.2, w.1.2)) (p, p.1))
      · fun_prop
      · norm_num
    exact hBc.continuousOn
  have hB0 : ∀ z ∈ V, B (z, 0) = ContinuousLinearMap.id Real E := by
    intro z hz
    have heq : (fun y : E ↦ G (y, 0)) =ᶠ[𝓝 z] id := by
      filter_upwards [hV.mem_nhds hz] with y hy
      exact hlaunch y hy
    have hf := Filter.EventuallyEq.fderiv_eq (𝕜 := Real) heq
    simpa only [B, fderiv_id] using hf
  have hUniform := DifferentialGeometry.Analysis.Calculus.paramInt_tendstoUniform
    B K V S hK hKV hS h0 hB
  rw [Metric.tendstoUniformlyOn_iff] at hUniform
  have hnear := hUniform (1 / 2 : Real) (by norm_num)
  have hnear' : ∀ᶠ b : Real in 𝓝 0, ∀ z ∈ K,
      dist (∫ t in (0 : Real)..1, B (z, t * b)) (B (z, 0)) < 1 / 2 := by
    filter_upwards [hnear] with b hb z hz
    simpa only [dist_comm] using hb z hz
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.mp hS 0 h0
  have hr2 : 0 < r / 2 := by positivity
  have hgood :
      {b : Real | ∀ z ∈ K,
        dist (∫ t in (0 : Real)..1, B (z, t * b)) (B (z, 0)) < 1 / 2} ∩
          Metric.ball 0 (r / 2) ∈ 𝓝 (0 : Real) :=
    Filter.inter_mem hnear' (Metric.ball_mem_nhds 0 hr2)
  obtain ⟨eps, heps, heps_sub⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨eps, heps, ?_⟩
  intro b hb hb_eps
  have hb_ball : b ∈ Metric.ball (0 : Real) eps := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hb] using hb_eps
  have hb_good := heps_sub hb_ball
  have hb_near := hb_good.1
  have hb_r2 : |b| < r / 2 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hb_good.2
  let S1 : Set Real := Set.Ioo (-1 : Real) 2
  have hS1 : IsOpen S1 := isOpen_Ioo
  have hIccS1 : Set.uIcc (0 : Real) 1 ⊆ S1 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : Real) ≤ 1)] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmap : Set.MapsTo (fun p : E × Real ↦ (p.1, p.2 * b))
      (V ×ˢ S1) (V ×ˢ S) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    refine ⟨hz, hrS ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul]
    have ht_abs : |t| < 2 := by
      by_cases ht0 : 0 ≤ t
      · rw [abs_of_nonneg ht0]
        exact ht.2
      · rw [abs_of_neg (lt_of_not_ge ht0)]
        linarith [ht.1]
    calc
      |t| * |b| < 2 * |b| :=
        mul_lt_mul_of_pos_right ht_abs (abs_pos.mpr hb.ne')
      _ < 2 * (r / 2) := mul_lt_mul_of_pos_left hb_r2 (by norm_num)
      _ = r := by ring
  have hGb : ContDiffOn Real 1 (fun p : E × Real ↦ G (p.1, p.2 * b))
      (V ×ˢ S1) := by
    exact hG.comp
      (contDiffOn_fst.prodMk (contDiffOn_snd.mul contDiffOn_const)) hmap
  let Q : E → E := fun z ↦ ∫ t in (0 : Real)..1, G (z, t * b)
  have hQderiv : ∀ z ∈ V, HasFDerivAt Q
      (∫ t in (0 : Real)..1, B (z, t * b)) z := by
    intro z hz
    simpa only [Q, B] using
      (DifferentialGeometry.Analysis.Calculus.hasFDerivAt_paramInt
        (fun z : E ↦ fun t : Real ↦ G (z, t * b)) V hV 0 1 S1 hS1
        hIccS1 z hz hGb)
  have hQinj : Set.InjOn Q K := by
    apply DifferentialGeometry.Coordinates.injOn_of_fderiv_near_id
      hconv (ε := (1 / 2 : Real)) (by norm_num)
    · intro z hz
      exact (hQderiv z (hKV hz)).differentiableAt
    · intro z hz
      rw [(hQderiv z (hKV hz)).fderiv]
      rw [← hB0 z (hKV hz), norm_sub_rev, ← dist_eq_norm]
      exact (hb_near z hz).le
  have hPhiQ : ∀ z ∈ K, Φ (z, b) = b • Q z := by
    intro z hz
    have hzV : z ∈ V := hKV hz
    have hsegS : Set.uIcc (0 : Real) b ⊆ S := by
      rw [Set.uIcc_of_le hb.le]
      intro t ht
      have hb_r : b < r := by
        rw [abs_of_pos hb] at hb_r2
        linarith
      exact hrS (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
        exact ht.2.trans_lt hb_r)
    have hdiff : ∀ t ∈ Set.uIcc (0 : Real) b,
        DifferentiableAt Real (fun s : Real ↦ Φ (z, s)) t := by
      intro t ht
      have hp : (z, t) ∈ V ×ˢ S := ⟨hzV, hsegS ht⟩
      have hpat : DifferentiableAt Real Φ (z, t) :=
        ((hPhi.differentiableOn (by norm_num)) (z, t) hp).differentiableAt
          (hVS.mem_nhds hp)
      exact hpat.comp t (hasFDerivAt_prodMk_right z t).differentiableAt
    have hderiv : ∀ t ∈ Set.uIcc (0 : Real) b,
        deriv (fun s : Real ↦ Φ (z, s)) t = G (z, t) := by
      intro t ht
      have hp : (z, t) ∈ V ×ˢ S := ⟨hzV, hsegS ht⟩
      have hpat : HasFDerivAt Φ (fderiv Real Φ (z, t)) (z, t) :=
        (((hPhi.differentiableOn (by norm_num)) (z, t) hp).differentiableAt
          (hVS.mem_nhds hp)).hasFDerivAt
      have hcomp : HasFDerivAt (fun s : Real ↦ Φ (z, s))
          ((fderiv Real Φ (z, t)).comp (ContinuousLinearMap.inr Real E Real)) t := by
        have hraw := hpat.comp t (hasFDerivAt_prodMk_right z t)
        have hfun : Φ ∘ Prod.mk z = fun s : Real ↦ Φ (z, s) := by
          rfl
        rw [hfun] at hraw
        exact hraw
      rw [hcomp.hasDerivAt.deriv]
      simp only [G, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply]
    have hGint : IntervalIntegrable (fun t : Real ↦ G (z, t))
        MeasureTheory.volume 0 b := by
      have hcont : ContinuousOn (fun t : Real ↦ G (z, t))
          (Set.uIcc (0 : Real) b) := by
        exact hG.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht ↦ ⟨hzV, hsegS ht⟩)
      exact hcont.intervalIntegrable
    have hderivInt : IntervalIntegrable (deriv (fun s : Real ↦ Φ (z, s)))
        MeasureTheory.volume 0 b :=
      hGint.congr fun t ht ↦ (hderiv t (Set.uIoc_subset_uIcc ht)).symm
    have hftc := intervalIntegral.integral_deriv_eq_sub hdiff hderivInt
    have hIntEq : (∫ t in (0 : Real)..b, deriv (fun s : Real ↦ Φ (z, s)) t) =
        ∫ t in (0 : Real)..b, G (z, t) := by
      exact intervalIntegral.integral_congr fun t ht ↦
        hderiv t ht
    have hscale := intervalIntegral.smul_integral_comp_mul_left
      (a := (0 : Real)) (b := (1 : Real)) (fun t : Real ↦ G (z, t)) b
    rw [hzero z hzV, sub_zero] at hftc
    calc
      Φ (z, b) = ∫ t in (0 : Real)..b,
          deriv (fun s : Real ↦ Φ (z, s)) t := hftc.symm
      _ = ∫ t in (0 : Real)..b, G (z, t) := hIntEq
      _ = b • Q z := by
        simpa only [Q, mul_zero, mul_one, mul_comm] using hscale.symm
  intro z hz w hw hEq
  apply hQinj hz hw
  have hscaled : b • Q z = b • Q w := by
    change Φ (z, b) = Φ (w, b) at hEq
    rw [← hPhiQ z hz, ← hPhiQ w hw]
    exact hEq
  have hcancel := congrArg (fun v : E ↦ b⁻¹ • v) hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hb.ne', one_smul] using hcancel

end DifferentialGeometry.Analysis
