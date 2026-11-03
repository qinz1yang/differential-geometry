module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.LogarithmicPotential.FundamentalSolution
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple
public import DifferentialGeometry.Analysis.Elliptic.Planar.RegularZeros
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.TotallySplit

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff ComplexConjugate

namespace DifferentialGeometry.Analysis

private theorem sum_identity_fderiv_fderiv_eq_laplacian
    {u : ℂ → ℝ} {x : ℂ} :
    (∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
      fderiv ℝ (fderiv ℝ u) x (![1, Complex.I] i) (![1, Complex.I] j)) =
    Laplacian.laplacian u x := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Fin.sum_univ_two, Matrix.one_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

private theorem harmonicAt_one_sub_re_mul_conj (p z : ℂ) :
    HarmonicAt (fun w : ℂ => 1 - (w * conj p).re) z := by
  have hfun : (fun w : ℂ => 1 - (w * conj p).re) =
      fun w : ℂ => (1 - w * conj p).re := by
    funext w
    simp
  rw [hfun]
  exact (analyticAt_const.sub (analyticAt_id.mul analyticAt_const)).harmonicAt_re

theorem annulus_hopf_radial
    {q : ℂ → ℝ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hq : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ (ball (0 : ℂ) r)ᶜ,
      ContDiffAt ℝ 2 q z)
    (hΔ : ∀ z ∈ interior (closedBall (0 : ℂ) 1 ∩ (ball (0 : ℂ) r)ᶜ),
      0 ≤ Laplacian.laplacian q z)
    (hinner : ∀ z ∈ sphere (0 : ℂ) r, q z < 0)
    (houter : ∀ z ∈ sphere (0 : ℂ) 1, q z ≤ 0)
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) (hqp : q p = 0) :
    0 < fderiv ℝ q p p := by
  let K := closedBall (0 : ℂ) 1 ∩ (ball (0 : ℂ) r)ᶜ
  have hKclosed : IsClosed K := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).inter_right
    isOpen_ball.isClosed_compl
  have hnormp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hpK : p ∈ K := by
    constructor
    · exact mem_closedBall_zero_iff.mpr hnormp.le
    · change ¬ p ∈ ball (0 : ℂ) r
      rw [mem_ball_zero_iff, hnormp]
      exact not_lt_of_ge hr1.le
  have hinnerK : sphere (0 : ℂ) r ⊆ K := by
    intro z hz
    have hn : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    constructor
    · exact mem_closedBall_zero_iff.mpr (hn.trans_le hr1.le)
    · change ¬ z ∈ ball (0 : ℂ) r
      rw [mem_ball_zero_iff, hn]
      exact lt_irrefl r
  have hqc : ContinuousOn q K := fun z hz =>
    (hq z hz).continuousAt.continuousWithinAt
  obtain ⟨z₀, hz₀, hzmax⟩ := (isCompact_sphere (0 : ℂ) r).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (hqc.mono hinnerK)
  have hm : q z₀ < 0 := hinner z₀ hz₀
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  let c := q z₀ / Real.log r
  have hc : 0 < c := div_pos_of_neg_of_neg hm hlog
  have hcoeff : c * Real.log r = q z₀ := div_mul_cancel₀ _ hlog.ne
  let B : ℂ → ℝ := fun z => c * Real.log ‖z‖
  have hzne (z : ℂ) (hz : z ∈ K) : z ≠ 0 := by
    have hznot : ¬ z ∈ ball (0 : ℂ) r := hz.2
    rw [mem_ball_zero_iff] at hznot
    have hn : r ≤ ‖z‖ := not_lt.mp hznot
    exact norm_ne_zero_iff.mp (ne_of_gt (hr.trans_le hn))
  have hB (z : ℂ) (hz : z ∈ K) : HarmonicAt B z :=
    (harmonicAt_log_norm_complex (hzne z hz)).const_smul (c := c)
  have hBc : ContinuousOn B K := fun z hz =>
    (hB z hz).1.continuousAt.continuousWithinAt
  have hfront (z : ℂ) (hz : z ∈ frontier K) :
      z ∈ sphere (0 : ℂ) 1 ∨ z ∈ sphere (0 : ℂ) r := by
    rcases frontier_inter_subset (closedBall (0 : ℂ) 1) (ball (0 : ℂ) r)ᶜ hz with h | h
    · exact Or.inl (by simpa only [frontier_closedBall (0 : ℂ) one_ne_zero] using h.1)
    · exact Or.inr (by simpa only [frontier_compl, frontier_ball (0 : ℂ) hr.ne'] using h.2)
  have hcmp : ∀ z ∈ K, q z - B z ≤ 0 := by
    have hh := le_of_laplacian_nonneg_of_le_frontier (s := K) (f := q - B) (C := 0)
      (by simpa only [hKclosed.closure_eq] using hK)
      (by simpa only [hKclosed.closure_eq] using (hqc.sub hBc).upperSemicontinuousOn)
      (fun z hz => (hq z (interior_subset hz)).sub (hB z (interior_subset hz)).1)
      (fun z hz => by
        rw [(hq z (interior_subset hz)).laplacian_sub (hB z (interior_subset hz)).1,
          (hB z (interior_subset hz)).2.self_of_nhds]
        change 0 ≤ Laplacian.laplacian q z - 0
        simpa only [sub_zero] using hΔ z hz)
      (fun z hz => by
        change q z - B z ≤ 0
        apply sub_nonpos.mpr
        rcases hfront z hz with ho | hi
        · have hn := mem_sphere_zero_iff_norm.mp ho
          simpa only [B, hn, Real.log_one, mul_zero] using houter z ho
        · have hn := mem_sphere_zero_iff_norm.mp hi
          have hmaxi : q z ≤ q z₀ := hzmax hi
          simpa only [B, hn, hcoeff] using hmaxi)
    intro z hz
    exact hh z (subset_closure hz)
  let ρ : ℝ := (1 - r) / 4
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have htwoρ : 1 - 2 * ρ = (1 + r) / 2 := by dsimp [ρ]; ring
  have hρr : r < 1 - 2 * ρ := by rw [htwoρ]; linarith
  let a : ℂ := (1 - ρ) • p
  have hanorm : ‖a‖ = 1 - ρ := by
    dsimp [a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - ρ),
      hnormp, mul_one]
  have hap : a - p = (-ρ) • p := by
    dsimp [a]
    push_cast
    ring
  have hadist : dist p a = ρ := by
    rw [dist_eq_norm, norm_sub_rev, hap, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos hρ, hnormp, mul_one]
  have hpsphere : p ∈ sphere a ρ := by
    simpa only [mem_sphere, dist_comm] using hadist
  have hballK : ball a ρ ⊆ K := by
    intro z hz
    have hzd : ‖z - a‖ < ρ := by simpa only [mem_ball, dist_eq_norm] using hz
    have hup : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := norm_le_norm_sub_add z a
    have hlow : ‖a‖ ≤ ‖a - z‖ + ‖z‖ := norm_le_norm_sub_add a z
    rw [norm_sub_rev] at hlow
    have hlt : ‖z‖ < 1 := by nlinarith
    have hgt : r < ‖z‖ := by nlinarith
    constructor
    · exact mem_closedBall_zero_iff.mpr hlt.le
    · change ¬ z ∈ ball (0 : ℂ) r
      rw [mem_ball_zero_iff]
      exact not_lt.mpr hgt.le
  have hclosedK : closedBall a ρ ⊆ K := by
    intro z hz
    have hzd : ‖z - a‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hup : ‖z‖ ≤ ‖z - a‖ + ‖a‖ := norm_le_norm_sub_add z a
    have hlow : ‖a‖ ≤ ‖a - z‖ + ‖z‖ := norm_le_norm_sub_add a z
    rw [norm_sub_rev] at hlow
    have hlt : ‖z‖ ≤ 1 := by nlinarith
    have hgt : r < ‖z‖ := by nlinarith
    constructor
    · exact mem_closedBall_zero_iff.mpr hlt
    · change ¬ z ∈ ball (0 : ℂ) r
      rw [mem_ball_zero_iff]
      exact not_lt.mpr hgt.le
  have hballint : ball a ρ ⊆ interior K :=
    interior_maximal hballK isOpen_ball
  let h : ℂ → ℝ := fun z => 1 - (z * conj p).re
  have hnonneg (z : ℂ) (hz : ‖z‖ ≤ 1) : 0 ≤ h z := by
    have hle : (z * conj p).re ≤ 1 := by
      have h1 : (z * conj p).re ≤ ‖z * conj p‖ := Complex.re_le_norm _
      rw [norm_mul, Complex.norm_conj, hnormp, mul_one] at h1
      exact h1.trans hz
    dsimp [h]
    linarith
  have hzero_iff (z : ℂ) (hz : ‖z‖ ≤ 1) : h z = 0 ↔ z = p := by
    constructor
    · intro hz0
      have hre : (z * conj p).re = 1 := by dsimp [h] at hz0; linarith
      have hnormle : ‖z * conj p‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_conj, hnormp, mul_one]
        exact hz
      have hnormeq : ‖z * conj p‖ = 1 := by
        have hle := Complex.re_le_norm (z * conj p)
        linarith
      have him : (z * conj p).im = 0 := by
        have hsq := Complex.sq_norm (z * conj p)
        rw [Complex.normSq_apply] at hsq
        nlinarith
      have hw : z * conj p = 1 := by
        apply Complex.ext
        · simpa using hre
        · simpa using him
      calc
        z = z * 1 := (mul_one z).symm
        _ = z * (conj p * p) := by
          rw [Complex.conj_mul', hnormp]
          norm_num
        _ = (z * conj p) * p := by ring
        _ = p := by rw [hw, one_mul]
    · rintro rfl
      dsimp [h]
      rw [Complex.mul_conj', hnormp]
      norm_num
  let ε : ℝ := c / 2
  have hε : 0 < ε := half_pos hc
  have hεc : ε < c := half_lt_self hc
  let B' : ℂ → ℝ := B + ε • h
  let u : ℂ → ℝ := B' - q
  have hh (z : ℂ) : HarmonicAt h z := harmonicAt_one_sub_re_mul_conj p z
  have hB' (z : ℂ) (hz : z ∈ K) : HarmonicAt B' z :=
    (hB z hz).add ((hh z).const_smul (c := ε))
  have hqle' (z : ℂ) (hz : z ∈ K) : q z ≤ B' z := by
    have h1 : q z ≤ B z := by linarith [hcmp z hz]
    have h2 : 0 ≤ h z := hnonneg z (mem_closedBall_zero_iff.mp hz.1)
    change q z ≤ B z + ε • h z
    nlinarith [smul_nonneg hε.le h2]
  have hqlt' (z : ℂ) (hz : z ∈ ball a ρ) : q z < B' z := by
    have hzK := hballK hz
    have hzp : z ≠ p := by
      intro heq
      have hpd : dist p a = ρ := hadist
      rw [heq] at hz
      have : dist p a < ρ := by simpa only [mem_ball, dist_comm] using hz
      linarith
    have h1 : q z ≤ B z := by linarith [hcmp z hzK]
    have h2 : 0 < h z := by
      exact lt_of_le_of_ne (hnonneg z (mem_closedBall_zero_iff.mp hzK.1))
        (fun heq => hzp ((hzero_iff z (mem_closedBall_zero_iff.mp hzK.1)).mp heq.symm))
    change q z < B z + ε • h z
    have h3 : 0 < ε • h z := smul_pos hε h2
    linarith
  have hupos (z : ℂ) (hz : z ∈ ball a ρ) : 0 < u z := by
    have h := hqlt' z hz
    change 0 < B' z - q z
    linarith
  have huzero : u p = 0 := by
    have hBp : B p = 0 := by simp [B, hnormp]
    have hhp : h p = 0 := by
      dsimp [h]
      rw [Complex.mul_conj', hnormp]
      norm_num
    dsimp [u, B']
    rw [hBp, hhp, mul_zero, add_zero, hqp]
    ring
  have hcont : ContinuousOn u (closedBall a ρ) := by
    have hB'c : ContinuousOn B' (closedBall a ρ) := fun z hz =>
      (hB' z (hclosedK hz)).1.continuousAt.continuousWithinAt
    have hqc' : ContinuousOn q (closedBall a ρ) := hqc.mono hclosedK
    exact hB'c.sub hqc'
  have hcd : ContDiffOn ℝ 2 u (ball a ρ) := by
    intro z hz
    have hzK := hballK hz
    exact ((hB' z hzK).1.sub (hq z hzK)).contDiffWithinAt
  have hudiff : DifferentiableAt ℝ u p :=
    ((hB' p hpK).1.differentiableAt (by norm_num)).sub
      ((hq p hpK).differentiableAt (by norm_num))
  have hsum : ∀ x ∈ ball a ρ,
      (∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j *
        fderiv ℝ (fderiv ℝ u) x (![1, Complex.I] i) (![1, Complex.I] j)) +
        (∑ i : Fin 2, (0 : ℝ) * fderiv ℝ u x (![1, Complex.I] i)) -
        0 * u x ≤ 0 := by
    intro x hx
    have hxK := hballK hx
    have hxint := hballint hx
    have hq2 : ContDiffAt ℝ 2 q x := hq x hxK
    have hB'2 : ContDiffAt ℝ 2 B' x := (hB' x hxK).1
    have hlap : Laplacian.laplacian u x = -Laplacian.laplacian q x := by
      have hsub := hB'2.laplacian_sub hq2
      have hB'lap : Laplacian.laplacian B' x = 0 := (hB' x hxK).2.self_of_nhds
      change Laplacian.laplacian (B' - q) x = -Laplacian.laplacian q x
      rw [hsub, hB'lap]
      ring
    have hle : Laplacian.laplacian u x ≤ 0 := by
      rw [hlap]
      linarith [hΔ x hxint]
    rw [sum_identity_fderiv_fderiv_eq_laplacian]
    simpa using hle
  have hAcont : ∀ i j : Fin 2, ContinuousOn
      (fun _ : ℂ => (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) (closedBall a ρ) :=
    fun _ _ => continuousOn_const
  have hbetacont : ∀ i : Fin 2, ContinuousOn
      (fun _ : ℂ => (0 : Fin 2 → ℝ) i) (closedBall a ρ) :=
    fun _ => continuousOn_const
  have hApos : ∀ x ∈ closedBall a ρ, (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    fun _ _ => Matrix.PosDef.one
  have hhopf := planar_hopf_inward_pos (A := fun _ : ℂ => (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (beta := fun _ : ℂ => (0 : Fin 2 → ℝ)) (u := u) (p := a) (q := p) (r := ρ) (C := 0)
    hρ le_rfl hAcont hbetacont hApos hcd hcont hpsphere hudiff hupos huzero hsum
  have hB'deriv : HasFDerivAt B'
      (c • ((‖p‖ ^ 2)⁻¹ • innerSL ℝ p) + ε • (-innerSL ℝ p)) p := by
    have hpne : p ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero] at hnormp
      norm_num at hnormp
    have hlogd : HasFDerivAt (fun z : ℂ => Real.log ‖z‖)
        ((‖p‖ ^ 2)⁻¹ • innerSL ℝ p) p := hasFDerivAt_log_norm_complex hpne
    have hB0 : HasFDerivAt B (c • ((‖p‖ ^ 2)⁻¹ • innerSL ℝ p)) p := hlogd.const_mul c
    have hhd : HasFDerivAt h (-innerSL ℝ p) p := by
      have h1 : HasFDerivAt (fun z : ℂ => 1 - (innerSL ℝ p) z) (0 - innerSL ℝ p) p :=
        (hasFDerivAt_const (1 : ℝ) p).sub (innerSL ℝ p).hasFDerivAt
      have hfun : h = fun z : ℂ => 1 - (innerSL ℝ p) z := by
        funext z
        dsimp [h]
      rw [hfun]
      simpa only [zero_sub] using h1
    simpa only [B'] using hB0.add (hhd.const_smul ε)
  have hB'val : fderiv ℝ B' p ((-ρ) • p) = -c * ρ + ε * ρ := by
    rw [hB'deriv.fderiv]
    simp only [add_apply, smul_apply, neg_apply, innerSL_apply_apply, smul_eq_mul,
      inner_smul_right, real_inner_self_eq_norm_sq, hnormp]
    ring
  have huval : fderiv ℝ u p ((-ρ) • p) = (-c * ρ + ε * ρ) - fderiv ℝ q p ((-ρ) • p) := by
    change (fderiv ℝ (B' - q) p) ((-ρ) • p) = _
    rw [fderiv_sub ((hB' p hpK).1.differentiableAt (by norm_num))
        ((hq p hpK).differentiableAt (by norm_num)),
      sub_apply, hB'val]
  rw [hap] at hhopf
  have hqneg : fderiv ℝ q p ((-ρ) • p) < 0 := by
    rw [huval] at hhopf
    nlinarith [hεc, hρ]
  have hqpos : 0 < fderiv ℝ q p (ρ • p) := by
    have hneg := hqneg
    have hlin : fderiv ℝ q p ((-ρ) • p) = -fderiv ℝ q p (ρ • p) := by
      rw [show (-ρ) • p = -(ρ • p) by rw [neg_smul]]
      exact ContinuousLinearMap.map_neg _ _
    linarith
  have hsmul : fderiv ℝ q p (ρ • p) = ρ * fderiv ℝ q p p := by
    rw [ContinuousLinearMap.map_smul]
    simp only [smul_eq_mul]
  rw [hsmul] at hqpos
  exact pos_of_mul_pos_right hqpos hρ.le

end DifferentialGeometry.Analysis

end
