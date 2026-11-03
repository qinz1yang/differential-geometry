module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusEdgeChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

def lam1 (q : ℂ) : ℝ := 2 * ‖q‖ / ((‖q‖ - q.re) * (‖q‖ + kap))

theorem four_t {q : ℂ} (hk : kap < ‖q‖) (hre : q.re < ‖q‖) :
    4 * tOf q * (1 - tOf q) = lam1 q * (kap - q.re) := by
  have hk0 : 0 < kap := by norm_num [kap]
  have hr : 0 < ‖q‖ := lt_trans hk0 hk
  have hpos : 0 < ‖q‖ - q.re := sub_pos.mpr hre
  have hsq : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hc := cR_pos hk
  have hc2 := cR_sq hk
  have hv2 : q.im ^ 2 = (‖q‖ - q.re) * (‖q‖ + q.re) := by
    have h : (‖q‖ - q.re) * (‖q‖ + q.re) = ‖q‖ ^ 2 - q.re ^ 2 := by ring
    rw [h, hsq]; ring
  have h1 : 4 * tOf q * (1 - tOf q) = 1 - (zOf q / edgeRadialScale ‖q‖) ^ 2 := by
    unfold tOf
    ring
  rw [h1, div_pow, hc2, zOf, div_pow, hv2, lam1]
  have hk1 : ‖q‖ - kap ≠ 0 := (sub_pos.mpr hk).ne'
  have hk2 : ‖q‖ + kap ≠ 0 := by linarith only [hk0, hk]
  field_simp
  ring

def eta1 (u : ℝ) : ℝ := Real.smoothTransition ((kap + 1 / 25 - u) / (1 / 50))

def eta2 (m : ℝ) : ℝ := Real.smoothTransition ((m - 4 / 5) / (1 / 20))

def cut (q : ℂ) : ℝ := eta1 q.re * eta2 (‖q‖ ^ 2)

theorem cut_nonneg (q : ℂ) : 0 ≤ cut q :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem cut_le_one (q : ℂ) : cut q ≤ 1 := by
  unfold cut eta1 eta2
  have h1 := Real.smoothTransition.le_one ((kap + 1 / 25 - q.re) / (1 / 50))
  have h2 := Real.smoothTransition.le_one ((‖q‖ ^ 2 - 4 / 5) / (1 / 20))
  have h3 := Real.smoothTransition.nonneg ((kap + 1 / 25 - q.re) / (1 / 50))
  have h4 := Real.smoothTransition.nonneg ((‖q‖ ^ 2 - 4 / 5) / (1 / 20))
  exact (mul_le_mul_of_nonneg_right h1 h4).trans (by simpa only [one_mul] using h2)

theorem cut_support {q : ℂ} (h : cut q ≠ 0) :
    q.re < kap + 1 / 25 ∧ 4 / 5 < ‖q‖ ^ 2 := by
  by_contra hcon
  apply h
  rw [not_and_or] at hcon
  unfold cut eta1 eta2
  rcases hcon with h1 | h2
  · have h0 : Real.smoothTransition ((kap + 1 / 25 - q.re) / (1 / 50)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have := not_lt.mp h1
        exact div_nonpos_of_nonpos_of_nonneg (by linarith only [this]) (by norm_num))
    rw [h0, zero_mul]
  · have h0 : Real.smoothTransition ((‖q‖ ^ 2 - 4 / 5) / (1 / 20)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        have := not_lt.mp h2
        exact div_nonpos_of_nonpos_of_nonneg (by linarith only [this]) (by norm_num))
    rw [h0, mul_zero]

theorem cut_eq_one {q : ℂ} (h1 : q.re ≤ kap + 1 / 50) (h2 : 17 / 20 ≤ ‖q‖ ^ 2) :
    cut q = 1 := by
  unfold cut eta1 eta2
  rw [Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by norm_num : (0 : ℝ) < 1 / 50)]
      linarith only [h1]), Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by norm_num : (0 : ℝ) < 1 / 20)]
      linarith only [h2]), one_mul]

theorem contDiff_cut : ContDiff ℝ ∞ cut := by
  unfold cut eta1 eta2
  have hre : ContDiff ℝ ∞ (fun q : ℂ => q.re) := Complex.reCLM.contDiff
  have hn : ContDiff ℝ ∞ (fun q : ℂ => ‖q‖ ^ 2) := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub hre).div_const (1 / 50)))).mul
    (Real.smoothTransition.contDiff.comp ((hn.sub contDiff_const).div_const (1 / 20)))

def lamMix (q : ℂ) : ℝ := (1 - cut q) + cut q * lam1 q

theorem support_lt {q : ℂ} (h : cut q ≠ 0) : q.re < ‖q‖ ∧ kap < ‖q‖ := by
  obtain ⟨h1, h2⟩ := cut_support h
  unfold kap at h1 ⊢
  have hn := norm_nonneg q
  have hlt : (21 / 25 : ℝ) < ‖q‖ := by
    have h4 : ((21 : ℝ) / 25) ^ 2 < ‖q‖ ^ 2 := by linarith only [h2]
    calc (21 / 25 : ℝ) < Real.sqrt (‖q‖ ^ 2) := Real.lt_sqrt_of_sq_lt h4
      _ = ‖q‖ := Real.sqrt_sq hn
  exact ⟨by linarith only [h1, hlt], by linarith only [hlt]⟩

theorem lam1_pos {q : ℂ} (h : cut q ≠ 0) : 0 < lam1 q := by
  obtain ⟨h1, h2⟩ := support_lt h
  have hk0 : 0 < kap := by norm_num [kap]
  unfold lam1
  apply div_pos
  · linarith only [hk0, h2]
  · exact mul_pos (sub_pos.mpr h1) (by linarith only [hk0, h2])

theorem lamMix_pos (q : ℂ) : 0 < lamMix q := by
  unfold lamMix
  by_cases h : cut q = 0
  · rw [h]
    norm_num
  · have hp := lam1_pos h
    have h0 : 0 < cut q := lt_of_le_of_ne (cut_nonneg q) (Ne.symm h)
    have h1 := cut_le_one q
    have h2 : 0 ≤ 1 - cut q := by linarith only [h1]
    rw [add_comm]
    exact add_pos_of_pos_of_nonneg (mul_pos h0 hp) h2

theorem lam1_eq_of_cut {q : ℂ} (h : cut q = 1) : lamMix q = lam1 q := by
  unfold lamMix
  rw [h, sub_self, one_mul, zero_add]

theorem contDiffAt_lam1 {q : ℂ} (h1 : q.re < ‖q‖) (hq : kap < ‖q‖) :
    ContDiffAt ℝ ∞ lam1 q := by
  have hk0 : 0 < kap := by norm_num [kap]
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, norm_zero] at hq
    exact absurd hq (not_lt.mpr hk0.le)
  have hn : ContDiffAt ℝ ∞ (fun q : ℂ => ‖q‖) q := contDiffAt_norm ℝ hq0
  unfold lam1
  refine (contDiffAt_const.mul hn).div ?_ ?_
  · exact (hn.sub Complex.reCLM.contDiff.contDiffAt).mul (hn.add contDiffAt_const)
  · exact (mul_pos (sub_pos.mpr h1) (by linarith)).ne'

theorem contDiff_lamMix : ContDiff ℝ ∞ lamMix := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hO : q.re < 17 / 20 ∧ 3 / 4 < ‖q‖ ^ 2
  · obtain ⟨h1, h2⟩ := hO
    have hn := norm_nonneg q
    have hlt : (17 / 20 : ℝ) < ‖q‖ := by
      have h4 : ((17 : ℝ) / 20) ^ 2 < ‖q‖ ^ 2 := by linarith only [h2]
      calc (17 / 20 : ℝ) < Real.sqrt (‖q‖ ^ 2) := Real.lt_sqrt_of_sq_lt h4
        _ = ‖q‖ := Real.sqrt_sq hn
    have hq : kap < ‖q‖ := by
      unfold kap
      linarith only [hlt]
    have hl := contDiffAt_lam1 (by linarith only [h1, hlt]) hq
    unfold lamMix
    exact (contDiffAt_const.sub contDiff_cut.contDiffAt).add
      (contDiff_cut.contDiffAt.mul hl)
  · have hF : IsClosed {q : ℂ | q.re ≤ kap + 1 / 25 ∧ 4 / 5 ≤ ‖q‖ ^ 2} :=
      (isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le continuous_const (continuous_norm.pow 2))
    have hqF : ¬ (q.re ≤ kap + 1 / 25 ∧ 4 / 5 ≤ ‖q‖ ^ 2) := by
      rintro ⟨h1, h2⟩
      apply hO
      unfold kap at h1
      exact ⟨by linarith only [h1], by linarith only [h2]⟩
    have hev : ∀ᶠ q' in nhds q, lamMix q' = 1 := by
      filter_upwards [hF.isOpen_compl.mem_nhds hqF] with q' hq'
      have : cut q' = 0 := by
        by_contra hne
        obtain ⟨a, b⟩ := cut_support hne
        exact hq' ⟨a.le, b.le⟩
      unfold lamMix
      rw [this]
      ring
    exact contDiffAt_const.congr_of_eventuallyEq hev

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
