module

public import DifferentialGeometry.Analysis.ODE.Flow.Planar.ConstantHalfSpaceFlow
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.ConstantHyperplaneFlow
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.NonvanishingPlanarFlow
public import DifferentialGeometry.Analysis.ODE.Flow.Planar.PlanarFlowBox
public import DifferentialGeometry.Topology.Flow.FirstReturn
public import DifferentialGeometry.Topology.Flow.TransverseReturns
public import DifferentialGeometry.Topology.PlanarJordan.ReturnDisk

@[expose] public section

section

open Set

namespace DifferentialGeometry.Analysis

theorem not_mem_transverse_segment_of_pos
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (σ : ℝ →ᵃ[ℝ] ℂ) {ε a t : ℝ} (e : OpenPartialHomeomorph (ℝ × ℝ) ℂ)
    (hsource : e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
    (he : ∀ p, e p = φ p.2 (σ p.1)) (ha : a ∈ Ioo (-ε) ε) (ht : 0 < t) :
    φ t (σ a) ∉ σ '' Ioo (-ε) ε := by
  rintro ⟨b, hb, hbe⟩
  let r := max |a| |b|
  have hr : r < ε := max_lt (abs_lt.mpr ha) (abs_lt.mpr hb)
  have haK : a ∈ Icc (-r) r := abs_le.mp (le_max_left |a| |b|)
  have hbK : b ∈ Icc (-r) r := abs_le.mp (le_max_right |a| |b|)
  obtain ⟨T, hT, ⟨c, hc, hce⟩, havoid⟩ :=
    DifferentialGeometry.Topology.Flow.exists_first_return_to_transverse_segment φ e hsource he hr haK
      ⟨t, ht, b, hbK, hbe⟩
  have hcε : c ∈ Ioo (-ε) ε := by constructor <;> linarith [hc.1, hc.2]
  have havoid' (s : ℝ) (hs : s ∈ Ioo 0 T) : φ s (σ a) ∉ σ '' uIcc a c := by
    intro hm
    apply havoid s hs
    apply image_mono (t := Icc (-r) r) ?_ hm
    intro u hu
    exact ⟨(le_min haK.1 hc.1).trans hu.1, hu.2.trans (max_le haK.2 hc.2)⟩
  obtain ⟨U, _, _, _, ⟨d⟩, hforward | hbackward⟩ :=
    DifferentialGeometry.Topology.PlanarJordan.exists_trapped_disk_of_transverse_return
      φ σ e hsource he ha hcε hT hce.symm
      (injective_orbit_of_nonvanishing φ hv hnz hderiv (σ a)).injOn havoid'
  · obtain ⟨z, _, hz⟩ := exists_zero_of_forward_invariant_disk d φ hv.continuousOn
      hforward (fun z _ s _ ↦ (hderiv z s).hasDerivWithinAt)
    exact hnz z hz
  · have hrev (z : ℂ) (s : ℝ) :
        HasDerivAt (fun t ↦ φ.reverse t z) (-v (φ.reverse s z)) s := by
      simpa only [Function.comp_def, neg_one_smul, φ.reverse_apply] using
        (hderiv z (-s)).scomp s (hasDerivAt_neg s)
    obtain ⟨z, _, hz⟩ := exists_zero_of_forward_invariant_disk d φ.reverse
      (v := fun z ↦ -v z) hv.neg.continuousOn hbackward
      (fun z _ s _ ↦ (hrev z s).hasDerivWithinAt)
    exact hnz z (neg_eq_zero.mp hz)

end DifferentialGeometry.Analysis
end

section

open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_transverse_returns_of_frequent_visits
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ φ s x) (v (φ t x)) t)
    {K : Set ℂ} (hK : IsCompact K) (hnz : ∀ x ∈ K, v x ≠ 0)
    {z : ℂ} (hfreq : ∃ᶠ t in atTop, φ t z ∈ K) :
    ∃ x ∈ K, ∃ ε > 0, ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = φ p.2 (x + p.1 • (Complex.I * v x))) ∧
      ∀ T : ℝ, ∃ t ≥ T, ∃ u ∈ Ioo (-ε) ε,
        φ t z = x + u • (Complex.I * v x) := by
  obtain ⟨x, hx, hcluster⟩ := hK.exists_mapClusterPt_of_frequently hfreq
  obtain ⟨ε, hε, e, hsource, he, heinv, heq⟩ :=
    exists_smooth_planar_flowBox φ hv hderiv (hnz x hx)
  have hzero : e (0, 0) = x := by
    rw [heq]
    simp only [zero_smul, add_zero, φ.map_zero_apply]
  have hxTarget : x ∈ e.target := hzero ▸ e.map_source (by
    rw [hsource]
    exact ⟨⟨neg_neg_of_pos hε, hε⟩, ⟨neg_neg_of_pos hε, hε⟩⟩)
  have hvisits : ∀ T : ℝ, ∃ t ≥ T, φ t z ∈ e.target :=
    frequently_atTop.mp (mapClusterPt_iff_frequently.mp hcluster e.target
      (e.open_target.mem_nhds hxTarget))
  exact ⟨x, hx, ε, hε, e, hsource, he, heinv, heq,
    DifferentialGeometry.Topology.Flow.exists_transverse_hit_after φ e hsource heq hvisits⟩

theorem exists_transverse_returns_of_trapped_orbit
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hderiv : ∀ x t, HasDerivAt (fun s ↦ φ s x) (v (φ t x)) t)
    {K : Set ℂ} (hK : IsCompact K) (hnz : ∀ x ∈ K, v x ≠ 0)
    {z : ℂ} (hstay : ∀ t ≥ 0, φ t z ∈ K) :
    ∃ x ∈ K, ∃ ε > 0, ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ,
      e.source = Ioo (-ε) ε ×ˢ Ioo (-ε) ε ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ p, e p = φ p.2 (x + p.1 • (Complex.I * v x))) ∧
      ∀ T : ℝ, ∃ t ≥ T, ∃ u ∈ Ioo (-ε) ε,
        φ t z = x + u • (Complex.I * v x) := by
  exact exists_transverse_returns_of_frequent_visits φ hv hderiv hK hnz
    (((eventually_ge_atTop (0 : ℝ)).mono (fun t ht ↦ hstay t ht)).frequently)

end DifferentialGeometry.Analysis
end

section

open Set Filter
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem eventually_not_mem_isCompact
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) :
    ∀ᶠ t in atTop, φ t z ∉ K := by
  by_contra h
  obtain ⟨x, _, ε, _, e, hsource, _, _, he, hreturns⟩ :=
    exists_transverse_returns_of_frequent_visits φ hv hderiv hK (fun x _ ↦ hnz x) h
  let σ : ℝ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℝ x +
    (LinearMap.toSpanSingleton ℝ ℂ (Complex.I * v x)).toAffineMap
  obtain ⟨s, _, a, ha, hsa⟩ := hreturns 0
  obtain ⟨t, ht, b, hb, htb⟩ := hreturns (s + 1)
  have hhit : φ (t - s) (σ a) = σ b := by
    change φ (t - s) (x + a • (Complex.I * v x)) = x + b • (Complex.I * v x)
    rw [← hsa, ← φ.map_add, sub_add_cancel]
    exact htb
  apply not_mem_transverse_segment_of_pos φ hv.continuous hnz hderiv σ e hsource he ha
    (by linarith : 0 < t - s)
  exact ⟨b, hb, hhit.symm⟩

theorem exists_time_ge_not_mem_isCompact
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) (T : ℝ) :
    ∃ t ≥ T, φ t z ∉ K :=
  frequently_atTop.mp (eventually_not_mem_isCompact φ hv hnz hderiv hK z).frequently T

end DifferentialGeometry.Analysis
end

open Set Metric
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_pos_rightEdge_crossing
    (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hnz : ∀ z, v z ≠ 0)
    (hderiv : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (hfixed : ∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1)
    {z : ℂ} (hzre : z.re ∈ Ico 0 1) (hzim : z.im ∈ Icc 0 1) :
    ∃ t > 0, (φ t z).re = 1 := by
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hlo (w : ℂ) (hw : w.im = 0) : v w = 1 := hfixed w (Or.inr (Or.inr (Or.inl hw.le)))
  have hhi (w : ℂ) (hw : w.im = 1) : v w = 1 := hfixed w (Or.inr (Or.inr (Or.inr hw.ge)))
  have hboundary (b : ℝ) (hline : ∀ w : ℂ, w.im = b → v w = 1) (hb : z.im = b) :
      ∃ t > 0, (φ t z).re = 1 := by
    have he := integralCurve_eq_translation_on_constant_hyperplane hv1 Complex.imCLM
      (1 : ℂ) (by simp) hline (hderiv z) (t := 0)
      (by simpa only [φ.map_zero_apply, Complex.imCLM_apply] using hb) (1 - z.re)
    rw [φ.map_zero_apply] at he
    refine ⟨1 - z.re, sub_pos.mpr hzre.2, ?_⟩
    rw [he]
    simp [Complex.real_smul]
  rcases eq_or_lt_of_le hzim.1 with hzero | hzero
  · exact hboundary 0 hlo hzero.symm
  rcases lt_or_eq_of_le hzim.2 with hone | hone
  · have hstrip (t : ℝ) : 0 < (φ t z).im ∧ (φ t z).im < 1 := by
      have lower := lt_iff_of_integralCurve_constant_hyperplane
        hv1 (-Complex.imCLM) 1 (by simp) (b := 0)
        (fun w hw ↦ hlo w (by simpa using hw)) (hderiv z) t 0
      have upper := lt_iff_of_integralCurve_constant_hyperplane
        hv1 Complex.imCLM 1 (by simp) hhi (hderiv z) t 0
      exact ⟨by simpa only [φ.map_zero_apply, neg_apply, Complex.imCLM_apply, neg_lt_zero]
        using lower.mpr (by simpa using hzero),
        upper.mpr (by simpa only [φ.map_zero_apply, Complex.imCLM_apply] using hone)⟩
    obtain ⟨t, ht, hout⟩ := exists_time_ge_not_mem_isCompact φ hv hnz hderiv
      (isCompact_closedBall (0 : ℂ) 2) z 0
    have hleft : 0 ≤ (φ t z).re :=
      le_of_integralCurve_constant_incoming_halfSpace hv Complex.reCLM (1 : ℂ)
        (by simp) (fun w hw ↦ hfixed w (Or.inl hw)) (hderiv z)
        (by simpa only [φ.map_zero_apply, Complex.reCLM_apply] using hzre.1) ht
    have hright : 1 < (φ t z).re := by
      by_contra h
      apply hout
      rw [mem_closedBall, dist_zero_right]
      calc
        ‖φ t z‖ ≤ |(φ t z).re| + |(φ t z).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 := by
          rw [abs_of_nonneg hleft, abs_of_nonneg (hstrip t).1.le]
          linarith [(hstrip t).2, le_of_not_gt h]
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t
      (Complex.continuous_re.comp (φ.continuous continuous_id continuous_const))
      (show (1 : ℝ) ∈ Icc (φ 0 z).re (φ t z).re from
        ⟨by simpa only [φ.map_zero_apply] using hzre.2.le, hright.le⟩)
    refine ⟨s, pos_of_integralCurve_constant_halfSpace_crossing hv Complex.reCLM
      (1 : ℂ) (by simp) (fun w hw ↦ hfixed w (Or.inr (Or.inl hw)))
      (hderiv z) (by simpa only [φ.map_zero_apply, Complex.reCLM_apply] using hzre.2) hs, hs⟩
  · exact hboundary 1 hhi hone

end DifferentialGeometry.Analysis
