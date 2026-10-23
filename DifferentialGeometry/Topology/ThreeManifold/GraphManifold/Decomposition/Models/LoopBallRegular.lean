import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopBallDefining
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.LoopBallOrbit

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem loopBallDefining_regular (z : loopCircleBase) (hz : loopBallDefining z = 0) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) loopBallDefining z ≠ 0 := by
  classical
  have hz0 := loopBallDefining_zero.mp hz
  have ht : loopCircleSection z ∈ loopActualBallChart.target := hz0.1
  let x := loopActualBallChart.symm (loopCircleSection z)
  have hxs : x ∈ loopActualBallChart.source := loopActualBallChart.symm.map_source ht
  have hxn : ‖x‖ = 1 := hz0.2
  have hxv : loopActualBallChart x = loopCircleSection z :=
    loopActualBallChart.right_inv ht
  have hxd : loopActualBallChart x ∈ loopCircleDomain := by
    rw [hxv]
    exact loopCircleSection_domain z
  let f : ℝ → SphereCarrier.{0} := fun r => loopActualBallChart (r • x)
  have hr : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun r : ℝ => r • x) :=
    (show ContDiff ℝ ∞ (fun r : ℝ => r • x) from
      contDiff_id.smul contDiff_const).contMDiff
  have hf : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ f 1 := by
    have h1 : (1 : ℝ) • x = x := one_smul ℝ x
    exact (loopActualBallChart.contMDiffOn_toFun.contMDiffAt
      (loopActualBallChart.open_source.mem_nhds (h1.symm ▸ hxs))).comp 1 hr.contMDiffAt
  have hf1 : f 1 = loopCircleSection z := by simp only [f, one_smul, hxv]
  have hd1 : f 1 ∈ loopCircleDomain := by simpa only [f, one_smul] using hxd
  have hn : ∀ᶠ r in 𝓝 (1 : ℝ), f r ∈ loopCircleDomain :=
    hf.continuousAt (loopCircleDomain.isOpen.mem_nhds hd1)
  let safe : ℝ → SphereCarrier.{0} := fun r => if f r ∈ loopCircleDomain then f r
    else loopCircleSection z
  have hs : ∀ r, safe r ∈ loopCircleDomain := by
    intro r
    dsimp only [safe]
    split_ifs with hd
    · exact hd
    · exact loopCircleSection_domain z
  let q : ℝ → loopCircleDomain := fun r => ⟨safe r, hs r⟩
  have hsafe : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ safe 1 := by
    apply hf.congr_of_eventuallyEq
    filter_upwards [hn] with r hd
    exact ite_eq_left hd
  have hq : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ q 1 :=
    (ContMDiffAt.subtypeVal_comp_iff loopCircleDomain q 1).mp hsafe
  let c : ℝ → loopCircleBase := fun r => loopCircleProjection (q r)
  have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ c 1 :=
    loopCircleProjection_smooth.contMDiffAt.comp 1 hq
  have hq1 : q 1 = ⟨loopCircleSection z, loopCircleSection_domain z⟩ := by
    apply Subtype.ext
    change safe 1 = loopCircleSection z
    rw [show safe 1 = f 1 from ite_eq_left hd1, hf1]
  have hc1 : c 1 = z := by
    change loopCircleProjection (q 1) = z
    rw [hq1, loopCircleSection_projection]
  have he : (fun r => loopBallDefining (c r)) =ᶠ[𝓝 (1 : ℝ)]
      (fun r : ℝ => 16 * (1 - r)) := by
    filter_upwards [hn, Ioo_mem_nhds (by norm_num : (9 / 10 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 11 / 10)] with r hd hb
    have hp : 0 < r := (by norm_num : (0 : ℝ) < 9 / 10).trans hb.1
    have hrs : r • x ∈ loopActualBallChart.source := by
      rw [loopActualBallChart_source, mem_ball_zero_iff, norm_smul, hxn, mul_one,
        Real.norm_of_nonneg hp.le]
      exact hb.2.trans (by norm_num : (11 / 10 : ℝ) < 6 / 5)
    have hqr : q r = ⟨f r,hd⟩ := by
      apply Subtype.ext
      exact ite_eq_left hd
    have hct : loopCircleSection (c r) ∈ loopActualBallChart.target := by
      change loopCircleSection (loopCircleProjection (q r)) ∈ _
      rw [hqr]
      rw [loopBallRotation_section hrs hd]
      exact loopActualBallChart.map_source (loopBallRotation_source hrs 1)
    rw [loopBallDefining_target hct]
    change loopBallProfile ‖loopActualBallChart.symm
      (loopCircleSection (loopCircleProjection (q r)))‖ = _
    rw [hqr, loopBallRotation_inverse_norm hrs hd, norm_smul, hxn, mul_one,
      Real.norm_of_nonneg hp.le,
      loopBallProfile_small (hb.2.le.trans (by norm_num : (11 / 10 : ℝ) ≤ 37 / 32))]
  have ha : HasDerivAt (fun r : ℝ => 16 * (1 - r)) (-16) 1 := by
    have hh := ((hasDerivAt_const (1 : ℝ) 1).sub
      (hasDerivAt_id (1 : ℝ))).const_mul 16
    simpa using hh
  have hg := ha.congr_of_eventuallyEq he
  intro hzero
  have hdg := loopBallDefining_smooth.mdifferentiableAt (x := c 1) (by simp)
  have hdc := hc.mdifferentiableAt (by simp)
  have hloop := DifferentialGeometry.Analysis.Calculus.hasDerivAt_comp_mfderiv_along
    (𝓡 2) loopBallDefining c 1 hdg hdc
  have hzero' : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) loopBallDefining (c 1) = 0 := hc1.symm ▸ hzero
  have hh : (-16 : ℝ) = 0 := by
    simpa only [hzero', zero_apply, map_zero] using hg.unique hloop
  norm_num at hh

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
