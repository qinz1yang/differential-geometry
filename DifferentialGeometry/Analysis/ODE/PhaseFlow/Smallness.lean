module

public import DifferentialGeometry.Analysis.ODE.PhaseFlow.Perturbation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped NNReal Topology

namespace DifferentialGeometry
namespace PhaseFlow

@[simp] theorem phaseErr_zero : phaseErr 0 = 0 := by
  apply NNReal.eq
  simp [phaseErr]
  rfl

theorem phaseErr_cont : Continuous phaseErr := by
  unfold phaseErr
  apply Continuous.subtype_mk
  fun_prop

theorem phaseErr_tendsto : Tendsto phaseErr (nhds 0) (nhds 0) := by
  have h : Tendsto phaseErr (nhds (0 : NNReal)) (nhds (phaseErr 0)) :=
    phaseErr_cont.continuousAt
  simpa using h

theorem phaseErr_lt_ev {eps : NNReal} (heps : 0 < eps) :
    ∀ᶠ k in nhds 0, phaseErr k < eps :=
  phaseErr_tendsto (Iio_mem_nhds heps)

theorem exists_small_phase_radius
    {K : NNReal → NNReal} (hK0 : K 0 = 0) (hK : ContinuousAt K 0)
    {C r : Real} (hC : 0 ≤ C) (hr : 0 < r) {epsilon : NNReal}
    (hepsilon : 0 < epsilon) :
    ∃ q : NNReal, 0 < q ∧ 6 * (q : Real) < r ∧
      3 * C * (2 * (q : Real)) ^ 2 ≤ (2 / 3 : Real) * (q : Real) ∧
      PhaseFlow.phaseErr (K (2 * q)) < epsilon := by
  have hKt : Tendsto K (nhds 0) (nhds 0) := by
    simpa [hK0] using hK.tendsto
  have htwo : Tendsto (fun q : NNReal => 2 * q) (nhds 0) (nhds 0) := by
    have hcont : Continuous (fun q : NNReal => 2 * q) :=
      continuous_const.mul continuous_id
    have hAt : Tendsto (fun q : NNReal => 2 * q) (nhds (0 : NNReal))
        (nhds ((fun q : NNReal => 2 * q) 0)) :=
      (hcont.continuousAt (x := 0)).tendsto
    simpa using hAt
  have herrEv : ∀ᶠ q : NNReal in nhds 0,
      PhaseFlow.phaseErr (K (2 * q)) < epsilon :=
    PhaseFlow.phaseErr_tendsto.comp (hKt.comp htwo) (Iio_mem_nhds hepsilon)
  obtain ⟨δ, hδ, herr⟩ := Metric.eventually_nhds_iff_ball.mp herrEv
  let accelBound : Real := 1 / (36 * (C + 1))
  have hden : 0 < 36 * (C + 1) := mul_pos (by norm_num) (by linarith)
  have haccelBound : 0 < accelBound := one_div_pos.mpr hden
  let qReal : Real := min (δ / 4) (min (r / 12) accelBound)
  have hqReal : 0 < qReal := by
    dsimp only [qReal]
    exact lt_min (div_pos hδ (by norm_num))
      (lt_min (div_pos hr (by norm_num)) haccelBound)
  let q : NNReal := ⟨qReal, hqReal.le⟩
  have hqδ : qReal ≤ δ / 4 := min_le_left _ _
  have hqRadius : qReal ≤ r / 12 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hqAccel : qReal ≤ accelBound :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hqBall : q ∈ Metric.ball (0 : NNReal) δ := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    change |qReal - 0| < δ
    rw [sub_zero, abs_of_pos hqReal]
    exact hqδ.trans_lt (div_lt_self hδ (by norm_num))
  have herrQ : PhaseFlow.phaseErr (K (2 * q)) < epsilon :=
    herr q hqBall
  have hqProd : qReal * (36 * (C + 1)) ≤ 1 := by
    apply (le_div_iff₀ hden).mp
    simpa only [accelBound, one_div] using hqAccel
  have hcoef : 12 * C * qReal ≤ 2 / 3 := by
    nlinarith [hC, hqReal.le, hqProd]
  refine ⟨q, ?_, ?_, ?_, herrQ⟩
  · exact_mod_cast hqReal
  · change 6 * qReal < r
    nlinarith
  · change 3 * C * (2 * qReal) ^ 2 ≤ (2 / 3 : Real) * qReal
    nlinarith [hqReal.le, hcoef]

end PhaseFlow
end DifferentialGeometry
