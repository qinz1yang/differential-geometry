module

public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Topology

theorem isOpen_setOf_upperSemicontinuous_comp_lt_lowerSemicontinuous
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} (hU : IsOpen U)
    {f : X → Y} (hf : ContinuousOn f U) {c : Y → WithTop ℝ} (hc : UpperSemicontinuous c)
    {L : X → ℝ} (hL : LowerSemicontinuousOn L U) :
    IsOpen {Z | Z ∈ U ∧ c (f Z) < (L Z : WithTop ℝ)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxU, hxlt⟩
  obtain ⟨z, hcz, hzL⟩ := exists_between hxlt
  have hz_top : z < (⊤ : WithTop ℝ) := lt_of_lt_of_le hzL le_top
  lift z to ℝ using (lt_top_iff_ne_top.mp hz_top) with a
  have hca : c (f x) < (a : WithTop ℝ) := hcz
  have haL : a < L x := WithTop.coe_lt_coe.1 hzL
  have hc_ev : ∀ᶠ y in 𝓝 x, c (f y) < (a : WithTop ℝ) :=
    (hf.continuousAt (hU.mem_nhds hxU)).eventually
      ((hc.upperSemicontinuousAt (f x)) (a : WithTop ℝ) hca)
  have hL_ev : ∀ᶠ y in 𝓝 x, a < L y := by
    have hU_ev : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hxU
    have hL_evU : ∀ᶠ y in 𝓝 x, y ∈ U → a < L y :=
      eventually_nhdsWithin_iff.mp (hL x hxU a haL)
    filter_upwards [hU_ev, hL_evU] with y hyU hyL
    exact hyL hyU
  filter_upwards [hU.mem_nhds hxU, hc_ev, hL_ev] with y hyU hyc hyL
  exact ⟨hyU, hyc.trans_le (WithTop.coe_le_coe.2 hyL.le)⟩

end DifferentialGeometry.Topology
