module

public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section

open Filter
open scoped Topology

namespace UpperSemicontinuous

theorem of_forall_exists_upper_support {X : Type*} [TopologicalSpace X]
    {f : X → ℝ}
    (h : ∀ y, ∃ U ∈ 𝓝 y, ∃ F : X → ℝ, ContinuousOn F U ∧ F y = f y ∧
      ∀ z ∈ U, f z ≤ F z) :
    UpperSemicontinuous f := by
  intro y A hA
  obtain ⟨U, hU, F, hF, hFy, hle⟩ := h y
  have hFA : F y < A := by simpa only [hFy] using hA
  have hFcont : ContinuousAt F y := hF.continuousAt hU
  filter_upwards [hU, hFcont.eventually (Iio_mem_nhds hFA)] with z hzU hzF
  exact lt_of_le_of_lt (hle z hzU) hzF

end UpperSemicontinuous
