module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Order.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem not_exists_continuous_posDef_extension_of_tendsto_zero
    (g : ℝ → E →L[ℝ] E →L[ℝ] ℝ) {v : E} (hv : v ≠ 0)
    (hcont : ContinuousOn (fun t => g t v v) (Icc 0 1))
    (hpos : ∀ t ∈ Icc 0 1, ∀ w : E, w ≠ 0 → 0 < g t w w)
    (hlim : Tendsto (fun t => g t v v) (𝓝[<] 1) (𝓝 0)) : False := by
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := by
    rw [show Ioo (0 : ℝ) 1 = Ioi 0 ∩ Iio 1 from rfl]
    rw [← nhdsWithin_inter_of_mem (s := Ioi (0 : ℝ)) (t := Iio 1)
      (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))]
    exact self_mem_nhdsWithin
  have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[<] 1 :=
    mem_of_superset hIoo (fun x hx => ⟨hx.1.le, hx.2.le⟩)
  have hleft : Tendsto (fun t => g t v v) (𝓝[<] 1) (𝓝 (g 1 v v)) :=
    (hcont 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin hmem
  have hzero : g 1 v v = 0 := tendsto_nhds_unique hleft hlim
  have hpositive : 0 < g 1 v v := hpos 1 ⟨zero_le_one, le_rfl⟩ v hv
  linarith

end DifferentialGeometry.Geometry.Metric

end
