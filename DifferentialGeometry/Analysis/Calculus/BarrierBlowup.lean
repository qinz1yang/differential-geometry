module

public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem le_blowupTime_of_lower_barrier_bound {s b : ℝ → ℝ} {ω T : ℝ}
    (hT : 0 < T)
    (hb : ∀ t, 0 < t → t < ω → t < T → b t ≤ s t)
    (hpole : Tendsto b (𝓝[<] T) atTop)
    (hbound : ∃ B, ∀ t ∈ Icc 0 T, s t ≤ B) : ω ≤ T := by
  by_contra hnot
  have hTω : T < ω := lt_of_not_ge hnot
  rcases hbound with ⟨B, hB⟩
  have hnear : Ioo 0 T ∈ 𝓝[<] T := Ioo_mem_nhdsLT hT
  obtain ⟨t, hlarge, ht⟩ :=
    ((hpole.eventually_gt_atTop B).and hnear).exists
  have htpos : 0 < t := ht.1
  have htT : t < T := ht.2
  have hbt : b t ≤ s t := hb t htpos (lt_trans htT hTω) htT
  have hst : s t ≤ B := hB t ⟨htpos.le, htT.le⟩
  linarith

end DifferentialGeometry.Analysis
