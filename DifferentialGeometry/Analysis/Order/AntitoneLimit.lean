module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Order

theorem tendsto_antitoneOn_mul_atTop {V : ℝ → ℝ≥0∞}
    (hV : AntitoneOn V (Ioi 0)) {tau : ℕ → ℝ}
    (htau : ∀ i, 0 < tau i) (hescape : Tendsto tau atTop atTop)
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => V (tau i * a)) atTop (𝓝 (⨅ t : Ioi (0 : ℝ), V t)) := by
  have hm : Antitone (fun t : Ioi (0 : ℝ) => V t) :=
    fun x y hxy => hV x.property y.property hxy
  have hesc : Tendsto (fun i => (⟨tau i * a, mul_pos (htau i) ha⟩ : Ioi (0 : ℝ)))
      atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(hescape.atTop_mul_const ha).eventually_ge_atTop (b : ℝ)] with i hi
    exact hi
  exact (tendsto_atTop_iInf hm).comp hesc

end DifferentialGeometry.Analysis.Order
