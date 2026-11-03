module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.OrderClosed

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem antitoneOn_Ioo_le_right {alpha beta : Type*} [LinearOrder alpha]
    [TopologicalSpace alpha] [OrderTopology alpha] [DenselyOrdered alpha]
    [ConditionallyCompleteLinearOrder beta] [TopologicalSpace beta] [OrderTopology beta]
    {f : alpha → beta} {a b : alpha} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (ha : AntitoneOn f (Ioo a b)) : f b ≤ f a := by
  have hmid : ∀ y ∈ Ioo a b, f y ≤ f a := by
    intro y hy
    have hx : a ∈ closure (Ioo a y) := by
      rw [closure_Ioo hy.1.ne]
      exact ⟨le_rfl, hy.1.le⟩
    exact ContinuousWithinAt.closure_le hx continuousWithinAt_const
      ((hf a ⟨le_rfl, hab.le⟩).mono (fun x hx => ⟨hx.1.le, hx.2.le.trans hy.2.le⟩))
      (fun x hx => ha ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2.le)
  have hb : b ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]
    exact ⟨hab.le, le_rfl⟩
  exact ContinuousWithinAt.closure_le hb
    ((hf b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self)
    continuousWithinAt_const hmid

end DifferentialGeometry.Topology
