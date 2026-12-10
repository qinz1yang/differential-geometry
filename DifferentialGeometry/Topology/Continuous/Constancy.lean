module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.Separation.Hausdorff

public section

set_option autoImplicit false

open Set Filter

open scoped Topology

namespace DifferentialGeometry.Topology.Continuous

theorem eq_of_continuousOn_of_eqOn_Ioc {f : ℝ → ℝ} {t c : ℝ} (ht : 0 < t)
    (hcont : ContinuousOn f (Icc 0 t)) (hconst : ∀ s ∈ Ioc 0 t, f s = c) : f 0 = c := by
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) :=
    ((hcont 0 ⟨le_rfl, ht.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT ht) Ioc_subset_Icc_self)).tendsto
  have heq : f =ᶠ[𝓝[>] 0] fun _ => c := by
    filter_upwards [Ioc_mem_nhdsGT ht] with s hs
    exact hconst s hs
  exact tendsto_nhds_unique (hlim.congr' heq) tendsto_const_nhds

end DifferentialGeometry.Topology.Continuous
