module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Algebra.Order.Field.Basic

public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace DifferentialGeometry.Topology.Order.IsCompact

theorem tendsto_of_unique_isMinOn
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {F : P → X → ℝ}
    (hF : Continuous (Function.uncurry F)) {c : P → X} {p0 : P}
    (hc0 : c p0 ∈ K)
    (hmem : ∀ᶠ p in 𝓝 p0, c p ∈ K)
    (hmin : ∀ᶠ p in 𝓝 p0, IsMinOn (F p) K (c p))
    (hmin0 : IsMinOn (F p0) K (c p0))
    (huniq : ∀ y ∈ K, F p0 y = F p0 (c p0) → y = c p0) :
    Tendsto c (𝓝 p0) (𝓝 (c p0)) := by
  apply hK.tendsto_nhds_of_unique_mapClusterPt hmem
  intro y hyK hycl
  have hle : F p0 y ≤ F p0 (c p0) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hlim : MapClusterPt (F p0 y) (𝓝 p0) (fun p => F p (c p)) := by
      rw [mapClusterPt_iff_frequently]
      intro W hW
      have hpre : (Function.uncurry F) ⁻¹' W ∈ 𝓝 (p0, y) := hF.continuousAt hW
      rw [nhds_prod_eq] at hpre
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.mp hpre
      refine ((hycl.frequently hB).and_eventually hA).mono fun p hp => ?_
      have hmem : (p, c p) ∈ A ×ˢ B := by
        rw [Set.mem_prod]
        exact ⟨hp.2, hp.1⟩
      simpa only [Set.mem_preimage, Function.uncurry_apply_pair] using hAB hmem
    have hcont : ContinuousAt (fun p => F p (c p0)) p0 :=
      hF.continuousAt.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)
    have hev : ∀ᶠ p in 𝓝 p0, F p (c p) < F p0 (c p0) + ε := by
      filter_upwards [hmin,
        hcont.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε))] with p hminp hlt
      exact (isMinOn_iff.mp hminp (c p0) hc0).trans_lt hlt
    exact isClosed_Iic.mem_of_mapClusterPt hlim (hev.mono fun p hp => hp.le)
  have hge : F p0 (c p0) ≤ F p0 y := isMinOn_iff.mp hmin0 y hyK
  exact huniq y hyK (le_antisymm hle hge)

end DifferentialGeometry.Topology.Order.IsCompact
