module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Filter Metric Set

namespace DifferentialGeometry.Topology

theorem eventually_forall_mem_of_tendstoUniformly_of_isCompact_range
    {A F : Type*} [PseudoMetricSpace F]
    (f : A → F) (v : Nat → A → F) (K : Set F)
    (hfc : IsCompact (range f)) (hfK : ∀ r, f r ∈ interior K)
    (hv : TendstoUniformly v f atTop) :
    ∀ᶠ n in atTop, ∀ r, v n r ∈ K := by
  obtain ⟨δ, hδ, hthick⟩ :=
    hfc.exists_thickening_subset_open isOpen_interior (by
      rintro _ ⟨r, rfl⟩
      exact hfK r)
  have hclose := (Metric.tendstoUniformly_iff.mp hv) δ hδ
  filter_upwards [hclose] with n hn
  intro r
  apply interior_subset
  apply hthick
  exact Metric.mem_thickening_iff.mpr
    ⟨f r, mem_range_self r, by simpa only [dist_comm] using hn r⟩

theorem exists_isCompact_mapsTo_of_tendstoUniformlyOn
    {X F : Type*} [PseudoMetricSpace F] [LocallyCompactSpace F]
    {S : Set F} (hS : IsCompact S) {U : Set F} (hU : IsOpen U) (hSU : S ⊆ U)
    {D : Set X} {v : X → F} {u : ℕ → X → F} (hv : MapsTo v D S)
    (hu : TendstoUniformlyOn u v atTop D) :
    ∃ K : Set F, IsCompact K ∧ K ⊆ U ∧ S ⊆ K ∧
      ∀ᶠ j in atTop, MapsTo (u j) D K := by
  obtain ⟨η, hη, hηU⟩ := hS.exists_cthickening_subset_open hU hSU
  obtain ⟨ρ, hρ, hρK⟩ := hS.exists_isCompact_cthickening
  let K := cthickening (min η ρ) S
  have hK : IsCompact K := hρK.of_isClosed_subset isClosed_cthickening
    (cthickening_mono (min_le_right η ρ) S)
  have hnear : ∀ᶠ j in atTop, ∀ x ∈ D, dist (v x) (u j x) < min η ρ :=
    Metric.tendstoUniformlyOn_iff.mp hu _ (lt_min hη hρ)
  refine ⟨K, hK, (cthickening_mono (min_le_left η ρ) S).trans hηU,
    self_subset_cthickening S, ?_⟩
  filter_upwards [hnear] with j hj x hx
  exact mem_cthickening_of_dist_le (u j x) (v x) (min η ρ) S (hv hx)
    (by simpa only [dist_comm] using (hj x hx).le)

end DifferentialGeometry.Topology
