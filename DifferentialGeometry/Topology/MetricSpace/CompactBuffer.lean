module

public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

open Set

namespace DifferentialGeometry.Topology

theorem image_symm_cthickening_subset_source {M E : Type*}
    [PseudoEMetricSpace E] {e : PartialEquiv M E} {K : Set M} {r : ℝ}
    (hbuffer : Metric.cthickening r (e '' K) ⊆ e.target) :
    e.symm '' Metric.cthickening r (e '' K) ⊆ e.source := by
  rintro x ⟨y, hy, rfl⟩
  exact e.map_target (hbuffer hy)

theorem isCompact_image_symm_cthickening {M E : Type*} [TopologicalSpace M]
    [PseudoEMetricSpace E] {e : PartialEquiv M E} {K : Set M} {r : ℝ}
    (he_symm : ContinuousOn e.symm e.target)
    (hbuffer : Metric.cthickening r (e '' K) ⊆ e.target)
    (hcompact : IsCompact (Metric.cthickening r (e '' K))) :
    IsCompact (e.symm '' Metric.cthickening r (e '' K)) :=
  hcompact.image_of_continuousOn (he_symm.mono hbuffer)

theorem exists_isCompact_cthickening_preimage {M E : Type*} [TopologicalSpace M]
    [PseudoMetricSpace E] [LocallyCompactSpace E] {e : PartialEquiv M E} {K : Set M} {U : Set E}
    (he : ContinuousOn e e.source) (he_symm : ContinuousOn e.symm e.target)
    (he_target : IsOpen e.target) (hK : IsCompact K) (hKsrc : K ⊆ e.source)
    (hU : IsOpen U) (hKU : e '' K ⊆ U) :
    ∃ r > 0, Metric.cthickening r (e '' K) ⊆ U ∧
      IsCompact (e.symm '' Metric.cthickening r (e '' K)) ∧
      e.symm '' Metric.cthickening r (e '' K) ⊆ e.source := by
  have hKimage : IsCompact (e '' K) := hK.image_of_continuousOn (he.mono hKsrc)
  have hKimage_target : e '' K ⊆ e.target := by
    rintro y ⟨x, hxK, rfl⟩
    exact e.map_source (hKsrc hxK)
  obtain ⟨r₁, hr₁, h₁⟩ := hKimage.exists_cthickening_subset_open he_target hKimage_target
  obtain ⟨r₂, hr₂, h₂⟩ := hKimage.exists_cthickening_subset_open hU hKU
  obtain ⟨r₃, hr₃, h₃⟩ := hKimage.exists_isCompact_cthickening
  have hbuf : Metric.cthickening (min (min r₁ r₂) r₃) (e '' K) ⊆ e.target :=
    (Metric.cthickening_mono (min_le_left (min r₁ r₂) r₃) _).trans
      ((Metric.cthickening_mono (min_le_left r₁ r₂) _).trans h₁)
  have hcomp : IsCompact (Metric.cthickening (min (min r₁ r₂) r₃) (e '' K)) :=
    h₃.of_isClosed_subset Metric.isClosed_cthickening
      (Metric.cthickening_mono (min_le_right (min r₁ r₂) r₃) _)
  have hU' : Metric.cthickening (min (min r₁ r₂) r₃) (e '' K) ⊆ U :=
    (Metric.cthickening_mono (min_le_left (min r₁ r₂) r₃) _).trans
      ((Metric.cthickening_mono (min_le_right r₁ r₂) _).trans h₂)
  exact ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, hU',
    isCompact_image_symm_cthickening he_symm hbuf hcomp,
    image_symm_cthickening_subset_source hbuf⟩

end DifferentialGeometry.Topology
