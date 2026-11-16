module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CuspExterior

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.MinimalSurface
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Topology.ThreeManifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
  {cores : PersistentHyperbolicCores F K}

def PersistentCuspExterior.cuspPart (E : PersistentCuspExterior cores)
    (i : Fin cores.count) (t : ℝ) (ht : E.start ≤ t) : Set (postStage F.observation t).Carrier :=
  cores.map i t (E.after_cores.trans ht) ''
    ((E.truncation i).inclusion ''
      ((E.truncation i).core.interior : Set (E.truncation i).core.Carrier))

theorem region_eq_compl_cuspPart (E : PersistentCuspExterior cores) {t : ℝ} (ht : E.start ≤ t) :
    E.region t = (⋃ i, E.cuspPart i t ht)ᶜ := by
  simp only [PersistentCuspExterior.region, dite_eq_left ht]
  rfl

theorem region_eq_univ_of_lt (E : PersistentCuspExterior cores) {t : ℝ} (ht : ¬ E.start ≤ t) :
    E.region t = univ := by
  simp only [PersistentCuspExterior.region, ht, dite_false]

theorem PersistentCuspExterior.truncation_range_subset_domain (E : PersistentCuspExterior cores)
    (i : Fin cores.count) {t : ℝ} (ht : E.start ≤ t) :
    range (E.truncation i).inclusion ⊆ (cores.domain i t : Set (cores.model i).Carrier) :=
  (E.in_ball i t ht).trans (cores.advertised_ball i t (E.after_cores.trans ht))

theorem PersistentHyperbolicCores.isOpenEmbedding_domainMap
    (C : PersistentHyperbolicCores F K) (i : Fin C.count)
    (t : ℝ) (ht : C.start ≤ t) :
    _root_.Topology.IsOpenEmbedding (fun x : C.domain i t => C.map i t ht x) := by
  have he := C.embedding i t ht
  exact DifferentialGeometry.Topology.Manifold.isOpenEmbedding_of_injective_immersion
    (fun x : C.domain i t => C.map i t ht x) he.contMDiff he.isEmbedding.injective
    (fun x => he.isImmersion.mfderiv_injective (by simp) x) rfl

theorem injOn_map_domain (i : Fin cores.count) {t : ℝ} (ht : cores.start ≤ t) :
    InjOn (cores.map i t ht) (cores.domain i t : Set (cores.model i).Carrier) := by
  intro x hx y hy hxy
  have := (cores.embedding i t ht).isEmbedding.injective
    (a₁ := (⟨x, hx⟩ : cores.domain i t)) (a₂ := ⟨y, hy⟩) hxy
  exact congrArg Subtype.val this

theorem isOpen_map_image (i : Fin cores.count) {t : ℝ} (ht : cores.start ≤ t)
    {U : Set (cores.model i).Carrier} (hU : IsOpen U)
    (hUd : U ⊆ (cores.domain i t : Set (cores.model i).Carrier)) :
    IsOpen (cores.map i t ht '' U) :=
  isOpen_image_of_continuousOn_injOn (E := EuclideanSpace ℝ (Fin 3)) hU
    ((cores.smooth i t ht).continuousOn.mono hUd) ((injOn_map_domain i ht).mono hUd)

theorem isOpen_cuspPart (E : PersistentCuspExterior cores) (i : Fin cores.count) {t : ℝ}
    (ht : E.start ≤ t) : IsOpen (E.cuspPart i t ht) :=
  isOpen_map_image i (E.after_cores.trans ht) (E.truncation i).interior_image
    ((image_subset_range _ _).trans (E.truncation_range_subset_domain i ht))

theorem PersistentCuspExterior.isClosed_region (E : PersistentCuspExterior cores) (t : ℝ) :
    IsClosed (E.region t) := by
  by_cases ht : E.start ≤ t
  · rw [region_eq_compl_cuspPart E ht]
    exact (isOpen_iUnion fun i => isOpen_cuspPart E i ht).isClosed_compl
  · rw [region_eq_univ_of_lt E ht]
    exact isClosed_univ

theorem isCompact_map_range_inclusion (E : PersistentCuspExterior cores) (i : Fin cores.count)
    {t : ℝ} (ht : E.start ≤ t) :
    IsCompact (cores.map i t (E.after_cores.trans ht) '' range (E.truncation i).inclusion) :=
  (isCompact_range (E.truncation i).inclusion.continuous).image_of_continuousOn
    ((cores.smooth i t _).continuousOn.mono (E.truncation_range_subset_domain i ht))

theorem continuous_map_comp_inclusion (E : PersistentCuspExterior cores) (i : Fin cores.count)
    {t : ℝ} (ht : E.start ≤ t) :
    Continuous (fun c : (E.truncation i).core.Carrier =>
      cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c)) :=
  ((cores.smooth i t _).continuousOn).comp_continuous (E.truncation i).inclusion.continuous
    (fun c => E.truncation_range_subset_domain i ht ⟨c, rfl⟩)

theorem not_mem_cuspPart_of_boundary (E : PersistentCuspExterior cores) (i : Fin cores.count)
    {t : ℝ} (ht : E.start ≤ t) {c : (E.truncation i).core.Carrier}
    (hc : c ∉ ((E.truncation i).core.interior : Set (E.truncation i).core.Carrier)) :
    cores.map i t (E.after_cores.trans ht) ((E.truncation i).inclusion c) ∉
      ⋃ j, E.cuspPart j t ht := by
  intro hx
  obtain ⟨j, y, ⟨c', hc', rfl⟩, hy⟩ := Set.mem_iUnion.1 hx
  by_cases hji : j = i
  · subst hji
    have h1 := injOn_map_domain j (E.after_cores.trans ht)
      (E.truncation_range_subset_domain j ht ⟨c', rfl⟩)
      (E.truncation_range_subset_domain j ht ⟨c, rfl⟩) hy
    have h2 := (E.truncation j).embedding.isEmbedding.injective h1
    exact hc (h2 ▸ hc')
  · exact Set.disjoint_left.1 (cores.disjoint t (E.after_cores.trans ht) hji)
      ⟨_, E.truncation_range_subset_domain j ht ⟨c', rfl⟩, hy⟩
      ⟨_, E.truncation_range_subset_domain i ht ⟨c, rfl⟩, rfl⟩

theorem frontier_region_eq (E : PersistentCuspExterior cores) {t : ℝ} (ht : E.start ≤ t) :
    frontier (E.region t) = ⋃ i, cores.map i t (E.after_cores.trans ht) ''
      ((E.truncation i).inclusion ''
        ((E.truncation i).core.interior : Set (E.truncation i).core.Carrier)ᶜ) := by
  have hopen : IsOpen (⋃ j, E.cuspPart j t ht) :=
    isOpen_iUnion fun j => isOpen_cuspPart E j ht
  rw [region_eq_compl_cuspPart E ht, frontier_compl, hopen.frontier_eq]
  ext x
  constructor
  · rintro ⟨hcl, hnot⟩
    rw [closure_iUnion_of_finite] at hcl
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hcl
    have hW : closure (E.cuspPart i t ht) ⊆
        cores.map i t (E.after_cores.trans ht) '' range (E.truncation i).inclusion :=
      closure_minimal (image_mono (image_subset_range _ _))
        (isCompact_map_range_inclusion E i ht).isClosed
    obtain ⟨y, ⟨c, rfl⟩, rfl⟩ := hW hi
    refine Set.mem_iUnion.2 ⟨i, _, ⟨c, ?_, rfl⟩, rfl⟩
    intro hc
    exact hnot (Set.mem_iUnion.2 ⟨i, ⟨_, ⟨c, hc, rfl⟩, rfl⟩⟩)
  · intro hx
    obtain ⟨i, y, ⟨c, hc, rfl⟩, rfl⟩ := Set.mem_iUnion.1 hx
    refine ⟨?_, not_mem_cuspPart_of_boundary E i ht hc⟩
    have hdense : Dense ((E.truncation i).core.interior : Set (E.truncation i).core.Carrier) :=
      ModelWithCorners.dense_interior (E.truncation i).core.model
    have himg := image_closure_subset_closure_image (continuous_map_comp_inclusion E i ht)
      ⟨c, hdense c, rfl⟩
    refine closure_mono ?_ himg
    rintro _ ⟨c', hc', rfl⟩
    exact Set.mem_iUnion.2 ⟨i, ⟨_, ⟨c', hc', rfl⟩, rfl⟩⟩

theorem frontier_region_eq_torus (E : PersistentCuspExterior cores) {t : ℝ}
    (ht : E.start ≤ t) :
    frontier (E.region t) = ⋃ i, ⋃ k : Fin (E.truncation i).count,
      range (fun x : Torus =>
        cores.map i t (E.after_cores.trans ht) ((E.truncation i).cuspMap k (x, halfZero))) := by
  rw [frontier_region_eq E ht]
  refine iUnion_congr fun i => ?_
  have hb : ((E.truncation i).core.interior : Set (E.truncation i).core.Carrier)ᶜ =
      (E.truncation i).boundary.image := by
    have h := ((E.truncation i).core.model).compl_interior (M := (E.truncation i).core.Carrier)
    rw [← (E.truncation i).boundary_exhausted, ← h]
    rfl
  rw [hb, DifferentialGeometry.Topology.ThreeManifold.GraphManifold.BoundaryTori.image, image_iUnion, image_iUnion]
  refine iUnion_congr fun k => ?_
  ext y
  constructor
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, by simp only [(E.truncation i).cusp_zero]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, by simp only [(E.truncation i).cusp_zero]⟩

theorem isCompact_frontier_region (E : PersistentCuspExterior cores) {t : ℝ}
    (ht : E.start ≤ t) : IsCompact (frontier (E.region t)) := by
  rw [frontier_region_eq E ht]
  refine isCompact_iUnion fun i => ?_
  rw [← image_comp]
  exact ((((E.truncation i).core.interior).isOpen.isClosed_compl).isCompact).image
    (continuous_map_comp_inclusion E i ht)

theorem range_transported_subset_frontier_region (M : PrescribedCuspMeridian cores) {t : ℝ}
    (ht : M.exterior.start ≤ t) :
    range (M.transported t ht) ⊆ frontier (M.exterior.region t) := by
  rintro _ ⟨x, rfl⟩
  rw [frontier_region_eq M.exterior ht, M.prescribed t ht x,
    ((M.exterior.truncation M.model)).cusp_zero]
  refine Set.mem_iUnion.2 ⟨M.model, _, ⟨_, ?_, rfl⟩, rfl⟩
  intro hc
  exact ((M.exterior.truncation M.model).core.model.isInteriorPoint_iff_not_isBoundaryPoint _).1
    hc ((M.exterior.truncation M.model).boundary.boundary_zero M.port _)

theorem range_transported_subset_region (M : PrescribedCuspMeridian cores) {t : ℝ}
    (ht : M.exterior.start ≤ t) : range (M.transported t ht) ⊆ M.exterior.region t :=
  (range_transported_subset_frontier_region M ht).trans
    (M.exterior.isClosed_region t).frontier_subset

end DifferentialGeometry.RicciFlow.LongTime
