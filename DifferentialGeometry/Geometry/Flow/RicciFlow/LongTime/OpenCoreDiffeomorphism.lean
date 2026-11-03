module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OpenCoreCompression
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : FiniteVolumeHyperbolicModel.{u}} {T : HyperbolicTruncation H}
  (E : ∀ i : Fin T.count, CuspEndChart T i)

theorem endChart_unique {i j : Fin T.count} {x : H.Carrier}
    (hi : x ∈ (E i).chart.target) (hj : x ∈ (E j).chart.target) : i = j := by
  by_contra hij
  exact Set.disjoint_left.mp (endNeighborhood_disjoint T hij)
    ((E i).end_subset hi) ((E j).end_subset hj)

def globalCompression (x : H.Carrier) : H.Carrier :=
  open Classical in
  if h : ∃ i, x ∈ (E i).chart.target then endCompression (E (Classical.choose h)) x else x

theorem globalCompression_eq_endCompression_of_mem_chart_target {i : Fin T.count} {x : H.Carrier}
    (hx : x ∈ (E i).chart.target) :
    globalCompression E x = endCompression (E i) x := by
  classical
  have h : ∃ j, x ∈ (E j).chart.target := ⟨i, hx⟩
  rw [globalCompression, dite_eq_left h]
  rw [endChart_unique E (Classical.choose_spec h) hx]

theorem globalCompression_off {x : H.Carrier}
    (hx : ∀ i, x ∉ (E i).chart.target) : globalCompression E x = x := by
  classical
  exact dite_eq_right (by rintro ⟨i, hi⟩; exact hx i hi)

theorem globalCompression_fixed {x : H.Carrier}
    (hx : x ∉ ⋃ i, (E i).support) : globalCompression E x = x := by
  by_cases h : ∃ i, x ∈ (E i).chart.target
  · obtain ⟨i, hi⟩ := h
    rw [globalCompression_eq_endCompression_of_mem_chart_target E hi]
    exact endCompression_fixed (E i) (fun h => hx (mem_iUnion.mpr ⟨i, h⟩))
  · exact globalCompression_off E (fun i hi => h ⟨i, hi⟩)

theorem globalCompression_local :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (globalCompression E) := by
  intro x
  by_cases hx : ∃ i, x ∈ (E i).chart.target
  · obtain ⟨i, hi⟩ := hx
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq _ (endCompression_local (E i) x)
    filter_upwards [(E i).chart.open_target.mem_nhds hi] with y hy
    exact globalCompression_eq_endCompression_of_mem_chart_target E hy
  · have hK : IsClosed (⋃ i, (E i).support) := isClosed_iUnion_of_finite (fun i => (E i).support_closed)
    have hxK : x ∉ ⋃ i, (E i).support := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hx ⟨i, (E i).support_subset hi⟩
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq _
      ((Diffeomorph.refl (𝓡 3) H.Carrier ∞).isLocalDiffeomorph x)
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact globalCompression_fixed E hy

theorem globalCompression_mem_target (i : Fin T.count) (x : H.Carrier) :
    globalCompression E x ∈ (E i).chart.target ↔ x ∈ (E i).chart.target := by
  by_cases hx : ∃ j, x ∈ (E j).chart.target
  · obtain ⟨j, hj⟩ := hx
    rw [globalCompression_eq_endCompression_of_mem_chart_target E hj]
    constructor
    · intro hi
      have hij := endChart_unique E hi (endCompression_target (E j) hj)
      exact hij.symm ▸ hj
    · intro hi
      have hij := endChart_unique E hi hj
      subst j
      exact endCompression_target (E i) hi
  · rw [globalCompression_off E (fun j hj => hx ⟨j, hj⟩)]

theorem globalCompression_injective : Injective (globalCompression E) := by
  intro x y hxy
  by_cases hx : ∃ i, x ∈ (E i).chart.target
  · obtain ⟨i, hi⟩ := hx
    have hy : y ∈ (E i).chart.target :=
      (globalCompression_mem_target E i y).mp
        (hxy ▸ (globalCompression_mem_target E i x).mpr hi)
    rw [globalCompression_eq_endCompression_of_mem_chart_target E hi, globalCompression_eq_endCompression_of_mem_chart_target E hy] at hxy
    exact endCompression_injective (E i) hi hy hxy
  · have hy : ∀ i, y ∉ (E i).chart.target := by
      intro i hi
      exact hx ⟨i, (globalCompression_mem_target E i x).mp
        (hxy.symm ▸ (globalCompression_mem_target E i y).mpr hi)⟩
    rwa [globalCompression_off E (fun i hi => hx ⟨i, hi⟩),
      globalCompression_off E hy] at hxy

theorem globalCompression_core (x : H.Carrier) :
    globalCompression E x ∈ T.inclusion '' (T.core.interior : Set T.core.Carrier) := by
  by_cases hx : ∃ i, x ∈ (E i).chart.target
  · obtain ⟨i, hi⟩ := hx
    rw [globalCompression_eq_endCompression_of_mem_chart_target E hi]
    exact endCompression_core (E i) hi
  · rw [globalCompression_off E (fun i hi => hx ⟨i, hi⟩), mem_openCoreImage_iff]
    intro i hi
    exact hx ⟨i, cusp_range_subset_chart (E i) hi⟩

theorem globalCompression_surjective_core {y : H.Carrier}
    (hy : y ∈ T.inclusion '' (T.core.interior : Set T.core.Carrier)) :
    ∃ x, globalCompression E x = y := by
  by_cases hyt : ∃ i, y ∈ (E i).chart.target
  · obtain ⟨i, hi⟩ := hyt
    obtain ⟨x, hx, hxy⟩ := endCompression_surjective_core (E i) hi hy
    exact ⟨x, (globalCompression_eq_endCompression_of_mem_chart_target E hx).trans hxy⟩
  · exact ⟨y, globalCompression_off E (fun i hi => hyt ⟨i, hi⟩)⟩

def openCoreImage (T : HyperbolicTruncation H) : TopologicalSpace.Opens H.Carrier :=
  ⟨T.inclusion '' (T.core.interior : Set T.core.Carrier), T.interior_image⟩

def compressionDiffeo : Diffeomorph (𝓡 3) (𝓡 3) H.Carrier (openCoreImage T) ∞ := by
  let f : H.Carrier → openCoreImage T := fun x => ⟨globalCompression E x,
    globalCompression_core E x⟩
  have hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun x =>
    DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
      (globalCompression_core E) (globalCompression_local E x)
  exact hf.diffeomorphOfBijective ⟨fun _ _ h => globalCompression_injective E
    (congrArg Subtype.val h), fun y => by
      obtain ⟨x, hx⟩ := globalCompression_surjective_core E y.property
      exact ⟨x, Subtype.ext hx⟩⟩

def coreInclusionDiffeo (T : HyperbolicTruncation H) :
    Diffeomorph T.core.model (𝓡 3) T.core.interior (openCoreImage T) ∞ := by
  let f : T.core.interior → H.Carrier := fun x => T.inclusion x.val
  have hfl : IsLocalDiffeomorph T.core.model (𝓡 3) ∞ f := by
    intro x
    have hi := isLocalDiffeomorphAt_of_isInteriorPoint_of_isImmersion
      T.embedding.isImmersion x.property (by rfl)
    exact (DifferentialGeometry.isLocalDiffeomorph_subtype_val T.core.interior x).comp
      (𝓡 3) H.Carrier hi
  have himage (x : T.core.interior) : f x ∈ openCoreImage T := ⟨x.val, x.property, rfl⟩
  have hf : IsLocalDiffeomorph T.core.model (𝓡 3) ∞
      (fun x => (⟨f x, himage x⟩ : openCoreImage T)) := fun x =>
    DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict himage (hfl x)
  exact hf.diffeomorphOfBijective ⟨fun x y h =>
    Subtype.ext (T.embedding.isEmbedding.injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx, heq⟩ := y.property
      exact ⟨⟨x, hx⟩, Subtype.ext heq⟩⟩

def openCoreDiffeo (T : HyperbolicTruncation H) :
    Diffeomorph T.core.model (𝓡 3) T.core.interior H.Carrier ∞ :=
  (coreInclusionDiffeo T).trans (compressionDiffeo (cuspEndChart T)).symm

theorem openCoreDiffeo_eq_inclusion (T : HyperbolicTruncation H)
    (x : T.core.interior)
    (hx : ∀ i, T.inclusion x.val ∉ (cuspEndChart T i).chart.target) :
    openCoreDiffeo T x = T.inclusion x.val := by
  let C := compressionDiffeo (cuspEndChart T)
  apply C.injective
  change C (C.symm (coreInclusionDiffeo T x)) = C (T.inclusion x.val)
  rw [C.apply_symm_apply]
  apply Subtype.ext
  exact (globalCompression_off (cuspEndChart T) hx).symm

theorem openCoreDiffeo_eq_inclusion_of_count_zero (T : HyperbolicTruncation H)
    (hT : T.count = 0) (x : T.core.interior) :
    openCoreDiffeo T x = T.inclusion x.val := by
  apply openCoreDiffeo_eq_inclusion T x
  intro i
  exact (Nat.not_lt_zero i.val (hT ▸ i.isLt)).elim

end DifferentialGeometry.RicciFlow.LongTime
