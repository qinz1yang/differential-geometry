module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OpenCoreEnd
public import DifferentialGeometry.Analysis.Calculus.OpenCoreStretch
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OpenCoreGeometry
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.OpenCoreMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeamImage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTorusFamilyComponent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Parameters
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutAlongTori

@[expose] public section

section

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : FiniteVolumeHyperbolicModel.{u}} {T : HyperbolicTruncation H}
  {i : Fin T.count} (E : CuspEndChart T i)

def compressPair (q : Torus × ℝ) : Torus × ℝ :=
  (q.1, compressHeight E.radius_pos q.2)

theorem compressPair_source {q : Torus × ℝ} (hq : q ∈ E.chart.source) :
    compressPair E q ∈ E.chart.source := by
  rw [E.source_eq] at hq ⊢
  exact ⟨trivial, (compressHeight_lower E.radius_pos q.2).mpr hq.2⟩

theorem compressPair_injective : Injective (compressPair E) := by
  intro p q hpq
  apply Prod.ext
  · have h := congrArg (fun z : Torus × ℝ => z.1) hpq
    exact h
  · exact compressHeight_injective E.radius_pos (congrArg Prod.snd hpq)

theorem compressPair_local :
    IsLocalDiffeomorph signedCollarModel signedCollarModel ∞ (compressPair E) :=
  (Diffeomorph.refl torusModel Torus ∞).isLocalDiffeomorph.prodMap
    (compressHeight_local E.radius_pos)

def endCompression (x : H.Carrier) : H.Carrier :=
  open Classical in
  if x ∈ E.chart.target then E.chart (compressPair E (E.chart.symm x)) else x

theorem endCompression_eq_chart_compressPair_of_mem_chart_target {x : H.Carrier} (hx : x ∈ E.chart.target) :
    endCompression E x = E.chart (compressPair E (E.chart.symm x)) := by
  classical
  exact ite_eq_left hx

theorem endCompression_off {x : H.Carrier} (hx : x ∉ E.chart.target) :
    endCompression E x = x := by
  classical
  exact ite_eq_right hx

theorem endCompression_target {x : H.Carrier} (hx : x ∈ E.chart.target) :
    endCompression E x ∈ E.chart.target := by
  rw [endCompression_eq_chart_compressPair_of_mem_chart_target E hx]
  exact E.chart.map_source (compressPair_source E (E.chart.map_target hx))

theorem endCompression_core {x : H.Carrier} (hx : x ∈ E.chart.target) :
    endCompression E x ∈ T.inclusion '' (T.core.interior : Set T.core.Carrier) := by
  rw [endCompression_eq_chart_compressPair_of_mem_chart_target E hx]
  exact (E.in_core _ (compressPair_source E (E.chart.map_target hx))).mpr
    (compressHeight_lt_zero E.radius_pos _)

theorem endCompression_fixed {x : H.Carrier} (hx : x ∉ E.support) :
    endCompression E x = x := by
  by_cases hxt : x ∈ E.chart.target
  · have hs := E.chart.map_target hxt
    have hheight : (E.chart.symm x).2 < -(3 * E.radius / 4) := by
      by_contra h
      exact hx (E.large_heights ⟨E.chart.symm x, ⟨trivial, le_of_not_gt h⟩,
        E.chart.right_inv' hxt⟩)
    rw [endCompression_eq_chart_compressPair_of_mem_chart_target E hxt]
    have hc : compressPair E (E.chart.symm x) = E.chart.symm x := by
      refine Prod.ext rfl ?_
      exact compressHeight_fixed E.radius_pos (by linarith [E.radius_pos])
    rw [hc]
    exact E.chart.right_inv' hxt
  · exact endCompression_off E hxt

theorem endCompression_local :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (endCompression E) := by
  intro x
  by_cases hx : x ∈ E.chart.target
  · have hc := (E.chart.symm.isLocalDiffeomorphAt (𝓡 3) signedCollarModel ∞ hx).comp
      signedCollarModel (Torus × ℝ) (compressPair_local E (E.chart.symm x))
    have hf := hc.comp (𝓡 3) H.Carrier
      (E.chart.isLocalDiffeomorphAt signedCollarModel (𝓡 3) ∞
        (compressPair_source E (E.chart.map_target hx)))
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq _ hf
    filter_upwards [E.chart.open_target.mem_nhds hx] with y hy
    exact endCompression_eq_chart_compressPair_of_mem_chart_target E hy
  · have hxK : x ∉ E.support := fun h => hx (E.support_subset h)
    apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq _
      ((Diffeomorph.refl (𝓡 3) H.Carrier ∞).isLocalDiffeomorph x)
    filter_upwards [E.support_closed.isOpen_compl.mem_nhds hxK] with y hy
    exact endCompression_fixed E hy

theorem endCompression_injective : InjOn (endCompression E) E.chart.target := by
  intro x hx y hy hxy
  rw [endCompression_eq_chart_compressPair_of_mem_chart_target E hx, endCompression_eq_chart_compressPair_of_mem_chart_target E hy] at hxy
  have he := E.chart.toPartialEquiv.injOn
    (compressPair_source E (E.chart.map_target hx))
    (compressPair_source E (E.chart.map_target hy)) hxy
  have hq := compressPair_injective E he
  exact (E.chart.right_inv' hx).symm.trans ((congrArg E.chart hq).trans (E.chart.right_inv' hy))

theorem endCompression_surjective_core {y : H.Carrier} (hy : y ∈ E.chart.target)
    (hyc : y ∈ T.inclusion '' (T.core.interior : Set T.core.Carrier)) :
    ∃ x ∈ E.chart.target, endCompression E x = y := by
  let q := E.chart.symm y
  have hqs : q ∈ E.chart.source := E.chart.map_target hy
  have hqneg : q.2 < 0 := (E.in_core q hqs).mp ((E.chart.right_inv' hy).symm ▸ hyc)
  have hqlower : -E.radius < q.2 := by rw [E.source_eq] at hqs; exact hqs.2
  obtain ⟨s, hs, hcs⟩ := compressHeight_surjective_negative E.radius_pos hqneg hqlower
  have hps : (q.1, s) ∈ E.chart.source := by rw [E.source_eq]; exact ⟨trivial, hs⟩
  refine ⟨E.chart (q.1, s), E.chart.map_source hps, ?_⟩
  rw [endCompression_eq_chart_compressPair_of_mem_chart_target E (E.chart.map_source hps)]
  have hleft : E.chart.symm (E.chart (q.1, s)) = (q.1, s) := E.chart.left_inv' hps
  rw [hleft]
  have hpq : compressPair E (q.1, s) = q := Prod.ext rfl hcs
  rw [hpq]
  exact E.chart.right_inv' hy

theorem cusp_range_subset_chart : range (T.cuspMap i) ⊆ E.chart.target := by
  rintro _ ⟨q, rfl⟩
  have hs : (q.1, q.2.val 0) ∈ E.chart.source := by
    rw [E.source_eq]
    exact ⟨trivial, (neg_lt_zero.mpr E.radius_pos).trans_le q.2.property⟩
  have he : E.chart (q.1, q.2.val 0) = T.cuspMap i q := by
    rw [E.on_cusp _ q.2.property]
    congr 1
    refine Prod.ext rfl ?_
    apply Subtype.ext
    ext j
    rw [Subsingleton.elim j 0]
    exact max_eq_left q.2.property
  exact he ▸ E.chart.map_source hs

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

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
end
end

section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : FiniteVolumeHyperbolicModel.{u}}

def pieceInteriorTopDiffeo (C : CompactCarrier.{u}) :
    Diffeomorph C.model C.model (C.pieceInterior ⊤) C.interior ∞ where
  toFun x := ⟨x.val, x.property.2⟩
  invFun x := ⟨x.val, trivial, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff C.interior _).mp contMDiff_subtype_val
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (C.pieceInterior ⊤) _).mp contMDiff_subtype_val

def truncationInteriorDiffeo (T : HyperbolicTruncation H) :
    letI := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
    Diffeomorph (𝓡 3) (𝓡 3) (T.core.pieceInterior ⊤) H.Carrier ∞ := by
  let := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
  let := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
  exact ((Manifold.interiorAtlasDiffeomorph T.core.model ∞
    (M := T.core.pieceInterior ⊤)).symm.trans (pieceInteriorTopDiffeo T.core)).trans
      (openCoreDiffeo T)

def truncationInteriorMetric (T : HyperbolicTruncation H) :
    letI := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
    SmoothRiemannianMetric (𝓡 3) (T.core.pieceInterior ⊤) := by
  let := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
  let := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
  exact Diffeomorph.pullbackMetricCross H.metric (truncationInteriorDiffeo T)

theorem truncationInteriorMetric_properties (T : HyperbolicTruncation H) :
    letI := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
    letI := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
    let g := truncationInteriorMetric T
    hasConstantSectionalCurvature g (-(1 / 4 : ℝ)) ∧ RiemannianMetricComplete g ∧
      Integral.Measure.riemannianVolumeMeasure (𝓡 3) (T.core.pieceInterior ⊤) g univ =
        Integral.Measure.riemannianVolumeMeasure (𝓡 3) H.Carrier H.metric univ ∧
      Integral.Measure.riemannianVolumeMeasure (𝓡 3) (T.core.pieceInterior ⊤) g univ < ⊤ := by
  let := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
  let := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
  exact hyperbolicMetric_pullback H (truncationInteriorDiffeo T)

def truncationInteriorGeometry (T : HyperbolicTruncation H) :
    T.core.InteriorGeometry ⊤ := by
  let := Manifold.interiorChartedSpace T.core.model ∞ (M := T.core.pieceInterior ⊤)
  let := Manifold.interiorIsManifold T.core.model ∞ (M := T.core.pieceInterior ⊤)
  exact hyperbolicGeometricStructure (truncationInteriorMetric T)
    (truncationInteriorMetric_properties T).1
    (truncationInteriorMetric_properties T).2.1
    (truncationInteriorMetric_properties T).2.2.2

theorem hyperbolicInteriorGeometry_of_truncation (T : HyperbolicTruncation H) :
    ∃ geometry : T.core.InteriorGeometry ⊤, isHyperbolicInteriorGeometry geometry :=
  ⟨truncationInteriorGeometry T, rfl⟩

theorem hyperbolicAlternative_of_truncation (T : HyperbolicTruncation H)
    {P : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3}
    (D : DifferentialGeometry.Topology.TorusDecomposition P)
    (metric : ∀ i, SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (thin : Fin D.components.count → Prop) (K : ℕ) (w : ℝ)
    (i : Fin D.components.count) (hnot : ¬ thin i)
    (e : Diffeomorph D.carrier.model T.core.model
      (D.carrier.pieceInterior (D.components.piece i)) T.core.interior ∞) :
    Nonempty (HyperbolicOrThin D metric thin K w i) :=
  hyperbolicAlternative_of_diffeomorph H D metric thin K w i hnot
    (e.trans (openCoreDiffeo T))

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Geometry.Hyperbolic Set
open DifferentialGeometry.Topology DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Pieces
variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem sliceDecomp {K : ℕ} {cores : PersistentHyperbolicCores F K} {t : ℝ}
    (D : TruncatedCutData cores t) (ht : cores.start ≤ t) (Q : OrientedThreeStage.{u})
    (h : postStage F.observation t = Q) :
    ∃ (G : ∀ C : ConnectedComponents Q.Carrier,
        TorusDecomposition (Q.toClosedOrientedManifold.component C))
      (port : (Σ C, Fin (G C).boundary.count) ≃ Σ i : Fin cores.count, Fin (D.truncation i).count),
      ∀ C (b : Fin (G C).boundary.count) (x : Torus),
        cast (congrArg (fun Q : OrientedThreeStage.{u} => Q.Carrier) h)
          (cores.map (port ⟨C, b⟩).1 t ht
            ((D.truncation (port ⟨C, b⟩).1).cuspMap (port ⟨C, b⟩).2 (x, halfZero))) =
          ((G C).reconstructionAtlas.torusInPrime (G C).reconstruction b x).val := by
  subst h
  obtain ⟨G, port, hG⟩ := sliceTorusDecomposition D ht
  exact ⟨G, port, fun C b x => (cast_eq _ _).trans (hG C b x).symm⟩


def trunc {K : ℕ} (B : BufferedPersistentCores F K)
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j) (j : ℕ) (i : Fin B.count) : HyperbolicTruncation (B.model i) :=
  truncationAtLevel (base i) (two_le j)

end Pieces

theorem exists_decomposition {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {K : ℕ}
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j)
    (slices : ℕ → RegularSlice F.observation) (first : ℕ)
    (hfirst : ∀ j, first ≤ j → B.start ≤ (slices j).time)
    (hball : ∀ j, first ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹)) :
    ∃ dec : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
        TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C),
      ∃ port : ∀ j, first ≤ j →
        (Σ C : ConnectedComponents (slices j).stage.Carrier, Fin (dec j C).boundary.count) ≃
          Σ i : Fin B.toCores.count, Fin (trunc B base level two_le j i).count,
      ∀ j (hj : first ≤ j) C (b : Fin (dec j C).boundary.count) (x : Torus),
        sliceCast (slices j)
          (B.toCores.map (port j hj ⟨C, b⟩).1 (slices j).time (hfirst j hj)
            ((trunc B base level two_le j (port j hj ⟨C, b⟩).1).cuspMap
              (port j hj ⟨C, b⟩).2 (x, halfZero))) =
          ((dec j C).reconstructionAtlas.torusInPrime (dec j C).reconstruction b x).val := by
  have key : ∀ j, ∃ G : ∀ C : ConnectedComponents (slices j).stage.Carrier,
      TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C),
      ∀ hj : first ≤ j, ∃ port : (Σ C : ConnectedComponents (slices j).stage.Carrier,
          Fin (G C).boundary.count) ≃
          Σ i : Fin B.toCores.count, Fin (trunc B base level two_le j i).count,
        ∀ C (b : Fin (G C).boundary.count) (x : Torus),
          sliceCast (slices j)
            (B.toCores.map (port ⟨C, b⟩).1 (slices j).time (hfirst j hj)
              ((trunc B base level two_le j (port ⟨C, b⟩).1).cuspMap
                (port ⟨C, b⟩).2 (x, halfZero))) =
            ((G C).reconstructionAtlas.torusInPrime (G C).reconstruction b x).val := by
    intro j
    by_cases hj : first ≤ j
    · let D : TruncatedCutData B.toCores (slices j).time :=
        TruncatedCutData.ofBuffered B (hfirst j hj) base (level j) (two_le j)
          (hball j hj)
      obtain ⟨G, port, hG⟩ := sliceDecomp D (hfirst j hj) (slices j).stage
        (postStage_eq_sliceStage (slices j))
      exact ⟨G, fun _ => ⟨port, hG⟩⟩
    · choose G _ using fun C : ConnectedComponents (slices j).stage.Carrier =>
        cutAlongTori ((slices j).stage.toClosedOrientedManifold.component C)
          (CollaredTorusFamily.empty _)
      exact ⟨G, fun h => absurd h hj⟩
  choose dec hdec using key
  exact ⟨dec, fun j hj => (hdec j hj).choose, fun j hj => (hdec j hj).choose_spec⟩

theorem exists_late_cut_family {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ) (hK : lateDerivativeOrder ≤ K) (δ : ℝ → ℝ)
    (hadm : hasAnalyticAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (slices : ℕ → RegularSlice F.observation)
    (htimes : ∀ j : ℕ, (j : ℝ) < (slices j).time)
    (hnonempty : ∀ j : ℕ, Nonempty (slices j).stage.Carrier)
    (B : BufferedPersistentCores F (K + 4))
    (base : ∀ i : Fin B.count, HyperbolicTruncation (B.model i)) (level : ℕ → ℝ)
    (two_le : ∀ j, 2 ≤ level j)
    (hball : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i (q : Fin (base i).count) (p : CuspHalfSpace),
      p.2.val 0 ≤ level j + 200 →
        (base i).cuspMap q p ∈ riemannianBallOf (B.model i).metric (B.model i).basepoint
          (2 * (B.accuracy (slices j).time)⁻¹))
    (hcore : ∀ j, ⌈B.start⌉₊ ≤ j → ∀ i : Fin B.count,
      Set.range (trunc B base level two_le j i).inclusion ⊆
        riemannianBallOf (B.model i).metric (B.model i).basepoint
          (B.accuracy (slices j).time)⁻¹)
    (hmetric : ∀ j (C : ConnectedComponents (slices j).stage.Carrier)
      (D : TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C)),
      ∃ met : ∀ i : Fin D.components.count,
          SmoothRiemannianMetric (D.component i).model (D.component i).Carrier,
        ∀ i, isInducedCutMetric ((slices j).componentMetric C) D i (met i))
    (hthin : ∀ (dec : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
          TorusDecomposition ((slices j).stage.toClosedOrientedManifold.component C))
      (met : ∀ j C (i : Fin (dec j C).components.count),
          SmoothRiemannianMetric ((dec j C).component i).model ((dec j C).component i).Carrier),
      (∀ j C i, isInducedCutMetric ((slices j).componentMetric C) (dec j C) i (met j C i)) →
      ∃ thin : ∀ j (C : ConnectedComponents (slices j).stage.Carrier),
          Fin (dec j C).components.count → Prop,
        (∀ j, ⌈B.start⌉₊ ≤ j → ∀ C i, thin j C i → ∀ p, curvatureRadius (met j C i) p ≠ ⊤) ∧
        ∀ w : ℝ, 0 < w → w < Geometry.Riemannian.euclideanThreeUnitBallVolume →
          ∃ N : ℕ, ∀ j, N ≤ j → ∀ C (i : Fin (dec j C).components.count),
            (thin j C i ∧ hasThinVolumeGeometry ((dec j C).component i) (met j C i) K w) ∨
            (¬ thin j C i ∧
              ((∃ c : Fin B.count, Nonempty (Diffeomorph (dec j C).carrier.model
                  (trunc B base level two_le j c).core.model
                  ((dec j C).carrier.pieceInterior ((dec j C).components.piece i))
                  (trunc B base level two_le j c).core.interior ∞)) ∨
                (((dec j C).component i).model.boundary ((dec j C).component i).Carrier = ∅ ∧
                  DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow
                    (met j C i) 0)))) :
    Nonempty (LateCutFamily F K slices) := by
  classical
  have hK_keep := hK
  have hAdm_keep := hadm
  have hDec_keep := hdec
  have hNonempty_keep := hnonempty
  set first : ℕ := ⌈B.start⌉₊ with hfirst_def
  have hfirst : ∀ j, first ≤ j → B.start ≤ (slices j).time := fun j hj =>
    ((Nat.le_ceil B.start).trans (by exact_mod_cast hj)).trans (htimes j).le
  obtain ⟨dec, port, hport⟩ := exists_decomposition B base level two_le slices first hfirst
    (fun j hj => hball j hj)
  choose met hind using fun j C => hmetric j C (dec j C)
  obtain ⟨thin0, hfin, halt⟩ := hthin dec met hind
  refine ⟨{
    cores := B.toCores
    decomposition := dec
    metric := met
    induced := hind
    thin := fun j C i => first ≤ j ∧ thin0 j C i
    first := first
    time_late := hfirst
    truncation := fun j i => trunc B base level two_le j i
    port := port
    core_in_ball := hcore
    seam_image := ?_
    finite_scales := fun j C i hi => hfin j hi.1 C i hi.2
    alternatives := ?_ }⟩
  · exact seamImageFamily_of_pointwise slices B.toCores dec first hfirst
      (fun j i => trunc B base level two_le j i) port (fun _ _ _ _ => Equiv.refl Torus)
      (fun j hj C b x => hport j hj C b x)
  · intro w hw hwc
    obtain ⟨N0, hN0⟩ := halt w hw hwc
    refine ⟨max N0 first, fun j hj C => ?_⟩
    have hj0 : N0 ≤ j := (le_max_left _ _).trans hj
    have hj1 : first ≤ j := (le_max_right _ _).trans hj
    have hi : ∀ i : Fin (dec j C).components.count, Nonempty (HyperbolicOrThin (dec j C) (met j C)
        (fun i => first ≤ j ∧ thin0 j C i) K w i) := by
      intro i
      rcases hN0 j hj0 C i with ⟨hth, hgeo⟩ | ⟨hnot, ⟨c, ⟨e⟩⟩ | ⟨hclosed, hcurv⟩⟩
      · exact ⟨.thin ⟨hj1, hth⟩ hgeo⟩
      · exact hyperbolicAlternative_of_truncation (trunc B base level two_le j c)
          (dec j C) (met j C) (fun i => first ≤ j ∧ thin0 j C i) K w i
          (fun h => hnot h.2) e
      · exact ⟨.nonnegative (fun h => hnot h.2) hclosed hcurv⟩
    exact ⟨fun i => Classical.choice (hi i)⟩

end DifferentialGeometry.RicciFlow.LongTime
