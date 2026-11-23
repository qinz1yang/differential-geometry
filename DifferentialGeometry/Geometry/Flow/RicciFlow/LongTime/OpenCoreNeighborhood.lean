module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.OpenCoreCollar
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.CollarInterior
public import DifferentialGeometry.Topology.Manifold.HalfLine
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicClosedRange
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.CuspBoundarySeparation
public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollarRestriction

@[expose] public section

open DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Geometry.Hyperbolic.HyperbolicTruncation

set_option autoImplicit false

noncomputable section

open Set Function Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

def endNeighborhood (i : Fin T.count) : Set H.Carrier :=
  (range fun z : boundaryBicollarCoordinateDomain => boundaryBicollarCoordinate T i z.val) ∪ cuspW T i

theorem endNeighborhood_open (i : Fin T.count) :
    IsOpen (endNeighborhood T i) := by
  apply IsOpen.union _ (isOpen_cuspW T i)
  have h := Topology.isOpen_image_interior_of_finrank_three (N := H.Carrier) signedCollarModel
    (by simp [Module.finrank_prod]) (continuous_boundaryBicollarCoordinate T i) (injective_boundaryBicollarCoordinate T i)
  simpa only [ModelWithCorners.interior_eq_univ, image_univ] using h

theorem cusp_subset_endNeighborhood (i : Fin T.count) :
    range (T.cuspMap i) ⊆ endNeighborhood T i := by
  rintro _ ⟨q, rfl⟩
  rcases q.2.property.eq_or_lt with hzero | hpos
  · have hq := _root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation.eq_halfZero_of_coord hzero.symm
    left
    refine ⟨⟨(q.1, 0), by constructor <;> norm_num⟩, ?_⟩
    exact (boundaryBicollarCoordinate_zero T i q.1).trans
      (congrArg (T.cuspMap i) (Prod.ext rfl hq.symm))
  · exact Or.inr ⟨q, hpos, rfl⟩

theorem endNeighborhood_subset (i : Fin T.count) :
    endNeighborhood T i ⊆
      T.inclusion '' ((T.boundary.collar i).target ∩ T.core.interior) ∪ range (T.cuspMap i) := by
  rintro p (⟨z, rfl⟩ | hp)
  · by_cases hz : 0 ≤ z.val.2
    · right
      change boundaryBicollarCoordinate T i z.val ∈ range (T.cuspMap i)
      rw [boundaryBicollarCoordinate_of_nonneg T i hz]
      exact ⟨_, rfl⟩
    · left
      have hneg : z.val.2 < 0 := not_le.mp hz
      have hheight : (halfSpaceOneLift (-z.val.2)).val 0 < 1 := by
        rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith)]
        linarith [z.property.1]
      refine ⟨T.boundary.collar i (z.val.1, halfSpaceOneLift (-z.val.2)), ⟨?_, ?_⟩,
        (boundaryBicollarCoordinate_of_neg T i hneg).symm⟩
      · apply (T.boundary.collar i).map_source
        rw [T.boundary.source_eq]
        exact hheight
      · exact collar_interior T i hheight (halfSpaceOneLift_coord_pos (by linarith))
  · exact Or.inr (image_subset_range _ _ hp)

theorem endNeighborhood_disjoint :
    Pairwise (fun i j => Disjoint (endNeighborhood T i) (endNeighborhood T j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro p hi hj
  rcases endNeighborhood_subset T i hi with ⟨x, hx, rfl⟩ | hi
  · rcases endNeighborhood_subset T j hj with ⟨y, hy, heq⟩ | hj
    · have hxy : y = x := T.embedding.isEmbedding.injective heq
      subst y
      exact Set.disjoint_left.mp (T.boundary.disjoint hij) hx.1 hy.1
    · exact inclusion_not_mem_range_of_interior T j hx.2 hj
  · rcases endNeighborhood_subset T j hj with ⟨y, hy, rfl⟩ | hj
    · exact inclusion_not_mem_range_of_interior T i hy.2 hi
    · exact Set.disjoint_left.mp (T.cusp_disjoint hij) hi hj

theorem mem_openCoreImage_iff (p : H.Carrier) :
    p ∈ T.inclusion '' (T.core.interior : Set T.core.Carrier) ↔
      ∀ i, p ∉ range (T.cuspMap i) := by
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    exact inclusion_not_mem_range_of_interior T i hx
  · intro hp
    have hex : p ∈ range T.inclusion ∪ ⋃ i, range (T.cuspMap i) := by
      rw [T.exhausts]
      trivial
    rcases hex with ⟨x, rfl⟩ | hex
    · refine ⟨x, ?_, rfl⟩
      by_contra hx
      have hb := (T.core.model.isInteriorPoint_or_isBoundaryPoint x).resolve_left hx
      have hb' : x ∈ T.boundary.image := by rwa [← T.boundary_exhausted]
      obtain ⟨i, t, ht⟩ := mem_iUnion.mp hb'
      exact hp i ⟨(t, halfZero), (T.cusp_zero i t).trans (congrArg T.inclusion ht)⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hex
      exact (hp i hi).elim

theorem exists_core_cusp_bicollar (i : Fin T.count) :
    ∃ d : SmoothTwoSidedCollar torusModel (𝓡 3)
        (fun x => T.cuspMap i (x, halfZero)),
      (∀ p (_hp : 0 ≤ p.2.val),
        d.toFun p = T.cuspMap i (p.1, halfSpaceOneLift p.2.val)) ∧
      (∀ p, p.2.val < 0 →
        d.toFun p ∈ T.inclusion '' (T.core.interior : Set T.core.Carrier)) ∧
      (d.neighborhood : Set H.Carrier) ⊆ endNeighborhood T i := by
  obtain ⟨d, _, hd⟩ := exists_cusp_bicollar T i
  let tail : Set H.Carrier := T.cuspMap i '' {q | d.radius / 2 ≤ q.2.val 0}
  have htail : IsClosed tail :=
    isClosed_cuspTail T (isClosed_range_cuspMap T) i (d.radius / 2)
  have hzero : ∀ x, T.cuspMap i (x, halfZero) ∈ endNeighborhood T i ∩ tailᶜ := by
    intro x
    refine ⟨cusp_subset_endNeighborhood T i ⟨_, rfl⟩, ?_⟩
    rintro ⟨q, hq, heq⟩
    have h := (T.cuspEmbedding i).isEmbedding.injective heq
    rw [h] at hq
    change d.radius / 2 ≤ 0 at hq
    linarith [d.radius_pos]
  obtain ⟨r, hr, hrd, hsmall⟩ := SmoothTwoSidedCollar.exists_radius_restrictRadius_neighborhood_subset d
    ((endNeighborhood_open T i).inter htail.isOpen_compl) hzero
  let c := d.restrictRadius r hr hrd
  have hinside (p : Torus × symmetricOpenInterval c.radius) :
      c.toFun p ∈ endNeighborhood T i ∩ tailᶜ :=
    hsmall (c.toDiffeomorph p).property
  have hpos (p : Torus × symmetricOpenInterval c.radius) (hp : 0 ≤ p.2.val) :
      c.toFun p = T.cuspMap i (p.1, halfSpaceOneLift p.2.val) :=
    hd (p.1, ⟨p.2.val, (Ioo_subset_Ioo (neg_le_neg hrd) hrd) p.2.property⟩) hp
  refine ⟨c, hpos, ?_, fun _ hx => (hsmall hx).1⟩
  intro p hp
  rw [mem_openCoreImage_iff]
  intro j hj
  by_cases hji : j = i
  · subst j
    obtain ⟨q, hq⟩ := hj
    have hheight : q.2.val 0 < d.radius / 2 := by
      by_contra h
      exact (hinside p).2 ⟨q, le_of_not_gt h, hq⟩
    let z : Torus × symmetricOpenInterval d.radius :=
      (q.1, ⟨q.2.val 0, (neg_lt_zero.mpr d.radius_pos).trans_le q.2.property,
        hheight.trans (half_lt_self d.radius_pos)⟩)
    have hz : d.toFun z = T.cuspMap i q := by
      rw [hd z q.2.property]
      exact congrArg (T.cuspMap i) (Prod.ext rfl (by
        apply Subtype.ext
        ext j
        rw [Subsingleton.elim j 0]
        exact max_eq_left q.2.property))
    have heq : z = (p.1, ⟨p.2.val, (Ioo_subset_Ioo (neg_le_neg hrd) hrd) p.2.property⟩) :=
      d.isOpenEmbedding_toFun.injective (hz.trans hq)
    have ht := congrArg (fun z : Torus × symmetricOpenInterval d.radius => z.2.val) heq
    change q.2.val 0 = p.2.val at ht
    linarith [q.2.property]
  · exact Set.disjoint_left.mp (endNeighborhood_disjoint T (Ne.symm hji))
      (hinside p).1 (cusp_subset_endNeighborhood T j hj)

end DifferentialGeometry.RicciFlow.LongTime
