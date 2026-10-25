import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCollar
import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepIso
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicClosedRange
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MergedSolidTorus
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.HyperbolicPieceGroupFI

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

theorem range_deepCuspMap_subset (b : ℝ) (i : Fin T.count) :
    range (deepCuspMap T b i) ⊆ range (T.cuspMap i) := by
  rintro _ ⟨q, rfl⟩
  exact ⟨shift b q, rfl⟩

theorem exists_deepCuspMap_of_tail {b : ℝ} (hb : 0 ≤ b) (i : Fin T.count)
    {q : CuspHalfSpace} (hq : b ≤ q.2.val 0) :
    ∃ q' : CuspHalfSpace, deepCuspMap T b i q' = T.cuspMap i q := by
  refine ⟨(q.1, halfSpaceOneLift (q.2.val 0 - b)), ?_⟩
  change T.cuspMap i (shift b _) = _
  congr 1
  refine Prod.ext rfl ?_
  change halfSpaceOneLift (((halfSpaceOneLift (q.2.val 0 - b)).val 0) + b) = q.2
  rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg (by linarith), sub_add_cancel]
  apply Subtype.ext
  ext j
  rw [Subsingleton.elim j 0]
  change max (q.2.val 0) 0 = _
  exact max_eq_left q.2.2

section Assembly

variable (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) {b : ℝ} (hb : 2 ≤ b)

include hclosed hb in
theorem deepCarrier_isInteriorPoint_iff_CPA2 (x : (deepCarrier T hclosed hb).Carrier) :
    (deepCarrier T hclosed hb).model.IsInteriorPoint x ↔ deepHeight T b x.val < 0 :=
  SmoothBoundaryAtlas.regularSublevel_isInteriorPoint_iff (𝓡 3) (n := 2)
    finrank_euclideanSpace_fin (contMDiff_deepHeight T hclosed b) 0
    (deepHeight_regular T hclosed hb) x

include hclosed hb in
theorem deepCarrier_isBoundaryPoint_iff_CPA2 (x : (deepCarrier T hclosed hb).Carrier) :
    (deepCarrier T hclosed hb).model.IsBoundaryPoint x ↔ deepHeight T b x.val = 0 :=
  SmoothBoundaryAtlas.regularSublevel_isBoundaryPoint_iff (𝓡 3) (n := 2)
    finrank_euclideanSpace_fin (contMDiff_deepHeight T hclosed b) 0
    (deepHeight_regular T hclosed hb) x

theorem deepCuspMap_zero (i : Fin T.count) (x : Torus) :
    deepCuspMap T b i (x, halfZero) = T.cuspMap i (x, halfSpaceOneLift b) := by
  change T.cuspMap i (x, halfSpaceOneLift ((halfZero : EuclideanHalfSpace 1).val 0 + b)) = _
  have : (halfZero : EuclideanHalfSpace 1).val 0 = 0 := rfl
  rw [this, zero_add]

include hb in
theorem collarPoint_zero (i : Fin T.count) (x : Torus) :
    (collarPoint T hb i (x, halfZero)).val = T.cuspMap i (x, halfSpaceOneLift b) := by
  change T.cuspMap i (reflect b (x, halfZero)) = _
  have : (halfZero : EuclideanHalfSpace 1).val 0 = 0 := rfl
  change T.cuspMap i (x, halfSpaceOneLift (max (b - (halfZero : EuclideanHalfSpace 1).val 0) (b - 1))) = _
  rw [this, sub_zero, max_eq_left (by linarith)]

include hclosed hb in
theorem deepBoundary_image_eq :
    (deepCarrier T hclosed hb).model.boundary (deepCarrier T hclosed hb).Carrier =
      (deepBoundary T hclosed hb).image := by
  ext x
  constructor
  · intro hx
    have h0 : deepHeight T b x.val = 0 :=
      (deepCarrier_isBoundaryPoint_iff_CPA2 T hclosed hb x).mp hx
    obtain ⟨i, q, hqb, hq⟩ := (deepHeight_eq_zero_iff_CPA2 T (by linarith) x.val).mp h0
    refine mem_iUnion.mpr ⟨i, q.1, ?_⟩
    apply Subtype.ext
    change (collarPoint T hb i (q.1, halfZero)).val = x.val
    rw [collarPoint_zero T hb, ← hq]
    congr 1
    refine Prod.ext rfl ?_
    change halfSpaceOneLift b = q.2
    rw [← hqb]
    exact Geometry.Collapse.halfSpaceOneLift_val_zero_self q.2
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hx
    exact collar_zero_isBoundaryPoint T hclosed hb i t

include hb in
theorem deep_intersection (i : Fin T.count) :
    range (fun x : deepSet T b => x.val) ∩ range (deepCuspMap T b i) =
      range (fun x : Torus => deepCuspMap T b i (x, halfZero)) := by
  have hb0 : (0 : ℝ) ≤ b := by linarith
  ext p
  constructor
  · rintro ⟨⟨x, rfl⟩, q, hq⟩
    have hx := x.2
    have hq0 : 0 < (shift b q).2.val 0 := by
      rw [shift_height hb0]
      have : (0 : ℝ) ≤ q.2.val 0 := q.2.2
      linarith
    have hle := (deepHeight_le_zero_iff_CPA2 T (by linarith) x.val).mp hx i (shift b q) hq0 hq
    rw [shift_height hb0] at hle
    have hz : q.2.val 0 = 0 := le_antisymm (by linarith) q.2.2
    refine ⟨q.1, ?_⟩
    rw [← hq]
    change T.cuspMap i (shift b (q.1, halfZero)) = T.cuspMap i (shift b q)
    congr 2
    exact (_root_.DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation.eq_halfZero_of_coord hz).symm ▸ rfl
  · rintro ⟨x, rfl⟩
    refine ⟨⟨⟨deepCuspMap T b i (x, halfZero), ?_⟩, rfl⟩, ⟨(x, halfZero), rfl⟩⟩
    rw [deepCuspMap_zero]
    apply mem_deepSet_cuspMap T (by linarith) i
    · rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg hb0]; linarith
    · rw [DifferentialGeometry.Topology.Manifold.lift_val_of_nonneg hb0]

include hb in
theorem deep_exhausts :
    range (fun x : deepSet T b => x.val) ∪ ⋃ i, range (deepCuspMap T b i) = univ := by
  have hb0 : (0 : ℝ) ≤ b := by linarith
  ext p
  simp only [mem_union, mem_iUnion, mem_univ, iff_true]
  by_cases hp : p ∈ deepSet T b
  · exact Or.inl ⟨⟨p, hp⟩, rfl⟩
  · right
    have hp' : ¬ deepHeight T b p ≤ 0 := hp
    rw [deepHeight_le_zero_iff_CPA2 T (by linarith)] at hp'
    push Not at hp'
    obtain ⟨i, q, hq0, hqp, hqb⟩ := hp'
    obtain ⟨q', hq'⟩ := exists_deepCuspMap_of_tail T hb0 i (le_of_lt hqb)
    exact ⟨i, q', by rw [hq', hqp]⟩

include hclosed hb in
theorem deep_interior_image :
    (fun x : deepSet T b => x.val) ''
      (((deepCarrier T hclosed hb).interior : TopologicalSpace.Opens _) :
        Set (deepCarrier T hclosed hb).Carrier) = {p | deepHeight T b p < 0} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (deepCarrier_isInteriorPoint_iff_CPA2 T hclosed hb x).mp hx
  · intro hp
    have hp' : deepHeight T b p ≤ 0 := le_of_lt hp
    exact ⟨⟨p, hp'⟩, (deepCarrier_isInteriorPoint_iff_CPA2 T hclosed hb ⟨p, hp'⟩).mpr hp, rfl⟩

def deepenTruncation : HyperbolicTruncation H where
  core := deepCarrier T hclosed hb
  connected := isConnected_iff_connectedSpace.mp (isConnected_deepSet T (by linarith))
  inclusion := ⟨fun x => x.val, continuous_subtype_val⟩
  embedding := (deepAtlas T hclosed hb).isSmoothEmbedding_subtype_val
  interior_image := by
    have ho : IsOpen {p : H.Carrier | deepHeight T b p < 0} :=
      isOpen_lt (contMDiff_deepHeight T hclosed b).continuous continuous_const
    rw [← deep_interior_image T hclosed hb] at ho
    exact ho
  count := T.count
  boundary := deepBoundary T hclosed hb
  boundary_exhausted := deepBoundary_image_eq T hclosed hb
  cusp := fun i => deepCusp (T.cusp i) b
  cuspMap := deepCuspMap T b
  cuspEmbedding := fun i => isSmoothEmbedding_deepCuspMap T (by linarith) i
  cuspIsometry := fun i p v w => deepCuspIsometry T (by linarith) i p v w
  cusp_zero := fun i x =>
    (deepCuspMap_zero T i x).trans (collarPoint_zero T hb i x).symm
  cusp_disjoint := fun i j hij =>
    (T.cusp_disjoint hij).mono (range_deepCuspMap_subset T b i)
      (range_deepCuspMap_subset T b j)
  intersection := fun i => deep_intersection T hb i
  exhausts := deep_exhausts T hb

end Assembly

end DifferentialGeometry.RicciFlow.LongTime
