module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCarrier
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCollar
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepShift
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepIso
public import DifferentialGeometry.Topology.Manifold.Boundary.Collar

@[expose] public section

open DifferentialGeometry.Geometry.Riemannian.Geodesic

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)

section Assembly

variable (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) {b : ℝ} (hb : 2 ≤ b)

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
      (HyperbolicTruncation.deepCarrier_isBoundaryPoint_iff T hclosed hb x).mp hx
    obtain ⟨i, q, hqb, hq⟩ := (deepHeight_eq_zero_iff T (by linarith) x.val).mp h0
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

def deepenTruncation : HyperbolicTruncation H where
  core := deepCarrier T hclosed hb
  connected := isConnected_iff_connectedSpace.mp (isConnected_deepSet T (by linarith))
  inclusion := ⟨fun x => x.val, continuous_subtype_val⟩
  embedding := (deepAtlas T hclosed hb).isSmoothEmbedding_subtype_val
  interior_image := by
    have ho : IsOpen {p : H.Carrier | deepHeight T b p < 0} :=
      isOpen_lt (contMDiff_deepHeight T hclosed b).continuous continuous_const
    rw [← HyperbolicTruncation.deepCarrier_interior_image T hclosed hb] at ho
    exact ho
  count := T.count
  boundary := deepBoundary T hclosed hb
  boundary_exhausted := deepBoundary_image_eq T hclosed hb
  cusp := fun i => deepCusp (T.cusp i) b
  cuspMap := deepCuspMap T b
  cuspEmbedding := fun i => isSmoothEmbedding_deepCuspMap T (by linarith) i
  cuspIsometry := fun i p v w => deepCuspIsometry T (by linarith) i p v w
  cusp_zero := fun i x =>
    (HyperbolicTruncation.deepCuspMap_zero T i x).trans (collarPoint_zero T hb i x).symm
  cusp_disjoint := fun i j hij =>
    (T.cusp_disjoint hij).mono (HyperbolicTruncation.range_deepCuspMap_subset T b i)
      (HyperbolicTruncation.range_deepCuspMap_subset T b j)
  intersection := fun i => HyperbolicTruncation.deep_intersection T hb i
  exhausts := HyperbolicTruncation.deep_exhausts T hb

end Assembly

end DifferentialGeometry.RicciFlow.LongTime
