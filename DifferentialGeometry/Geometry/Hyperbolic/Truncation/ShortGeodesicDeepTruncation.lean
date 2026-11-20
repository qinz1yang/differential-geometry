module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCarrier
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepCollar

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
namespace DifferentialGeometry.Geometry.Hyperbolic
universe u

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)
  (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) {b : ℝ} (hb : 2 ≤ b)

include hb in
theorem collarPoint_zero (i : Fin T.count) (x : Torus) :
    (collarPoint T hb i (x, halfZero)).val = T.cuspMap i (x, halfSpaceOneLift b) := by
  change T.cuspMap i (reflect b (x, halfZero)) = _
  have : (halfZero : EuclideanHalfSpace 1).val 0 = 0 := rfl
  change T.cuspMap i (x, halfSpaceOneLift (max (b - (halfZero : EuclideanHalfSpace 1).val 0) (b - 1))) = _
  rw [this, sub_zero, max_eq_left (by linarith)]

include hclosed hb in
theorem deepCarrier_model_boundary_eq_image_deepBoundary :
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
    exact DifferentialGeometry.Topology.Manifold.halfSpaceOneLift_val_zero_self q.2
  · intro hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hx
    exact collar_zero_isBoundaryPoint T hclosed hb i t

end DifferentialGeometry.Geometry.Hyperbolic
