module

public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepSet

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Filter Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
  DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Geometry.Hyperbolic

variable {H : FiniteVolumeHyperbolicModel.{u}} (T : HyperbolicTruncation H)
  (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) {b : ℝ} (hb : 2 ≤ b)

def deepAtlas : SmoothBoundaryAtlas (𝓡 3) 3 (deepSet T b) :=
  SmoothBoundaryAtlas.regularSublevel (𝓡 3) (n := 2) finrank_euclideanSpace_fin
    (contMDiff_deepHeight T hclosed b) 0 (deepHeight_regular T hclosed hb)

instance : SecondCountableTopology H.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) H.Carrier

def deepCarrier : CompactCarrier.{u} :=
  letI : ChartedSpace (EuclideanHalfSpace 3) (deepSet T b) :=
    (deepAtlas T hclosed hb).toChartedSpace
  haveI : IsManifold (𝓡∂ 3) ∞ (deepSet T b) := (deepAtlas T hclosed hb).isManifold
  haveI : CompactSpace (deepSet T b) :=
    isCompact_iff_compactSpace.mp (isCompact_deepSet T (by linarith))
  { kind := .withBoundary
    Carrier := deepSet T b
    orientation := (deepAtlas T hclosed hb).orientation H.orientation }


namespace HyperbolicTruncation

variable {H : FiniteVolumeHyperbolicModel.{u}}

theorem deepCarrier_isInteriorPoint_iff (T : HyperbolicTruncation H)
    (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) {b : ℝ} (hb : 2 ≤ b)
    (x : (deepCarrier T hclosed hb).Carrier) :
    (deepCarrier T hclosed hb).model.IsInteriorPoint x ↔ deepHeight T b x.val < 0 :=
  SmoothBoundaryAtlas.regularSublevel_isInteriorPoint_iff (𝓡 3) (n := 2)
    finrank_euclideanSpace_fin (contMDiff_deepHeight T hclosed b) 0
    (deepHeight_regular T hclosed hb) x

theorem deepCarrier_isBoundaryPoint_iff (T : HyperbolicTruncation H)
    (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) {b : ℝ} (hb : 2 ≤ b)
    (x : (deepCarrier T hclosed hb).Carrier) :
    (deepCarrier T hclosed hb).model.IsBoundaryPoint x ↔ deepHeight T b x.val = 0 :=
  SmoothBoundaryAtlas.regularSublevel_isBoundaryPoint_iff (𝓡 3) (n := 2)
    finrank_euclideanSpace_fin (contMDiff_deepHeight T hclosed b) 0
    (deepHeight_regular T hclosed hb) x

theorem deepCarrier_interior_image (T : HyperbolicTruncation H)
    (hclosed : ∀ i, IsClosed (range (T.cuspMap i))) {b : ℝ} (hb : 2 ≤ b) :
    (fun x : deepSet T b => x.val) ''
      (((deepCarrier T hclosed hb).interior : TopologicalSpace.Opens _) :
        Set (deepCarrier T hclosed hb).Carrier) = {p | deepHeight T b p < 0} := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (deepCarrier_isInteriorPoint_iff T hclosed hb x).mp hx
  · intro hp
    have hp' : deepHeight T b p ≤ 0 := le_of_lt hp
    exact ⟨⟨p, hp'⟩, (deepCarrier_isInteriorPoint_iff T hclosed hb ⟨p, hp'⟩).mpr hp, rfl⟩

end HyperbolicTruncation

end DifferentialGeometry.Geometry.Hyperbolic
