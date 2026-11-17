module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ShortGeodesicDeepMain
public import DifferentialGeometry.Geometry.Hyperbolic.Truncation.ShortGeodesicDeepShift

@[expose] public section

open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Riemannian.Geodesic

set_option autoImplicit false
noncomputable section
open Set Function Manifold DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.Topology.Manifold DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff
universe u
namespace DifferentialGeometry.RicciFlow.LongTime

variable {H : FiniteVolumeHyperbolicModel.{u}}

def truncationAtLevel (T : HyperbolicTruncation H) {S : ℝ} (hS : 2 ≤ S) :
    HyperbolicTruncation H :=
  deepenTruncationOf T hS

theorem truncationAtLevel_count (T : HyperbolicTruncation H) {S : ℝ} (hS : 2 ≤ S) :
    (truncationAtLevel T hS).count = T.count := rfl

theorem truncationAtLevel_cuspMap (T : HyperbolicTruncation H) {S : ℝ} (hS : 2 ≤ S)
    (i : Fin T.count) (q : CuspHalfSpace) :
    (truncationAtLevel T hS).cuspMap i q = T.cuspMap i (q.1, halfSpaceOneLift (q.2.val 0 + S)) :=
  rfl

theorem truncationAtLevel_cuspScaledTorusMetric (T : HyperbolicTruncation H) {S : ℝ} (hS : 2 ≤ S)
    (i : Fin T.count) (p : Torus) (v w : TangentSpace torusModel p) :
    ((truncationAtLevel T hS).cusp i).torusMetric.inner p v w =
      Real.exp (-S) * (T.cusp i).torusMetric.inner p v w :=
  deepCusp_torusMetric_inner (T.cusp i) S p v w

theorem truncationAtLevel_cusp_zero (T : HyperbolicTruncation H) {S : ℝ} (hS : 2 ≤ S)
    (i : Fin T.count) (x : Torus) :
    (truncationAtLevel T hS).cuspMap i (x, halfZero) = T.cuspMap i (x, halfSpaceOneLift S) :=
  HyperbolicTruncation.deepCuspMap_zero T i x

theorem truncationAtLevel_core_image (T : HyperbolicTruncation H) {S : ℝ} (hS : 2 ≤ S) :
    range (truncationAtLevel T hS).inclusion =
      range T.inclusion ∪ ⋃ i, T.cuspMap i '' (univ ×ˢ {u : EuclideanHalfSpace 1 | u.val 0 ≤ S}) := by
  have h := deepSet_eq T (b := S) (by linarith)
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact (Set.ext_iff.mp h x.val).mp x.2
  · intro hp
    have hp' : p ∈ deepSet T S := (Set.ext_iff.mp h p).mpr hp
    exact ⟨⟨p, hp'⟩, rfl⟩

theorem exists_truncation_at_level (T : HyperbolicTruncation H) {S : ℝ} (hS : 2 ≤ S) :
    ∃ T' : HyperbolicTruncation H, ∃ hc : T'.count = T.count,
      (∀ (i : Fin T.count) (q : CuspHalfSpace),
        T'.cuspMap (Fin.cast hc.symm i) q =
          T.cuspMap i (q.1, halfSpaceOneLift (q.2.val 0 + S))) ∧
      (∀ (i : Fin T.count) (p : Torus) (v w : TangentSpace torusModel p),
        (T'.cusp (Fin.cast hc.symm i)).torusMetric.inner p v w =
          Real.exp (-S) * (T.cusp i).torusMetric.inner p v w) ∧
      range T'.inclusion = range T.inclusion ∪
        ⋃ i, T.cuspMap i '' (univ ×ˢ {u : EuclideanHalfSpace 1 | u.val 0 ≤ S}) :=
  ⟨truncationAtLevel T hS, rfl, fun i q => truncationAtLevel_cuspMap T hS i q,
    fun i p v w => truncationAtLevel_cuspScaledTorusMetric T hS i p v w,
    truncationAtLevel_core_image T hS⟩

end DifferentialGeometry.RicciFlow.LongTime
