module

public import DifferentialGeometry.Geometry.Collapse.CutMetricTransport
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem image_riemannianBallOf_cutPieceMap
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hinduced : isInducedCutMetric g D i h)
    (p : (D.component i).Carrier) (r : ℝ)
    (hboundary : ENNReal.ofReal r < distanceToBoundary (D.component i) h p) :
    cutPieceMap D i '' riemannianBallOf h p r =
      riemannianBallOf g (cutPieceMap D i p) r := by
  by_cases hrpos : 0 < r
  · obtain ⟨R, hrR, hRD⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hboundary
    have hRpos : 0 < (R : ℝ) := by
      have hRenn : (0 : ℝ≥0∞) < R := (ENNReal.ofReal_pos.mpr hrpos).trans hrR
      exact_mod_cast hRenn
    have hrRreal : r < (R : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff hRpos).mp (by
        simpa only [ENNReal.ofReal_coe_nnreal] using hrR)
    have hRboundary : ENNReal.ofReal (R : ℝ) < distanceToBoundary (D.component i) h p := by
      simpa only [ENNReal.ofReal_coe_nnreal] using hRD
    let U := (D.component i).interior
    have hsub : riemannianClosedBallOf h p (R : ℝ) ⊆ (U : Set (D.component i).Carrier) := by
      intro q hq
      by_contra hqi
      change ¬ (D.component i).model.IsInteriorPoint q at hqi
      have hqb : q ∈ (D.component i).model.boundary (D.component i).Carrier :=
        ((D.component i).model.isBoundaryPoint_iff_not_isInteriorPoint q).mpr hqi
      have hdle : distanceToBoundary (D.component i) h p ≤ riemannianEDistOf h p q := by
        unfold distanceToBoundary
        exact iInf_le _ (⟨q, hqb⟩ : (D.component i).model.boundary (D.component i).Carrier)
      exact (not_lt_of_ge (hdle.trans hq)) hRboundary
    have hpU : p ∈ U := hsub (by
      change riemannianEDistOf h p p ≤ ENNReal.ofReal (R : ℝ)
      rw [riemannianEDistOf_self]
      exact bot_le)
    have hlocal : IsLocalDiffeomorphOn (D.component i).model (𝓡 3) ∞
        (cutPieceMap D i) (U : Set (D.component i).Carrier) := by
      intro x
      exact isLocalDiffeomorphAt_of_comp
        (f := (Subtype.val : U → (D.component i).Carrier)) (g := cutPieceMap D i)
        (isLocalDiffeomorph_cutPieceMap_interior D i x)
        (isLocalDiffeomorph_subtype_val U x)
    obtain ⟨Φ, hΦsource, _, hΦfun⟩ :=
      DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
        hlocal U.isOpen ⟨p, hpU⟩ (injOn_cutPieceMap_interior D i)
    have hΦmap : (Φ : (D.component i).Carrier → M.Carrier) = cutPieceMap D i := hΦfun
    have hΦder (z : (D.component i).Carrier) :
        mfderiv (D.component i).model (𝓡 3)
          (Φ.toPartialEquiv : (D.component i).Carrier → M.Carrier) z =
        mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z :=
      mfderiv_congr (I := (D.component i).model) (I' := 𝓡 3) (x := z) hΦmap
    have hsource : riemannianBallOf h p r ⊆ Φ.source := by
      rw [hΦsource]
      intro q hq
      exact hsub (hq.le.trans ((ENNReal.ofReal_le_ofReal_iff hRpos.le).mpr hrRreal.le))
    simpa only [hΦmap] using
      DifferentialGeometry.Geometry.image_riemannianBallOf_eq_of_isometricOn h g Φ hsource
        (fun z _ v => by
          rw [hΦder z, congrFun hΦmap z]
          exact (hinduced z v v).symm)
  · have hrnonpos : r ≤ 0 := le_of_not_gt hrpos
    simp [riemannianBallOf, ENNReal.ofReal_eq_zero.mpr hrnonpos]

end DifferentialGeometry.Geometry.Collapse
