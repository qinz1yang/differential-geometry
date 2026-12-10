module

public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Refinement
public import DifferentialGeometry.Geometry.Collapse.ClosedCutGeometry
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormRestriction
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Topology.Order.Interval

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Collapse

universe u

theorem contMDiff_cutPieceMap {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count) :
    ContMDiff (D.component i).model (𝓡 3) ∞ (cutPieceMap D i) := by
  let := D.reconstructionAtlas.charts
  let := D.reconstructionAtlas.smooth
  have hsub : ContMDiff D.carrier.model D.carrier.model ∞
      (Subtype.val : D.components.piece i → D.carrier.Carrier) :=
    contMDiff_subtype_val
  exact D.reconstruction.val.contMDiff.comp
    (D.reconstructionAtlas.quotient_smooth.comp hsub)

theorem injOn_cutPieceMap_interior {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count) :
    Set.InjOn (cutPieceMap D i) ((D.component i).interior : Set (D.component i).Carrier) := by
  intro x hx y hy hxy
  apply Subtype.ext
  exact D.boundary.interior_fiber_singleton
    (D.carrier.model.isInteriorPoint_iff_isInteriorPoint_val.mp hx)
    (D.reconstruction.val.injective hxy)

theorem isLocalDiffeomorph_cutPieceMap_interior
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (D : TorusDecomposition M) (i : Fin D.components.count) :
    IsLocalDiffeomorph (D.component i).model (𝓡 3) ∞
      (fun x : (D.component i).interior => cutPieceMap D i x.val) := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) D.boundary.Assembled :=
    D.reconstructionAtlas.charts
  let : IsManifold (𝓡 3) ∞ D.boundary.Assembled := D.reconstructionAtlas.smooth
  let U : TopologicalSpace.Opens (D.components.piece i) := (D.component i).interior
  have hmem (x : U) : x.val.val ∈ D.carrier.interior :=
    D.carrier.model.isInteriorPoint_iff_isInteriorPoint_val.mp x.property
  let f : U → D.carrier.interior := fun x => ⟨x.val.val, hmem x⟩
  have hval : IsLocalDiffeomorph D.carrier.model D.carrier.model ∞
      (fun x : U => x.val.val) :=
    isLocalDiffeomorph_comp
      (isLocalDiffeomorph_subtype_val (I := D.carrier.model) (D.components.piece i))
      (isLocalDiffeomorph_subtype_val (I := D.carrier.model) U)
  have hf : IsLocalDiffeomorph D.carrier.model D.carrier.model ∞ f :=
    fun x => isLocalDiffeomorphAt_subtypeCodRestrict hmem (hval x)
  have htargetVal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
      (Subtype.val : D.reconstructionAtlas.interiorImage → D.boundary.Assembled) :=
    isLocalDiffeomorph_subtype_val (I := 𝓡 3) D.reconstructionAtlas.interiorImage
  have hinterior : IsLocalDiffeomorph D.carrier.model (𝓡 3) ∞
      (fun x : U => (D.reconstructionAtlas.interiorDiffeomorph (f x)).val) :=
    isLocalDiffeomorph_comp htargetVal
      (isLocalDiffeomorph_comp D.reconstructionAtlas.interiorDiffeomorph.isLocalDiffeomorph hf)
  have hmap : IsLocalDiffeomorph D.carrier.model (𝓡 3) ∞
      (fun x : U => D.reconstruction.val
        (D.reconstructionAtlas.interiorDiffeomorph (f x)).val) := by
    have hreconstruction : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
        (D.reconstruction.val : D.boundary.Assembled → M.Carrier) :=
      D.reconstruction.val.isLocalDiffeomorph
    exact isLocalDiffeomorph_comp (I := D.carrier.model) (J := 𝓡 3) (K := 𝓡 3)
      (M := U) (N := D.boundary.Assembled) (P := M.Carrier) hreconstruction hinterior
  have heq : (fun x : U => D.reconstruction.val
      (D.reconstructionAtlas.interiorDiffeomorph (f x)).val) =
      fun x : U => cutPieceMap D i x.val := by
    funext x
    rw [D.reconstructionAtlas.interior_map]
    rfl
  rw [heq] at hmap
  exact hmap

theorem curvatureDerivativeNorm_cutPieceMap
    {M : ConnectedClosedOrientedManifold.{u} 3}
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hinduced : isInducedCutMetric g D i h)
    (k : ℕ) (x : (D.component i).Carrier)
    (hx : (D.component i).model.IsInteriorPoint x) :
    curvatureDerivativeNorm h k x =
      curvatureDerivativeNorm g k (cutPieceMap D i x) := by
  let U := (D.component i).interior
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (D.component i).model U.isOpen)
  have hinj : Function.Injective (fun y : U => cutPieceMap D i y.val) := by
    intro y z hyz
    exact Subtype.ext (injOn_cutPieceMap_interior D i y.property z.property hyz)
  have hmetric (y : U) (v w : TangentSpace (D.component i).model y) :
      (h.restrictOpen U).inner y v w = g.inner (cutPieceMap D i y.val)
        (mfderiv (D.component i).model (𝓡 3) (fun z : U => cutPieceMap D i z.val) y v)
        (mfderiv (D.component i).model (𝓡 3) (fun z : U => cutPieceMap D i z.val) y w) := by
    rw [mfderiv_restrict_open, SmoothRiemannianMetric.restrictOpen_inner]
    exact hinduced y.val v w
  have hnorm := curvatureDerivativeNorm_of_injective_local_isometry
    (h.restrictOpen U) g (fun y : U => cutPieceMap D i y.val)
    (isLocalDiffeomorph_cutPieceMap_interior D i) hinj hmetric k ⟨x, hx⟩
  exact (curvatureDerivativeNorm_restrictOpen h U k ⟨x, hx⟩).symm.trans hnorm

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
      DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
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
