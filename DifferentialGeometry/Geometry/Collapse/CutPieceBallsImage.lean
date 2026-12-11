module

public import DifferentialGeometry.Geometry.Collapse.CutPieceBalls
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormCompatibility
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Analysis.Order.ENNRealTruncatedSup

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u



section CutPiece

variable {M : ConnectedClosedOrientedManifold.{u} 3}

theorem riemannianBallOf_subset_cutPiecePartialDiffeomorph_source (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) :
    riemannianBallOf h p r ⊆ (cutPiecePartialDiffeomorph D i).source :=
  riemannianBallOf_subset_interior (D.component i) h hd

private theorem cutPiece_isometric (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (x : (D.component i).Carrier)
    (v : TangentSpace (D.component i).model x) :
    g.inner (cutPiecePartialDiffeomorph D i x)
        (mfderiv (D.component i).model (𝓡 3) (cutPiecePartialDiffeomorph D i) x v)
        (mfderiv (D.component i).model (𝓡 3) (cutPiecePartialDiffeomorph D i) x v) =
      h.inner x v v :=
  (hind x v v).symm

theorem injOn_cutPieceMap_riemannianBallOf (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) :
    Set.InjOn (cutPieceMap D i) (riemannianBallOf h p r) :=
  (injOn_cutPieceMap_interior D i).mono (riemannianBallOf_subset_interior (D.component i) h hd)

theorem image_cutPieceMap_riemannianBallOf (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) :
    cutPieceMap D i '' riemannianBallOf h p r = riemannianBallOf g (cutPieceMap D i p) r :=
  DifferentialGeometry.Geometry.image_riemannianBallOf_eq_of_isometricOn h g
    (cutPiecePartialDiffeomorph D i)
    (riemannianBallOf_subset_cutPiecePartialDiffeomorph_source D i h hd)
    (fun x _ v => cutPiece_isometric g D i h hind x v)

theorem riemannianEDistOf_cutPieceMap_eq (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p)
    {x y : (D.component i).Carrier} (hx : x ∈ riemannianBallOf h p (r / 4))
    (hy : y ∈ riemannianBallOf h p (r / 4)) :
    riemannianEDistOf g (cutPieceMap D i x) (cutPieceMap D i y) = riemannianEDistOf h x y :=
  DifferentialGeometry.Geometry.riemannianEDistOf_map_eq_of_isometricOn h g
    (cutPiecePartialDiffeomorph D i)
    (riemannianBallOf_subset_cutPiecePartialDiffeomorph_source D i h hd)
    (fun z _ v => cutPiece_isometric g D i h hind z v) hx hy

theorem riemannianVolumeMeasure_cutPieceMap_riemannianBallOf
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) :
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure _ _ h (riemannianBallOf h p r) =
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure _ _ g
        (riemannianBallOf g (cutPieceMap D i p) r) := by
  rw [← image_cutPieceMap_riemannianBallOf g D i h hind hd]
  exact Analysis.Integration.Measure.riemannianVolumeMeasure_image_eq_of_isometricOn h g (cutPiecePartialDiffeomorph D i)
    (fun x _ v w => hind x v w)
    (isOpen_lt (Comparison.Distance.continuous_riemannianEDist h p) continuous_const)
    (riemannianBallOf_subset_cutPiecePartialDiffeomorph_source D i h hd)

theorem cutPieceMap_riemannianBallOf
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) (D : TorusDecomposition M)
    (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (p : (D.component i).Carrier) {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) :
    Set.InjOn (cutPieceMap D i) (riemannianBallOf h p r) ∧
    cutPieceMap D i '' riemannianBallOf h p r = riemannianBallOf g (cutPieceMap D i p) r ∧
    (∀ x ∈ riemannianBallOf h p (r / 4), ∀ y ∈ riemannianBallOf h p (r / 4),
      riemannianEDistOf g (cutPieceMap D i x) (cutPieceMap D i y) = riemannianEDistOf h x y) ∧
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure _ _ h (riemannianBallOf h p r) =
      DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure _ _ g
        (riemannianBallOf g (cutPieceMap D i p) r) :=
  ⟨injOn_cutPieceMap_riemannianBallOf D i h hd, image_cutPieceMap_riemannianBallOf g D i h hind hd,
    fun _ hx _ hy => riemannianEDistOf_cutPieceMap_eq g D i h hind hd hx hy,
    riemannianVolumeMeasure_cutPieceMap_riemannianBallOf g D i h hind hd⟩

end CutPiece

end DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Comparison
open Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u


section CutPiece

variable {M : ConnectedClosedOrientedManifold.{u} 3}

theorem mfderiv_cutPieceInteriorMap_apply (D : TorusDecomposition M) (i : Fin D.components.count)
    (z : (D.component i).interior) (v : TangentSpace (D.component i).model z) :
    mfderiv (D.component i).model (𝓡 3) (cutPieceInteriorMap D i) z v =
      mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val v := by
  have hΦ : MDifferentiableAt (D.component i).model (𝓡 3) (cutPieceMap D i) z.val :=
    ((contMDiff_cutPieceMap D i) z.val).mdifferentiableAt (by simp)
  have hι : MDifferentiableAt (D.component i).model (D.component i).model
      (Subtype.val : (D.component i).interior → (D.component i).Carrier) z :=
    (hasMFDerivAt_subtype_val (I := (D.component i).model) (D.component i).interior z).mdifferentiableAt
  change mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i ∘ Subtype.val) z v = _
  rw [mfderiv_comp_apply z hΦ hι, mfderiv_subtype_val_apply]

theorem localPullMetric_subtype_val_eq_cutPiece (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) :
    localPullMetric h (Subtype.val : (D.component i).interior → (D.component i).Carrier)
        (isLocalDiffeomorph_subtype_val _) =
      localPullMetric g (cutPieceInteriorMap D i) (isLocalDiffeomorph_cutPieceInteriorMap D i) := by
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  rw [localPullMetric_inner, localPullMetric_inner, mfderiv_cutPieceInteriorMap_apply,
    mfderiv_cutPieceInteriorMap_apply, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  exact hind z.val v w

theorem curvatureDerivativeNorm_cutPieceMap_of_mem_interior
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (k : ℕ) {q : (D.component i).Carrier}
    (hq : q ∈ (D.component i).interior) :
    curvatureDerivativeNorm h k q = curvatureDerivativeNorm g k (cutPieceMap D i q) := by
  rw [curvatureDerivativeNorm_eq_curvDerivNorm, curvatureDerivativeNorm_eq_curvDerivNorm]
  have h1 := CurvatureOperator.Derivatives.curvDerivNorm_localPullMetric h
    (Subtype.val : (D.component i).interior → (D.component i).Carrier)
    (isLocalDiffeomorph_subtype_val _) k ⟨q, hq⟩
  have h2 := CurvatureOperator.Derivatives.curvDerivNorm_localPullMetric g
    (cutPieceInteriorMap D i) (isLocalDiffeomorph_cutPieceInteriorMap D i) k ⟨q, hq⟩
  rw [localPullMetric_subtype_val_eq_cutPiece g D i h hind] at h1
  exact h1.symm.trans h2

theorem curvatureDerivativeNorm_cutPieceMap_of_mem_ball (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (k : ℕ) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p)
    {q : (D.component i).Carrier} (hq : q ∈ riemannianBallOf h p r) :
    curvatureDerivativeNorm h k q = curvatureDerivativeNorm g k (cutPieceMap D i q) :=
  curvatureDerivativeNorm_cutPieceMap_of_mem_interior g D i h hind k
    (riemannianBallOf_subset_interior (D.component i) h hd hq)

theorem metricRm04StandardAt_cutPieceMap_interior
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (z : (D.component i).interior)
    (X Y Z T : TangentSpace (D.component i).model z) :
    metricRm04StandardAt h z.val X Y Z T =
      metricRm04StandardAt g (cutPieceMap D i z.val)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val X)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val Y)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val Z)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) z.val T) := by
  have h1 := metricRm04StandardAt_localPullMetric h
    (Subtype.val : (D.component i).interior → (D.component i).Carrier)
    (isLocalDiffeomorph_subtype_val _) z X Y Z T
  have h2 := metricRm04StandardAt_localPullMetric g
    (cutPieceInteriorMap D i) (isLocalDiffeomorph_cutPieceInteriorMap D i) z X Y Z T
  simp only [localPullMetric_subtype_val_eq_cutPiece g D i h hind,
    mfderiv_subtype_val_apply] at h1
  simp only [mfderiv_cutPieceInteriorMap_apply] at h2
  exact h1.symm.trans h2

theorem metricRm04StandardAt_cutPieceMap_of_mem_interior
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {q : (D.component i).Carrier}
    (hq : q ∈ (D.component i).interior) (X Y Z T : TangentSpace (D.component i).model q) :
    metricRm04StandardAt h q X Y Z T =
      metricRm04StandardAt g (cutPieceMap D i q)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q X)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q Y)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q Z)
        (mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q T) :=
  metricRm04StandardAt_cutPieceMap_interior g D i h hind ⟨q, hq⟩ X Y Z T

theorem sectionalBoundedBelowAt_cutPieceMap_iff_of_mem_interior
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) {D : TorusDecomposition M}
    {i : Fin D.components.count}
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {q : (D.component i).Carrier}
    (hq : q ∈ (D.component i).interior) {κ : ℝ} :
    SectionalBoundedBelowAt h q κ ↔ SectionalBoundedBelowAt g (cutPieceMap D i q) κ := by
  have hloc := isLocalDiffeomorphAt_cutPieceMap D i hq
  let e := hloc.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv (D.component i).model (𝓡 3) (cutPieceMap D i) q v := fun _ => rfl
  constructor
  · intro hs a b
    obtain ⟨v, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := e.surjective b
    simp only [he]
    rw [← hind q v v, ← hind q w w, ← hind q v w,
      ← metricRm04StandardAt_cutPieceMap_of_mem_interior g D i h hind hq]
    exact hs v w
  · intro hs v w
    rw [hind q v v, hind q w w, hind q v w,
      metricRm04StandardAt_cutPieceMap_of_mem_interior g D i h hind hq]
    exact hs _ _

theorem curvatureAdmissible_cutPieceMap_iff (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    {D : TorusDecomposition M} {i : Fin D.components.count}
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) {κ : ℝ} :
    (∀ q ∈ riemannianBallOf h p r, SectionalBoundedBelowAt h q κ) ↔
      ∀ y ∈ riemannianBallOf g (cutPieceMap D i p) r, SectionalBoundedBelowAt g y κ := by
  rw [← image_cutPieceMap_riemannianBallOf g D i h hind hd, Set.forall_mem_image]
  exact forall₂_congr fun q hq => sectionalBoundedBelowAt_cutPieceMap_iff_of_mem_interior g h hind
    (riemannianBallOf_subset_interior (D.component i) h hd hq)

theorem min_curvatureRadius_cutPieceMap (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) (p : (D.component i).Carrier) :
    min (CurvatureRadius.curvatureRadius h p) (distanceToBoundary (D.component i) h p) =
      min (CurvatureRadius.curvatureRadius g (cutPieceMap D i p)) (distanceToBoundary (D.component i) h p) := by
  unfold CurvatureRadius.curvatureRadius
  apply le_antisymm
  · exact DifferentialGeometry.Analysis.min_iSup_ofReal_le_of_agree
      (P := fun r => ∀ q ∈ riemannianBallOf h p r, SectionalBoundedBelowAt h q (-(r ^ 2)⁻¹))
      (Q := fun r => ∀ y ∈ riemannianBallOf g (cutPieceMap D i p) r,
        SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹))
      (fun _ _ hs hsr hP => CurvatureRadius.sectionalBoundedBelowAt_mono_ball h p hs hsr hP)
      (fun _ _ hrd => (curvatureAdmissible_cutPieceMap_iff g h hind hrd).mp)
  · exact DifferentialGeometry.Analysis.min_iSup_ofReal_le_of_agree
      (P := fun r => ∀ y ∈ riemannianBallOf g (cutPieceMap D i p) r,
        SectionalBoundedBelowAt g y (-(r ^ 2)⁻¹))
      (Q := fun r => ∀ q ∈ riemannianBallOf h p r, SectionalBoundedBelowAt h q (-(r ^ 2)⁻¹))
      (fun _ _ hs hsr hP => CurvatureRadius.sectionalBoundedBelowAt_mono_ball g _ hs hsr hP)
      (fun _ _ hrd => (curvatureAdmissible_cutPieceMap_iff g h hind hrd).mpr)

theorem curvatureRadius_cutPieceMap_eq_of_lt (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier}
    (hlt : CurvatureRadius.curvatureRadius h p < distanceToBoundary (D.component i) h p) :
    CurvatureRadius.curvatureRadius g (cutPieceMap D i p) = CurvatureRadius.curvatureRadius h p := by
  have hmin := min_curvatureRadius_cutPieceMap g D i h hind p
  rw [min_eq_left hlt.le] at hmin
  rcases le_total (CurvatureRadius.curvatureRadius g (cutPieceMap D i p)) (distanceToBoundary (D.component i) h p)
    with hle | hle
  · rw [min_eq_left hle] at hmin
    exact hmin.symm
  · rw [min_eq_right hle] at hmin
    exact absurd hmin hlt.ne

theorem curvatureRadius_cutPieceMap_eq_of_lt' (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier}
    (hlt : CurvatureRadius.curvatureRadius g (cutPieceMap D i p) < distanceToBoundary (D.component i) h p) :
    CurvatureRadius.curvatureRadius g (cutPieceMap D i p) = CurvatureRadius.curvatureRadius h p := by
  have hmin := min_curvatureRadius_cutPieceMap g D i h hind p
  rw [min_eq_left hlt.le] at hmin
  rcases le_total (CurvatureRadius.curvatureRadius h p) (distanceToBoundary (D.component i) h p) with hle | hle
  · rw [min_eq_left hle] at hmin
    exact hmin.symm
  · rw [min_eq_right hle] at hmin
    exact absurd hmin.symm hlt.ne

theorem ofReal_lt_curvatureRadius_cutPieceMap_iff (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    {D : TorusDecomposition M} {i : Fin D.components.count}
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r < distanceToBoundary (D.component i) h p) :
    ENNReal.ofReal r < CurvatureRadius.curvatureRadius h p ↔
      ENNReal.ofReal r < CurvatureRadius.curvatureRadius g (cutPieceMap D i p) := by
  have hmin := min_curvatureRadius_cutPieceMap g D i h hind p
  constructor
  · intro hr
    have h1 : ENNReal.ofReal r <
        min (CurvatureRadius.curvatureRadius g (cutPieceMap D i p)) (distanceToBoundary (D.component i) h p) :=
      hmin ▸ lt_min hr hd
    exact (lt_min_iff.mp h1).1
  · intro hr
    have h1 : ENNReal.ofReal r <
        min (CurvatureRadius.curvatureRadius h p) (distanceToBoundary (D.component i) h p) :=
      hmin.symm ▸ lt_min hr hd
    exact (lt_min_iff.mp h1).1

theorem ballVolume_cutPieceMap_of_le (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (D : TorusDecomposition M) (i : Fin D.components.count)
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {p : (D.component i).Carrier} {r : ℝ}
    (hd : ENNReal.ofReal r ≤ distanceToBoundary (D.component i) h p) :
    DifferentialGeometry.Geometry.Measure.ballVolume h p r = DifferentialGeometry.Geometry.Measure.ballVolume g (cutPieceMap D i p) r :=
  riemannianVolumeMeasure_cutPieceMap_riemannianBallOf g D i h hind hd

theorem volumeCollapsedAtCurvatureScale_cutPieceMap_iff
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) {D : TorusDecomposition M}
    {i : Fin D.components.count}
    (h : SmoothRiemannianMetric (D.component i).model (D.component i).Carrier)
    (hind : isInducedCutMetric g D i h) {w : ℝ} {p : (D.component i).Carrier}
    (hlt : CurvatureRadius.curvatureRadius h p < distanceToBoundary (D.component i) h p) :
    CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale h w p ↔
      CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale g w (cutPieceMap D i p) := by
  have hR := curvatureRadius_cutPieceMap_eq_of_lt g D i h hind hlt
  unfold CurvatureRadius.VolumeScale.volumeCollapsedAtCurvatureScale
  rw [hR]
  refine forall₂_congr fun r _ => forall_congr' fun hr => ?_
  rw [ballVolume_cutPieceMap_of_le g D i h hind (hr ▸ hlt).le]

end CutPiece

end DifferentialGeometry.Geometry.Collapse
