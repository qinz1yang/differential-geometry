module

public import DifferentialGeometry.Geometry.Collapse.CutPieceBalls
public import DifferentialGeometry.Geometry.Comparison.BallCapture
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open Set MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

section Isometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def levelOne {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
    (Φ : PartialDiffeomorph I J X Y ∞) : PartialDiffeomorph I J X Y 1 where
  toPartialEquiv := Φ.toPartialEquiv
  open_source := Φ.open_source
  open_target := Φ.open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by norm_num)
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by norm_num)

theorem riemannianVolumeMeasure_image_eq_of_isometricOn [J.Boundaryless]
    [SigmaCompactSpace N] [SigmaCompactSpace M]
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (Φ : PartialDiffeomorph I J N M ∞)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      h.inner x v w = g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {A : Set N} (hA : IsOpen A) (hAs : A ⊆ Φ.source) :
    Integral.Measure.riemannianVolumeMeasure I N h A =
      Integral.Measure.riemannianVolumeMeasure J M g (Φ '' A) := by
  have hmd : Φ.toOpenPartialHomeomorph.MDifferentiable I J :=
    ⟨Φ.contMDiffOn_toFun.mdifferentiableOn (by simp),
      Φ.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have hsymm : ∀ y ∈ (levelOne Φ.symm).source, ∀ v w : TangentSpace J y,
      g.inner y v w = h.inner (levelOne Φ.symm y)
        (mfderiv J I (levelOne Φ.symm) y v) (mfderiv J I (levelOne Φ.symm) y w) := by
    intro y hy v w
    change y ∈ Φ.target at hy
    have hx : Φ.symm y ∈ Φ.source := Φ.map_target' hy
    have hd := hmd.comp_symm_deriv hy
    have hv : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y v) = v :=
      congrArg (fun L => L v) hd
    have hw : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y w) = w :=
      congrArg (fun L => L w) hd
    change g.inner y v w = h.inner (Φ.symm y)
      (mfderiv J I Φ.symm y v) (mfderiv J I Φ.symm y w)
    have hxy : Φ.toPartialEquiv (Φ.symm.toPartialEquiv y) = y := Φ.right_inv' hy
    rw [hmetric _ hx, hv, hw, hxy]
  have himage : IsOpen (Φ '' A) := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hA hAs
  have hvol := Integral.Measure.riemannianVolumeMeasure_image_of_partialIsometry g h
    (levelOne Φ.symm) hsymm himage.measurableSet
    (by rintro _ ⟨x, hx, rfl⟩; exact Φ.map_source' (hAs hx))
  have hback : (levelOne Φ.symm) '' (Φ '' A) = A := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hzz : Φ.symm (Φ z) = z := Φ.left_inv' (hAs hz)
      change Φ.symm (Φ z) ∈ A
      rwa [hzz]
    · intro hx
      exact ⟨Φ x, ⟨x, hx, rfl⟩, Φ.left_inv' (hAs hx)⟩
  rw [hvol, hback]

end Isometric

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
    Integral.Measure.riemannianVolumeMeasure _ _ h (riemannianBallOf h p r) =
      Integral.Measure.riemannianVolumeMeasure _ _ g
        (riemannianBallOf g (cutPieceMap D i p) r) := by
  rw [← image_cutPieceMap_riemannianBallOf g D i h hind hd]
  exact riemannianVolumeMeasure_image_eq_of_isometricOn h g (cutPiecePartialDiffeomorph D i)
    (fun x _ v w => hind x v w)
    (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist h p) continuous_const)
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
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure _ _ h (riemannianBallOf h p r) =
      DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure _ _ g
        (riemannianBallOf g (cutPieceMap D i p) r) :=
  ⟨injOn_cutPieceMap_riemannianBallOf D i h hd, image_cutPieceMap_riemannianBallOf g D i h hind hd,
    fun _ hx _ hy => riemannianEDistOf_cutPieceMap_eq g D i h hind hd hx hy,
    riemannianVolumeMeasure_cutPieceMap_riemannianBallOf g D i h hind hd⟩

end CutPiece

end DifferentialGeometry.Geometry.Collapse
