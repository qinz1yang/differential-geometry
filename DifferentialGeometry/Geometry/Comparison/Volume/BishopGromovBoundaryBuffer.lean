import DifferentialGeometry.Compat.Ch567.Geometry.Thurston.NonnegativeClassificationImport
import DifferentialGeometry.Geometry.Collapse.CutPieceBallsImage
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovSectionalThree
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists
import DifferentialGeometry.Geometry.Metric.RestrictionDistance
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckProductAction
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassification
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FiniteKurosh
import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.KuroshFreeFactors
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrimeProved
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalenceSign
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationDefs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksKept
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSplitting

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Boundary

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem riemannianClosedBallOf_subset_interior_of_lt {p : W.Carrier} {r : ℝ}
    (hr : ENNReal.ofReal r < distanceToBoundary W g p) :
    riemannianClosedBallOf g p r ⊆ W.model.interior W.Carrier := by
  intro x hx
  rw [← W.model.compl_boundary]
  intro hxb
  have hle : riemannianEDistOf g p x ≤ ENNReal.ofReal r := hx
  exact (lt_irrefl _)
    (((distanceToBoundary_le_riemannianEDistOf W g hxb).trans hle).trans_lt hr)

end Boundary

theorem ofReal_lt_distanceToBoundary_iff {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {p : W.Carrier} {r : ℝ} :
    ENNReal.ofReal r < distanceToBoundary W g p ↔
      riemannianClosedBallOf g p r ⊆ W.model.interior W.Carrier := by
  refine ⟨riemannianClosedBallOf_subset_interior_of_lt W g, fun hsub => ?_⟩
  rcases (W.model.boundary W.Carrier).eq_empty_or_nonempty with hempty | hne
  · rw [distanceToBoundary_eq_top_of_boundary_empty W g hempty p]
    exact ENNReal.ofReal_lt_top
  · have hcpt : IsCompact (W.model.boundary W.Carrier) :=
      (W.model.isClosed_boundary (M := W.Carrier) (n := ∞) (by simp)).isCompact
    obtain ⟨q, hq, hmin⟩ := hcpt.exists_isMinOn hne
      (f := fun x => riemannianEDistOf g p x)
      (continuous_riemannianEDist g p).continuousOn
    have hle : riemannianEDistOf g p q ≤ distanceToBoundary W g p :=
      le_iInf fun b => isMinOn_iff.mp hmin b b.property
    refine lt_of_lt_of_le ?_ hle
    by_contra hnot
    have hqi := hsub (show q ∈ riemannianClosedBallOf g p r from not_lt.mp hnot)
    rw [← W.model.compl_boundary] at hqi
    exact hqi hq

section Interior

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem riemannianEDistOf_restrictOpen_interior_eq {p : W.Carrier} {R : ℝ}
    (hdepth : ENNReal.ofReal (3 * R) ≤ distanceToBoundary W g p) {x y : W.interior}
    (hx : (x : W.Carrier) ∈ riemannianBallOf g p R)
    (hy : (y : W.Carrier) ∈ riemannianBallOf g p R) :
    riemannianEDistOf (g.restrictOpen W.interior) x y = riemannianEDistOf g x y := by
  have hR : 0 < R :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le (show riemannianEDistOf g p x <
      ENNReal.ofReal R from hx))
  have hthird : (Real.toNNReal (3 * R) / 3 : ℝ≥0) = Real.toNNReal R := by
    ext
    simp only [NNReal.coe_div, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ 3 * R),
      Real.coe_toNNReal _ hR.le, NNReal.coe_ofNat]
    ring
  apply Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_ball_subset g W.interior p
    (Real.toNNReal (3 * R))
  · intro q hq
    exact riemannianBallOf_subset_interior W g hdepth hq
  · rw [hthird]
    exact hx
  · rw [hthird]
    exact hy

theorem image_val_riemannianBallOf_restrictOpen_interior (p : W.interior) {r : ℝ}
    (hr : ENNReal.ofReal r ≤ distanceToBoundary W g p) :
    Subtype.val '' riemannianBallOf (g.restrictOpen W.interior) p r =
      riemannianBallOf g p r := by
  ext q
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact lt_of_le_of_lt (riemannianEDistOf_le_restrictOpen g W.interior p x) hx
  · intro hq
    have hqi : q ∈ W.interior := riemannianBallOf_subset_interior W g hr hq
    exact ⟨⟨q, hqi⟩,
      Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset g W.interior
        p ⟨q, hqi⟩ (riemannianBallOf_subset_interior W g hr) hq, rfl⟩

end Interior

section Isometric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space N] [T2Space M] in
theorem isometricOn_symm (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (Ψ : PartialDiffeomorph J I M N ∞)
    (hΨ : ∀ z ∈ Ψ.source, ∀ a b : TangentSpace J z,
      g.inner z a b = h.inner (Ψ z) (mfderiv J I Ψ z a) (mfderiv J I Ψ z b)) :
    ∀ x ∈ Ψ.symm.source, ∀ v w : TangentSpace I x,
      h.inner x v w = g.inner (Ψ.symm x) (mfderiv I J Ψ.symm x v) (mfderiv I J Ψ.symm x w) := by
  intro x hx v w
  have hxt : x ∈ Ψ.target := hx
  have hmd : Ψ.toOpenPartialHomeomorph.MDifferentiable J I :=
    ⟨Ψ.contMDiffOn_toFun.mdifferentiableOn (by simp),
      Ψ.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have hd := hmd.comp_symm_deriv hxt
  have hv : mfderiv J I Ψ (Ψ.symm x) (mfderiv I J Ψ.symm x v) = v := congrArg (fun D => D v) hd
  have hw : mfderiv J I Ψ (Ψ.symm x) (mfderiv I J Ψ.symm x w) = w := congrArg (fun D => D w) hd
  have hxx : Ψ (Ψ.symm x) = x := Ψ.right_inv' hxt
  have hz : Ψ.symm x ∈ Ψ.source := Ψ.map_target' hxt
  rw [hΨ (Ψ.symm x) hz, hv, hw, hxx]

theorem sectionalBoundedBelowAt_iff_of_isometricOn (h : SmoothRiemannianMetric I N)
    (g : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      h.inner x v w = g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {x : N} (hx : x ∈ Φ.source) {κ : ℝ} :
    SectionalBoundedBelowAt h x κ ↔ SectionalBoundedBelowAt g (Φ x) κ := by
  let S : TopologicalSpace.Opens N := ⟨Φ.source, Φ.open_source⟩
  have hrm := metricRm04StandardAt_eq_of_partialDiffeomorph_restriction Φ S subset_rfl h g
    (fun y v w => hmetric y.val y.property v w) ⟨x, hx⟩
  have hloc : IsLocalDiffeomorphAt I J ∞ Φ x := ⟨Φ, hx, fun _ _ => rfl⟩
  let e := hloc.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv I J Φ x v := fun _ => rfl
  constructor
  · intro hs a b
    obtain ⟨v, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := e.surjective b
    simp only [he]
    rw [← hmetric x hx v v, ← hmetric x hx w w, ← hmetric x hx v w, ← hrm v w w v]
    exact hs v w
  · intro hs v w
    rw [hmetric x hx v v, hmetric x hx w w, hmetric x hx v w, hrm v w w v]
    exact hs _ _

theorem ballVolume_eq_of_isometricOn [CompactSpace N] [J.Boundaryless]
    [SigmaCompactSpace N] [SigmaCompactSpace M]
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (Φ : PartialDiffeomorph I J N M ∞)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      h.inner x v w = g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {p : N} {r : ℝ} (hball : riemannianBallOf h p r ⊆ Φ.source) :
    ballVolume g (Φ p) r = ballVolume h p r := by
  have himage := image_riemannianBallOf_eq_of_isometricOn h g Φ hball
    (fun x hx v => (hmetric x (hball hx) v v).symm)
  unfold ballVolume
  rw [← himage]
  exact (riemannianVolumeMeasure_image_eq_of_isometricOn h g Φ hmetric
    (isOpen_lt (continuous_riemannianEDist h p) continuous_const) hball).symm

end Isometric

section Compact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N]

theorem ballVolume_lt_top_of_compactSpace (h : SmoothRiemannianMetric I N) (p : N) (r : ℝ) :
    ballVolume h p r < ⊤ := by
  have := Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) h
  exact measure_lt_top _ _

omit [CompactSpace N] in
theorem ballVolume_pos_of_pos [SigmaCompactSpace N] (h : SmoothRiemannianMetric I N) (p : N)
    {r : ℝ} (hr : 0 < r) : 0 < ballVolume h p r := by
  have := Integral.Measure.riemannianVolumeMeasure_isOpenPosMeasure (I := I) h
  have hp : p ∈ riemannianBallOf h p r := by
    change riemannianEDistOf h p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr
  exact (isOpen_lt (continuous_riemannianEDist h p) continuous_const).measure_pos
    (Integral.Measure.riemannianVolumeMeasure I N h) ⟨p, hp⟩

theorem ballVolume_mono (h : SmoothRiemannianMetric I N) (p : N) {r r' : ℝ} (hrr' : r ≤ r') :
    ballVolume h p r ≤ ballVolume h p r' :=
  measure_mono (riemannianBallOf_mono h p hrr')

end Compact

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [CompactSpace N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M]

theorem localBishopGromov_cross_of_isometricOn
    (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric J M)
    (hg : RiemannianMetricComplete (I := J) g) (hdim : Module.finrank ℝ F = 3)
    (Φ : PartialDiffeomorph I J N M ∞)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      h.inner x v w = g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    (p : N) {κ s R : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hball : riemannianBallOf h p R ⊆ Φ.source)
    (hsec : ∀ q ∈ riemannianBallOf h p R, SectionalBoundedBelowAt h q (-κ)) :
    ballVolume h p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * ballVolume h p s := by
  have hballs : riemannianBallOf h p s ⊆ Φ.source :=
    (riemannianBallOf_mono h p hsR).trans hball
  have himage := image_riemannianBallOf_eq_of_isometricOn h g Φ hball
    (fun x hx v => (hmetric x (hball hx) v v).symm)
  have hsecM : ∀ q ∈ riemannianBallOf g (Φ p) R, SectionalBoundedBelowAt g q (-κ) := by
    rw [← himage]
    rintro _ ⟨y, hy, rfl⟩
    exact (sectionalBoundedBelowAt_iff_of_isometricOn h g Φ hmetric (hball hy)).mp (hsec y hy)
  rw [← ballVolume_eq_of_isometricOn h g Φ hmetric hball,
    ← ballVolume_eq_of_isometricOn h g Φ hmetric hballs]
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [hdim]; norm_num⟩
  let : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace J M
  let : RiemannianBundle (fun x : M => TangentSpace J x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle F (fun x : M => TangentSpace J x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric J M
  have : CompleteSpace M := hg.complete
  have : IsRiemannianManifold J M := ⟨fun _ _ => rfl⟩
  have : T2Space (TangentBundle J M) := inferInstance
  have hEnorm : IsMetricNorm (I := J) g := isMetricNorm_of_riemannianBundle (I := J) g
  have hcross := localBishopGromov_cross_endpoint_sectional_three g hEnorm hdim (Φ p) hκ hs hsR
    hsecM
  rwa [← collapseBallVolume_eq_comparison g hEnorm, ← collapseBallVolume_eq_comparison g hEnorm]
    at hcross

end Comparison

section PieceInterior

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)
  (U : TopologicalSpace.Opens W.Carrier)

theorem isLocalDiffeomorph_pieceInterior_val :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior U)
    IsLocalDiffeomorph (𝓡 3) W.model ∞ (Subtype.val : W.pieceInterior U → W.Carrier) :=
  letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior U)
  isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (I := W.model) (W.pieceInterior U))
    (Manifold.interiorAtlasDiffeomorph W.model ∞ (M := W.pieceInterior U)).symm.isLocalDiffeomorph

def pieceInteriorMetric :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior U)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior U)
    SmoothRiemannianMetric (𝓡 3) (W.pieceInterior U) :=
  letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior U)
  letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior U)
  localPullMetric g Subtype.val (isLocalDiffeomorph_pieceInterior_val W U)

theorem pieceInteriorMetric_inner (x : W.pieceInterior U) :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior U)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior U)
    ∀ v w : TangentSpace (𝓡 3) x, (pieceInteriorMetric W g U).inner x v w =
      g.inner x (mfderiv (𝓡 3) W.model Subtype.val x v)
        (mfderiv (𝓡 3) W.model Subtype.val x w) := by
  let := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior U)
  let := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior U)
  intro v w
  exact localPullMetric_inner g Subtype.val (isLocalDiffeomorph_pieceInterior_val W U) x v w

theorem pieceInteriorMetric_ball_and_volume (p : W.pieceInterior U) {r : ℝ}
    (hU : riemannianBallOf g p r ⊆ U) (hr : ENNReal.ofReal r ≤ distanceToBoundary W g p) :
    letI := Manifold.interiorChartedSpace W.model ∞ (M := W.pieceInterior U)
    letI := Manifold.interiorIsManifold W.model ∞ (M := W.pieceInterior U)
    Subtype.val '' riemannianBallOf (pieceInteriorMetric W g U) p r = riemannianBallOf g p r ∧
      ballVolume (pieceInteriorMetric W g U) p r = ballVolume g p r := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (W.pieceInterior U) :=
    Manifold.interiorChartedSpace W.model ∞
  have : IsManifold (𝓡 3) ∞ (W.pieceInterior U) := Manifold.interiorIsManifold W.model ∞
  have : Nonempty (W.pieceInterior U) := ⟨p⟩
  have hι := isLocalDiffeomorph_pieceInterior_val W U
  let Ψ : PartialDiffeomorph (𝓡 3) W.model (W.pieceInterior U) W.Carrier ∞ :=
    partialDiffeomorphOfInjOn Subtype.val ⊤ hι.contMDiff.contMDiffOn
      (isLocalDiffeomorph_comp hι (isLocalDiffeomorph_subtype_val (I := 𝓡 3) ⊤))
      Subtype.val_injective.injOn
  have hmetric := isometricOn_symm g (pieceInteriorMetric W g U) Ψ
    (fun z _ a b => pieceInteriorMetric_inner W g U z a b)
  have hball : riemannianBallOf g p r ⊆ Ψ.symm.source := fun y hy =>
    ⟨⟨y, hU hy, riemannianBallOf_subset_interior W g hr hy⟩, trivial, rfl⟩
  have hp : Ψ.symm p = p := Ψ.left_inv' trivial
  have himage := image_riemannianBallOf_eq_of_isometricOn g (pieceInteriorMetric W g U) Ψ.symm
    hball (fun x hx v => (hmetric x (hball hx) v v).symm)
  have hvol := ballVolume_eq_of_isometricOn g (pieceInteriorMetric W g U) Ψ.symm hmetric hball
  rw [hp] at himage hvol
  refine ⟨?_, hvol⟩
  rw [← himage, Set.image_image]
  refine (Set.image_congr fun y hy => ?_).trans (Set.image_id _)
  exact Ψ.right_inv' (hball hy)

end PieceInterior

section Carrier

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem localBishopGromov_cross_of_distanceToBoundary (p : W.Carrier) {κ s R : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hdepth : ENNReal.ofReal R < distanceToBoundary W g p)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * ballVolume g p s := by
  have hR : 0 < R := hs.trans_le hsR
  obtain ⟨ρ, hρ0, hRρ', hρd⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdepth
  have hRρ : R < ρ := (ENNReal.ofReal_lt_ofReal_iff'.mp hRρ').1
  have hρ : 0 < ρ := hR.trans hRρ
  let U : TopologicalSpace.Opens W.Carrier :=
    ⟨riemannianBallOf g p ρ, isOpen_lt (continuous_riemannianEDist g p) continuous_const⟩
  have hUint : (U : Set W.Carrier) ⊆ W.model.interior W.Carrier :=
    riemannianBallOf_subset_interior W g hρd.le
  have hpU : p ∈ U := by
    change riemannianEDistOf g p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hcloU : riemannianClosedBallOf g p R ⊆ U := fun x hx =>
    lt_of_le_of_lt (show riemannianEDistOf g p x ≤ ENNReal.ofReal R from hx) hRρ'
  have : BoundarylessManifold W.model U :=
    ⟨fun x => W.model.isInteriorPoint_iff_isInteriorPoint_val.mpr (hUint x.property)⟩
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) U := Manifold.interiorChartedSpace W.model ∞
  have : IsManifold (𝓡 3) ∞ U := Manifold.interiorIsManifold W.model ∞
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen W.model U.isOpen)
  have : ConnectedSpace U :=
    isConnected_iff_connectedSpace.mp (isPathConnected_riemannianBallOf g p hρ).isConnected
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  have hι : IsLocalDiffeomorph (𝓡 3) W.model ∞ (Subtype.val : U → W.Carrier) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (I := W.model) U)
      (Manifold.interiorAtlasDiffeomorph W.model ∞ (M := U)).symm.isLocalDiffeomorph
  let gU : SmoothRiemannianMetric (𝓡 3) U := localPullMetric g Subtype.val hι
  let K : Set U := Subtype.val ⁻¹' riemannianClosedBallOf g p R
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' riemannianClosedBallOf g p R))
    rw [Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hcloU hx⟩, rfl⟩)]
    exact (Geometry.Metric.isClosed_riemannianClosedBallOf g p R).isCompact
  obtain ⟨g', O, hg', hO, hKO, hg'O, -⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (I := 𝓡 3) gU hK
  let O' : TopologicalSpace.Opens U := ⟨O, hO⟩
  have hF : IsLocalDiffeomorph (𝓡 3) W.model ∞ (fun x : O' => (x : U).val) :=
    isLocalDiffeomorph_comp hι (isLocalDiffeomorph_subtype_val (I := 𝓡 3) O')
  let Ψ : PartialDiffeomorph (𝓡 3) W.model U W.Carrier ∞ :=
    partialDiffeomorphOfInjOn Subtype.val O' hι.contMDiff.contMDiffOn hF
      Subtype.val_injective.injOn
  have hmetric := isometricOn_symm g g' Ψ (fun z hz a b => by
    rw [hg'O z hz]
    exact localPullMetric_inner g Subtype.val hι z a b)
  have hball : riemannianBallOf g p R ⊆ Ψ.symm.source := by
    intro y hy
    have hyc : y ∈ riemannianClosedBallOf g p R :=
      show riemannianEDistOf g p y ≤ ENNReal.ofReal R from le_of_lt hy
    exact ⟨⟨y, hcloU hyc⟩, hKO hyc, rfl⟩
  exact localBishopGromov_cross_of_isometricOn g g' hg' (finrank_euclideanSpace_fin) Ψ.symm
    hmetric p hκ hs hsR hball hsec

theorem modelVolume_cross_of_sectional_three_interior_buffer (p : W.Carrier) {κ s R : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hdepth : ENNReal.ofReal (3 * R) < distanceToBoundary W g p)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * ballVolume g p s :=
  localBishopGromov_cross_of_distanceToBoundary W g p hκ hs hsR
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hdepth) hsec

theorem localBishopGromov_real_cross_of_distanceToBoundary (p : W.Carrier) {κ s R : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hdepth : ENNReal.ofReal R < distanceToBoundary W g p)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    (ballVolume g p R).toReal * modelVolume (-κ) 3 s ≤
      modelVolume (-κ) 3 R * (ballVolume g p s).toReal := by
  have hm (r : ℝ) (hr : 0 < r) : 0 < modelVolume (-κ) 3 r :=
    modelVolume_pos (by norm_num) hr
      ⟨hr.le, fun hpos => (not_lt_of_ge (neg_nonpos.mpr hκ) hpos).elim⟩
  have hcross := localBishopGromov_cross_of_distanceToBoundary W g p hκ hs hsR hdepth hsec
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ballVolume_lt_top_of_compactSpace g p s).ne)
    hcross
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm s hs).le,
    ENNReal.toReal_ofReal (hm R (hs.trans_le hsR)).le] using hreal

theorem localBishopGromov_relative_ratios_of_distanceToBoundary (p : W.Carrier) {κ s R : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hdepth : ENNReal.ofReal R < distanceToBoundary W g p)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    0 < (ballVolume g p s).toReal ∧ 0 < (ballVolume g p R).toReal ∧
      ballVolume g p s < ⊤ ∧ ballVolume g p R < ⊤ ∧
      (ballVolume g p R).toReal / (ballVolume g p s).toReal ≤
        modelVolume (-κ) 3 R / modelVolume (-κ) 3 s ∧
      modelVolume (-κ) 3 s / modelVolume (-κ) 3 R ≤
        (ballVolume g p s).toReal / (ballVolume g p R).toReal := by
  have hsfin := ballVolume_lt_top_of_compactSpace g p s
  have hRfin := ballVolume_lt_top_of_compactSpace g p R
  have hsreal := ENNReal.toReal_pos (ballVolume_pos_of_pos g p hs).ne' hsfin.ne
  have hRreal := ENNReal.toReal_pos (ballVolume_pos_of_pos g p (hs.trans_le hsR)).ne' hRfin.ne
  have hm (r : ℝ) (hr : 0 < r) : 0 < modelVolume (-κ) 3 r :=
    modelVolume_pos (by norm_num) hr
      ⟨hr.le, fun hpos => (not_lt_of_ge (neg_nonpos.mpr hκ) hpos).elim⟩
  have hcross := localBishopGromov_real_cross_of_distanceToBoundary W g p hκ hs hsR hdepth hsec
  refine ⟨hsreal, hRreal, hsfin, hRfin, ?_, ?_⟩
  · exact (div_le_div_iff₀ hsreal (hm s hs)).mpr hcross
  · apply (div_le_div_iff₀ (hm R (hs.trans_le hsR)) hRreal).mpr
    simpa only [mul_comm] using hcross

end Carrier

section Consumers

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem volume_upper_at_modified_scale_of_distanceToBoundary (p : W.Carrier) {w r ρ : ℝ}
    (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hdepth : ENNReal.ofReal (2 * ρ) < distanceToBoundary W g p)
    (hvol : ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g q (-((2 * ρ) ^ 2)⁻¹)) :
    (ballVolume g p (2 * ρ)).toReal / (2 * ρ) ^ 3 ≤
      (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w := by
  have hR : 0 < 2 * ρ := mul_pos (by norm_num) hρ
  have hκ : 0 ≤ ((2 * ρ) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hcross := localBishopGromov_real_cross_of_distanceToBoundary W g p hκ hr hrρ hdepth hsec
  rw [hvol, ENNReal.toReal_ofReal (mul_pos hw (pow_pos hr 3)).le,
    sectionalThree_model_at_inverse_radius hR] at hcross
  have hmodel := sectionalThree_euclidean_le_model hκ hr.le
  have hstep :
      ((ballVolume g p (2 * ρ)).toReal * euclideanUnitBallVolume 3) * r ^ 3 ≤
        ((2 * ρ) ^ 3 * modelVolume (-1) 3 1 * w) * r ^ 3 := by
    calc
      _ = (ballVolume g p (2 * ρ)).toReal *
          (euclideanUnitBallVolume 3 * r ^ 3) := by ring
      _ ≤ (ballVolume g p (2 * ρ)).toReal *
          modelVolume (-((2 * ρ) ^ 2)⁻¹) 3 r :=
        mul_le_mul_of_nonneg_left hmodel ENNReal.toReal_nonneg
      _ ≤ _ := by nlinarith only [hcross]
  have hcancel := (mul_le_mul_iff_left₀ (pow_pos hr 3)).mp hstep
  rw [sectionalThree_model_hyperbolic_integral] at hcancel
  apply (div_le_iff₀ (pow_pos hR 3)).mpr
  apply (mul_le_mul_iff_left₀ (euclideanUnitBallVolume_pos 3)).mp
  nlinarith only [hcancel]

theorem scaled_volume_upper_at_modified_scale_of_distanceToBoundary (p : W.Carrier)
    {w r ρ : ℝ} (hw : 0 < w) (hr : 0 < r) (hρ : 0 < ρ) (hrρ : r ≤ 2 * ρ)
    (hdepth : ENNReal.ofReal (2 * ρ) < distanceToBoundary W g p)
    (hvol : ballVolume g p r = ENNReal.ofReal (w * r ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p (2 * ρ),
      SectionalBoundedBelowAt g q (-((2 * ρ) ^ 2)⁻¹)) :
    (ballVolume (scaleMetric (ρ ^ 2)⁻¹ (inv_pos.mpr (sq_pos_of_pos hρ)) g) p 2).toReal ≤
      8 * (3 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) * w := by
  have hbound := volume_upper_at_modified_scale_of_distanceToBoundary W g p hw hr hρ hrρ hdepth
    hvol hsec
  rw [sectionalThree_rescaled_ballVolume g finrank_euclideanSpace_fin p hρ]
  apply (div_le_iff₀ (pow_pos hρ 3)).mpr
  have hR : 0 < 2 * ρ := mul_pos (by norm_num) hρ
  have hmul := (div_le_iff₀ (pow_pos hR 3)).mp hbound
  nlinarith only [hmul]

theorem volume_lower_at_modified_scale_of_distanceToBoundary (p : W.Carrier) {w u ρ : ℝ}
    (hw : 0 < w) (hu : 0 < u) (hρ : 0 < ρ) (hρu : ρ ≤ 2 * u)
    (hdepth : ENNReal.ofReal u < distanceToBoundary W g p)
    (hvol : ballVolume g p u = ENNReal.ofReal (w * u ^ 3))
    (hsec : ∀ q ∈ riemannianBallOf g p u, SectionalBoundedBelowAt g q (-(u ^ 2)⁻¹)) :
    0 < w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ∧
      w / (24 * ∫ t in (0 : ℝ)..1, Real.sinh t ^ 2) ≤ (ballVolume g p ρ).toReal / ρ ^ 3 := by
  have hI := sectionalThree_hyperbolic_integral_pos
  have hs : 0 < ρ / 2 := half_pos hρ
  have hsu : ρ / 2 ≤ u := by linarith
  have hκ : 0 ≤ (u ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hcross := localBishopGromov_real_cross_of_distanceToBoundary W g p hκ hs hsu hdepth hsec
  rw [hvol, ENNReal.toReal_ofReal (mul_pos hw (pow_pos hu 3)).le,
    sectionalThree_model_at_inverse_radius hu] at hcross
  have hmodel := sectionalThree_euclidean_le_model hκ hs.le
  have hmono : (ballVolume g p (ρ / 2)).toReal ≤ (ballVolume g p ρ).toReal :=
    ENNReal.toReal_mono (ballVolume_lt_top_of_compactSpace g p ρ).ne
      (ballVolume_mono g p (by linarith))
  have hM : 0 < modelVolume (-1) 3 1 :=
    modelVolume_pos (by norm_num) zero_lt_one ⟨zero_le_one, by norm_num⟩
  have hstep :
      u ^ 3 * (w * euclideanUnitBallVolume 3 * (ρ / 2) ^ 3) ≤
        u ^ 3 * (modelVolume (-1) 3 1 * (ballVolume g p ρ).toReal) := by
    calc
      _ = (w * u ^ 3) * (euclideanUnitBallVolume 3 * (ρ / 2) ^ 3) := by ring
      _ ≤ (w * u ^ 3) * modelVolume (-(u ^ 2)⁻¹) 3 (ρ / 2) :=
        mul_le_mul_of_nonneg_left hmodel (mul_pos hw (pow_pos hu 3)).le
      _ ≤ (u ^ 3 * modelVolume (-1) 3 1) * (ballVolume g p (ρ / 2)).toReal :=
        hcross
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left hmono (mul_pos (pow_pos hu 3) hM).le]
  have hcancel := (mul_le_mul_iff_right₀ (pow_pos hu 3)).mp hstep
  rw [sectionalThree_model_hyperbolic_integral] at hcancel
  refine ⟨div_pos hw (mul_pos (by norm_num) hI), ?_⟩
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hI) (pow_pos hρ 3)).mpr
  apply (mul_le_mul_iff_left₀ (euclideanUnitBallVolume_pos 3)).mp
  nlinarith only [hcancel]

end Consumers

end DifferentialGeometry.Geometry.Collapse
