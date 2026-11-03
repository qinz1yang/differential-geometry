module

public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovBoundaryBuffer
public import DifferentialGeometry.Geometry.Comparison.Volume.AllCentreVolume
public import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
public import DifferentialGeometry.Geometry.Metric.ConnectedComponentDistance
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Bundle

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

section Closed

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]

theorem localBishopGromov_cross_of_compact_three (g : SmoothRiemannianMetric ThreeModel X)
    (p : X) {κ s R : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hsR : s ≤ R)
    (hsec : ∀ q ∈ riemannianBallOf g p R, SectionalBoundedBelowAt g q (-κ)) :
    ballVolume g p R * ENNReal.ofReal (modelVolume (-κ) 3 s) ≤
      ENNReal.ofReal (modelVolume (-κ) 3 R) * ballVolume g p s := by
  have hR : 0 < R := hs.trans_le hsR
  have hρ : 0 < R + 1 := by linarith
  let U : Opens X :=
    ⟨riemannianBallOf g p (R + 1), isOpen_lt (continuous_riemannianEDist g p) continuous_const⟩
  have hpU : p ∈ U := by
    change riemannianEDistOf g p p < ENNReal.ofReal (R + 1)
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hcloU : riemannianClosedBallOf g p R ⊆ U := fun x hx =>
    lt_of_le_of_lt (show riemannianEDistOf g p x ≤ ENNReal.ofReal R from hx)
      ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith))
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen ThreeModel U.isOpen)
  have : ConnectedSpace U :=
    isConnected_iff_connectedSpace.mp (isPathConnected_riemannianBallOf g p hρ).isConnected
  have : Nonempty U := ⟨⟨p, hpU⟩⟩
  have hι : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (Subtype.val : U → X) :=
    isLocalDiffeomorph_subtype_val U
  let gU : SmoothRiemannianMetric ThreeModel U := localPullMetric g Subtype.val hι
  let K : Set U := Subtype.val ⁻¹' riemannianClosedBallOf g p R
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' riemannianClosedBallOf g p R))
    rw [Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x, hcloU hx⟩, rfl⟩)]
    exact (Geometry.Metric.isClosed_riemannianClosedBallOf g p R).isCompact
  obtain ⟨g', O, hg', hO, hKO, hg'O, -⟩ :=
    exists_riemannianMetricComplete_eqOn_of_isCompact (I := ThreeModel) gU hK
  let O' : Opens U := ⟨O, hO⟩
  have hF : IsLocalDiffeomorph ThreeModel ThreeModel ∞ (fun x : O' => (x : U).val) :=
    isLocalDiffeomorph_comp hι (isLocalDiffeomorph_subtype_val (I := ThreeModel) O')
  let Ψ : PartialDiffeomorph ThreeModel ThreeModel U X ∞ :=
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
  exact localBishopGromov_cross_of_isometricOn g g' hg' finrank_euclideanSpace_fin Ψ.symm
    hmetric p hκ hs hsR hball hsec

end Closed

theorem _root_.DifferentialGeometry.Geometry.Riemannian.VolumeComparison.all_centre_volume_lower_bound_of_seed_explicit {r₀ w Λ R a : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hΛ : 0 ≤ Λ) (hR : r₀ ≤ R) (ha : 0 < a) (haR : a ≤ R) :
    0 < w * r₀ ^ 3 * modelVolume (-Λ) 3 a / (a ^ 3 * modelVolume (-Λ) 3 (2 * R)) ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X),
        ENNReal.ofReal (w * r₀ ^ 3) ≤
            Integral.Measure.riemannianVolumeMeasure ThreeModel X g (riemannianBallOf g p r₀) →
        (∀ y ∈ riemannianBallOf g p (3 * R), SectionalBoundedBelowAt g y (-Λ)) →
        ∀ x ∈ riemannianClosedBallOf g p R,
          ENNReal.ofReal
              (w * r₀ ^ 3 * modelVolume (-Λ) 3 a / (a ^ 3 * modelVolume (-Λ) 3 (2 * R)) *
                a ^ 3) ≤
            Integral.Measure.riemannianVolumeMeasure ThreeModel X g (riemannianBallOf g x a) := by
  have hRpos : 0 < R := hr₀.trans_le hR
  have hm : ∀ r : ℝ, 0 < r → 0 < modelVolume (-Λ) 3 r := fun r hr =>
    modelVolume_pos (by norm_num) hr
      ⟨hr.le, fun hpos => (not_lt_of_ge (neg_nonpos.mpr hΛ) hpos).elim⟩
  have hma := hm a ha
  have hm2R := hm (2 * R) (by linarith)
  refine ⟨by positivity, ?_⟩
  intro X _ _ _ _ _ g p hseed hsec x hx
  let : Bundle.RiemannianBundle (fun y : X ↦ TangentSpace ThreeModel y) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun y : X ↦ TangentSpace ThreeModel y) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  have : T3Space X := by
    let := Manifold.metrizableSpace ThreeModel X
    infer_instance
  let : EMetricSpace X := inducedEMetricSpace g
  let : IsRiemannianManifold ThreeModel X := inducedEMetricSpace_isRiemannianManifold g
  let : CompleteSpace X := complete_of_compact
  let : NeZero (Module.finrank ℝ ThreeSpace) :=
    ⟨by rw [finrank_euclideanSpace_fin]; norm_num⟩
  have hgX : RiemannianMetricComplete g := RiemannianMetricComplete.of_compact g
  let C : TopologicalSpace.Opens X := connectedComponentOpen (I := ThreeModel) x
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := ThreeModel) x
  let : SigmaCompactSpace C := (isClosed_connectedComponent (x := x)).sigmaCompactSpace
  have hxle : riemannianEDistOf g p x ≤ ENNReal.ofReal R := hx
  have hxle' : riemannianEDistOf g x p ≤ ENNReal.ofReal R := by
    rwa [riemannianEDistOf_comm]
  have hpC : p ∈ C := by
    apply DifferentialGeometry.Geometry.Metric.edistOf_ball_subset_connCompOpen g x (R + 1)
    calc riemannianEDistOf g x p ≤ ENNReal.ofReal R := by
          rw [riemannianEDistOf_comm]
          exact hxle
      _ < ENNReal.ofReal (R + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  let pC : C := ⟨p, hpC⟩
  let xC : C := ⟨x, mem_connectedComponent⟩
  let gC : SmoothRiemannianMetric ThreeModel C := g.restrictOpen C
  let : Bundle.RiemannianBundle (fun y : C ↦ TangentSpace ThreeModel y) :=
    ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle ThreeSpace (fun y : C ↦ TangentSpace ThreeModel y) :=
    ⟨gC.inner, gC.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : EMetricSpace C := inducedEMetricSpace gC
  let : PseudoEMetricSpace C := (inducedEMetricSpace gC).toPseudoEMetricSpace
  let : UniformSpace C := PseudoEMetricSpace.toUniformSpace
  let : IsRiemannianManifold ThreeModel C := inducedEMetricSpace_isRiemannianManifold gC
  have hgC : RiemannianMetricComplete gC :=
    DifferentialGeometry.Geometry.Metric.riemannianMetricComplete_restrictOpen_connCompOpen g x hgX
  let : CompleteSpace C := hgC.complete
  have hEnormC : IsMetricNorm (I := ThreeModel) gC := isMetricNorm_of_riemannianBundle gC
  have hball (q : C) (r : ℝ) :
      (Subtype.val : C → X) ⁻¹' riemannianBallOf g (q : X) r =
        riemannianBallOf gC q r := by
    ext z
    change riemannianEDistOf g (q : X) (z : X) < ENNReal.ofReal r ↔
      riemannianEDistOf gC q z < ENNReal.ofReal r
    rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g x q z]
  have hvolume (q : C) (r : ℝ) (hsub : riemannianBallOf g (q : X) r ⊆ C) :
      DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ballVolume gC q r =
        DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ballVolume g (q : X) r := by
    let : MeasurableSpace X := borel X
    let : BorelSpace X := ⟨rfl⟩
    have hmv := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_restrictOpen_preimage_of_subset g C
      (isOpen_riemannianBallOf g (q : X) r).measurableSet hsub
    change (Integral.Measure.riemannianVolumeMeasure ThreeModel C gC) (riemannianBallOf gC q r) =
      (Integral.Measure.riemannianVolumeMeasure ThreeModel X g) (riemannianBallOf g (q : X) r)
    rw [← hball q r]
    exact hmv
  have hsub_p (r : ℝ) (hr0 : 0 ≤ r) (hr : r ≤ 2 * R) :
      riemannianBallOf g p r ⊆ C := by
    intro y hy
    apply DifferentialGeometry.Geometry.Metric.edistOf_ball_subset_connCompOpen g x (3 * R + 1)
    calc riemannianEDistOf g x y ≤
          riemannianEDistOf g x p + riemannianEDistOf g p y :=
          riemannianEDistOf_triangle g x p y
      _ < ENNReal.ofReal R + ENNReal.ofReal r :=
          ENNReal.add_lt_add_of_le_of_lt
            (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hxle') hxle' hy
      _ = ENNReal.ofReal (R + r) := (ENNReal.ofReal_add hRpos.le hr0).symm
      _ ≤ ENNReal.ofReal (3 * R + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  have hsub_x (r : ℝ) : riemannianBallOf g x r ⊆ C :=
    DifferentialGeometry.Geometry.Metric.edistOf_ball_subset_connCompOpen g x r
  have hseedC : ENNReal.ofReal (w * r₀ ^ Module.finrank ℝ ThreeSpace) ≤
      DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ballVolume gC pC r₀ := by
    rw [hvolume pC r₀ (hsub_p r₀ hr₀.le (by linarith)), finrank_euclideanSpace_fin]
    simpa only [DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ballVolume,
      riemannianBallOf, riemannianEDistOf] using hseed
  have hRicC : ∀ q ∈ riemannianBallOf gC pC (3 * R),
      ∀ v : TangentSpace ThreeModel q,
      ((((Module.finrank ℝ ThreeSpace - 1 : ℕ) : ℝ) * (-Λ)) * gC.inner q v v) ≤
        ricciTensor gC q v v := by
    intro q hq v
    have hq' : (q : X) ∈ riemannianBallOf g p (3 * R) := by
      change riemannianEDistOf g p (q : X) < ENNReal.ofReal (3 * R)
      change riemannianEDistOf gC pC q < ENNReal.ofReal (3 * R) at hq
      rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g x pC q] at hq
      exact hq
    have hv := ricci_lower_of_sectionalBoundedBelowAt g (q : X) (hsec (q : X) hq')
      (mfderiv ThreeModel ThreeModel (Subtype.val : C → X) q v)
    rw [SmoothRiemannianMetric.restrictOpen_inner, ricciTensor_restrictOpen]
    simpa only [mfderiv_subtype_val_apply] using hv
  have hmain :=
    DifferentialGeometry.Geometry.Riemannian.VolumeComparison.all_centre_volume_lower_of_seed
      (E := ThreeSpace) (I := ThreeModel) (M := C) gC hEnormC pC
      (K := -Λ) (r₀ := r₀) (w := w) (R := R) (a := a)
      (neg_nonpos.mpr hΛ) hr₀ hw hR ha haR hseedC hRicC
  have hxC : xC ∈ riemannianClosedBallOf gC pC R := by
    change riemannianEDistOf gC pC xC ≤ ENNReal.ofReal R
    rw [DifferentialGeometry.Geometry.Metric.edistOf_restrictOpen_connCompOpen g x pC xC]
    exact hxle
  have hxmain := hmain xC hxC
  rw [finrank_euclideanSpace_fin] at hxmain
  rw [hvolume xC a (hsub_x a)] at hxmain
  have hcoef : w * r₀ ^ 3 * modelVolume (-Λ) 3 a /
      modelVolume (-Λ) 3 (2 * R) =
      w * r₀ ^ 3 * modelVolume (-Λ) 3 a /
        (a ^ 3 * modelVolume (-Λ) 3 (2 * R)) * a ^ 3 := by
    field_simp [ha.ne']
  rw [← hcoef]
  simpa only [DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ballVolume,
    riemannianBallOf, riemannianEDistOf] using hxmain
theorem _root_.DifferentialGeometry.Geometry.Riemannian.VolumeComparison.all_centre_volume_lower_bound_of_seed {r₀ w Λ R a : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hΛ : 0 ≤ Λ) (hR : r₀ ≤ R) (ha : 0 < a) (haR : a ≤ R) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [T2Space X] [CompactSpace X]
        (g : SmoothRiemannianMetric ThreeModel X) (p : X),
        ENNReal.ofReal (w * r₀ ^ 3) ≤
            Integral.Measure.riemannianVolumeMeasure ThreeModel X g (riemannianBallOf g p r₀) →
        (∀ y ∈ riemannianBallOf g p (3 * R),
          DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelowAt g y (-Λ)) →
        ∀ x ∈ riemannianClosedBallOf g p R,
          ENNReal.ofReal (κ * a ^ 3) ≤
            Integral.Measure.riemannianVolumeMeasure ThreeModel X g (riemannianBallOf g x a) :=
  ⟨_, (all_centre_volume_lower_bound_of_seed_explicit.{u} hr₀ hw hΛ hR ha haR).1,
    (all_centre_volume_lower_bound_of_seed_explicit.{u} hr₀ hw hΛ hR ha haR).2⟩

end FILL910
