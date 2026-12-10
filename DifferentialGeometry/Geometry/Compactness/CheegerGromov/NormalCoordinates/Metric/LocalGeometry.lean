module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Extension
public import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype
public import DifferentialGeometry.Geometry.Geodesic.Naturality.OpenSubtype
public import DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross

@[expose] public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric


open Set TopologicalSpace
open scoped _root_.Manifold ContDiff _root_.Topology

open DifferentialGeometry.Geometry.Exponential.GaussLemma
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

def normalQuarter
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Opens E := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ⟨Metric.ball (0 : E)
    (expMapC2Radius (I := I) Y.metric x / 4), Metric.isOpen_ball⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem normalQuarter_sub
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    (normalQuarter (I := I) Y x : Set E) ⊆
      (normalExpPD (I := I) Y x).source := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  rw [normalExpPD_source]
  exact normalInner_sub (I := I) Y x

def normalQuarterImage
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Opens Y.M := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  exact ⟨(normalExpPD (I := I) Y x : E → Y.M) ''
      (normalQuarter (I := I) Y x : Set E),
    image_opens_isOpen (normalExpPD (I := I) Y x)
      (normalQuarter_sub (I := I) Y x)⟩

noncomputable def normalQuarterDiffeo
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    Diffeomorph 𝓘(Real, E) I (normalQuarter (I := I) Y x)
      (normalQuarterImage (I := I) Y x) (∞ : WithTop ℕ∞) := by
  letI : TopologicalSpace Y.M := Y.topology
  letI : ChartedSpace H Y.M := Y.charted
  letI : IsManifold I ∞ Y.M := Y.smooth
  letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  unfold normalQuarterImage
  exact DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo (normalExpPD (I := I) Y x)
    (normalQuarter_sub (I := I) Y x)

omit [NeZero (Module.finrank ℝ E)] in
theorem normalQuarterImageSigma
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    SigmaCompactSpace (normalQuarterImage (I := I) Y x) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
    (letI := (normalQuarter (I := I) Y x).2.locallyCompactSpace;
      sigmaCompactSpace_of_locallyCompact_secondCountable)
  apply isSigmaCompact_univ_iff.mp
  have hrange : Set.range (normalQuarterDiffeo (I := I) Y x :
      normalQuarter (I := I) Y x → normalQuarterImage (I := I) Y x) =
      Set.univ := Set.range_eq_univ.mpr
        (normalQuarterDiffeo (I := I) Y x).surjective
  rw [← hrange]
  exact isSigmaCompact_range (normalQuarterDiffeo (I := I) Y x).continuous

omit [NeZero (Module.finrank ℝ E)] in
theorem quarterDiffeo_apply
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : normalQuarter (I := I) Y x) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ((normalQuarterDiffeo (I := I) Y x z :
      normalQuarterImage (I := I) Y x) : Y.M) =
      expMapDiffeo (I := I) Y.metric x (z : E) := by
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem quarterDiffeo_mfd
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (z : normalQuarter (I := I) Y x) (v : E) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    mfderiv 𝓘(Real, E) I
        (normalQuarterDiffeo (I := I) Y x :
          normalQuarter (I := I) Y x → normalQuarterImage (I := I) Y x) z
        ((tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) z).symm v) =
      mfderiv 𝓘(Real, E) I
        (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E)
        ((tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) (z : E)).symm v) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  have h := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo
    (normalExpPD (I := I) Y x) (normalQuarter_sub (I := I) Y x) z
      ((tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v)
  exact h

omit [FiniteDimensional Real E] [CompleteSpace E]
  [NeZero (Module.finrank Real E)] in
private theorem metric_ext
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(Real, E) ∞ M]
    {g g' : SmoothRiemannianMetric 𝓘(Real, E) M}
    (h : ∀ (z : M) (v w : E),
      g.inner z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm v)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm w) =
        g'.inner z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm v)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm w)) : g = g' := by
  obtain ⟨i₁, s₁, p₁, b₁, c₁⟩ := g
  obtain ⟨i₂, s₂, p₂, b₂, c₂⟩ := g'
  have hi : i₁ = i₂ :=
    funext fun z => ContinuousLinearMap.ext fun v =>
      ContinuousLinearMap.ext fun w => by
        simpa using h z
          (tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z v)
          (tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z w)
  subst hi
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem normalTotal_quarter
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
      (letI := (normalQuarter (I := I) Y x).2.locallyCompactSpace;
        sigmaCompactSpace_of_locallyCompact_secondCountable)
    letI : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
      normalQuarterImageSigma (I := I) Y x
    (normalTotal (I := I) Y x).restrictOpen (I := 𝓘(Real, E))
        (normalQuarter (I := I) Y x) =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (Y.metric.restrictOpen (I := I) (normalQuarterImage (I := I) Y x))
        (normalQuarterDiffeo (I := I) Y x) := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
    (letI := (normalQuarter (I := I) Y x).2.locallyCompactSpace;
      sigmaCompactSpace_of_locallyCompact_secondCountable)
  let : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
    normalQuarterImageSigma (I := I) Y x
  apply metric_ext (M := normalQuarter (I := I) Y x)
  intro z v w
  have hv : (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v) =
        (tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) (z : E)).symm v := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) (z : E)).injective
    simp only [      tangentSpaceModelContinuousLinearEquiv_symm_apply]
  have hw : (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm w) =
        (tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) (z : E)).symm w := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) (z : E)).injective
    simp only [      tangentSpaceModelContinuousLinearEquiv_symm_apply]
  rw [SmoothRiemannianMetric.restrictOpen_inner,
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  rw [quarterDiffeo_apply, quarterDiffeo_mfd, quarterDiffeo_mfd]
  calc
    _ = normalCoordMetric (I := I) Y x (z : E) v w := by
      have hinner :
          (normalTotal (I := I) Y x).inner (z : E)
              (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
                (tangentSpaceModelContinuousLinearEquiv
                  (I := modelWithCornersSelf Real E) z).symm v)
              (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
                (tangentSpaceModelContinuousLinearEquiv
                  (I := modelWithCornersSelf Real E) z).symm w) =
            (normalTotal (I := I) Y x).inner (z : E)
              ((tangentSpaceModelContinuousLinearEquiv
                (I := modelWithCornersSelf Real E) (z : E)).symm v)
              ((tangentSpaceModelContinuousLinearEquiv
                (I := modelWithCornersSelf Real E) (z : E)).symm w) := by
        rw [hv, hw]
      exact hinner.trans (normalTotal_inner (I := I) Y x (z : E) z.2 v w)
    _ = _ := normal_coord_metric_apply (I := I) Y x (z : E) v w

omit [NeZero (Module.finrank ℝ E)] in
theorem normal_cov_map
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
      (letI := (normalQuarter (I := I) Y x).2.locallyCompactSpace;
        sigmaCompactSpace_of_locallyCompact_secondCountable)
    letI : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
      normalQuarterImageSigma (I := I) Y x
    ∀ (V : ContMDiffSection 𝓘(Real, E) E (∞ : WithTop ℕ∞)
          (TangentSpace 𝓘(Real, E) : E → Type _))
      (Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
          (TangentSpace I : Y.M → Type _))
      (z : normalQuarter (I := I) Y x) (v : E),
    (fun y : normalQuarterImage (I := I) Y x =>
        DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection (I := I)
          (normalQuarterImage (I := I) Y x) Z y) =ᶠ[
      nhds (normalQuarterDiffeo (I := I) Y x z)]
      (fun y : normalQuarterImage (I := I) Y x =>
        DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross
          (I := 𝓘(Real, E)) (J := I)
          (normalQuarterDiffeo (I := I) Y x)
          (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
            (I := 𝓘(Real, E)) (normalQuarter (I := I) Y x) V) y) →
    mfderiv 𝓘(Real, E) I
        (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E)
        (((DifferentialGeometry.Geometry.Curvature.metricCov (I := 𝓘(Real, E))
          (M := E) (normalTotal (I := I) Y x)).toFun
          (fun u : E => V u) (z : E))
          (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
            (tangentSpaceModelContinuousLinearEquiv
              (I := modelWithCornersSelf Real E) z).symm v)) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := Y.M) Y.metric).toFun
        (fun y : Y.M => Z y)
        (expMapDiffeo (I := I) Y.metric x (z : E)))
        (mfderiv 𝓘(Real, E) I
          (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E)
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) (z : E)).symm v)) := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
    (letI := (normalQuarter (I := I) Y x).2.locallyCompactSpace;
      sigmaCompactSpace_of_locallyCompact_secondCountable)
  let : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
    normalQuarterImageSigma (I := I) Y x
  intro V Z z v hEq
  let U := normalQuarter (I := I) Y x
  let W := normalQuarterImage (I := I) Y x
  let Phi := normalQuarterDiffeo (I := I) Y x
  let VU := DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
    (I := 𝓘(Real, E)) U V
  let PW := DifferentialGeometry.Geometry.Curvature.pushFwdSectionCross
    (I := 𝓘(Real, E)) (J := I) Phi VU
  have hres := DifferentialGeometry.Geometry.Curvature.metricCov_restrictOpen_globalSection
    (I := 𝓘(Real, E)) (normalTotal (I := I) Y x) U V z
      ((tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v)
  rw [normalTotal_quarter (I := I) Y x] at hres
  have hpull := DifferentialGeometry.Geometry.Curvature.metricCov_pullbackCross
    (I := 𝓘(Real, E)) (J := I)
    (Y.metric.restrictOpen (I := I) W) Phi VU z
      ((tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm v)
  have hfield :
      (DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := W)
        (Y.metric.restrictOpen (I := I) W)).toFun
          (DifferentialGeometry.Geometry.Curvature.restrictOpenTangentField (I := I) W
            (fun y : Y.M => Z y)) (Phi z) =
        (DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := W)
          (Y.metric.restrictOpen (I := I) W)).toFun
            (fun y : W => PW y) (Phi z) := by
    apply DifferentialGeometry.Geometry.Curvature.metricCov_congr_nhds
      (I := I) (M := W) (Y.metric.restrictOpen (I := I) W)
      (DifferentialGeometry.Geometry.Curvature.mdiffAt_restrictOpen_section (I := I) W Z (Phi z))
      (PW.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    change (fun y : W =>
        DifferentialGeometry.Geometry.Curvature.restrictOpenTangentSection
          (I := I) W Z y) =ᶠ[𝓝 (Phi z)] (fun y : W => PW y) at hEq
    exact hEq
  have htgt := DifferentialGeometry.Geometry.Curvature.metricCov_restrictOpen_globalSection
    (I := I) Y.metric W Z (Phi z)
      (mfderiv 𝓘(Real, E) I (Phi : U → W) z
        ((tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) z).symm v))
  have htoAmbient :
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := W)
          (Y.metric.restrictOpen (I := I) W)).toFun
        (fun y : W => PW y) (Phi z))
        (mfderiv 𝓘(Real, E) I (Phi : U → W) z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm v)) =
      ((DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := Y.M) Y.metric).toFun
        (fun y : Y.M => Z y) (Phi z : Y.M))
        (mfderiv 𝓘(Real, E) I (Phi : U → W) z
          ((tangentSpaceModelContinuousLinearEquiv
            (I := modelWithCornersSelf Real E) z).symm v)) := by
    rw [← hfield]
    exact htgt
  have hpbAmbient := htoAmbient
  rw [← hpull] at hpbAmbient
  let c : TangentSpace (modelWithCornersSelf Real E) (z : E) :=
    ((DifferentialGeometry.Geometry.Curvature.metricCov
      (I := modelWithCornersSelf Real E)
      (M := E) (normalTotal (I := I) Y x)).toFun
      (fun u : E => V u) (z : E))
      (show TangentSpace (modelWithCornersSelf Real E) (z : E) from
        (tangentSpaceModelContinuousLinearEquiv
          (I := modelWithCornersSelf Real E) z).symm v)
  let cm : E := show E from c
  have hcz :
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) z).symm cm =
        (show TangentSpace (modelWithCornersSelf Real E) z from c) := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) z).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change cm = (show E from c)
    rfl
  have hcbase :
      (tangentSpaceModelContinuousLinearEquiv
        (I := modelWithCornersSelf Real E) (z : E)).symm cm = c := by
    apply (tangentSpaceModelContinuousLinearEquiv
      (I := modelWithCornersSelf Real E) (z : E)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change cm = (show E from c)
    rfl
  have hresC := hres
  change _ = (show TangentSpace (modelWithCornersSelf Real E) z from c) at hresC
  have hleftRaw := quarterDiffeo_mfd (I := I) Y x z cm
  have hleft :
      mfderiv (modelWithCornersSelf Real E) I
          (normalQuarterDiffeo (I := I) Y x :
            normalQuarter (I := I) Y x → normalQuarterImage (I := I) Y x) z
          (show TangentSpace (modelWithCornersSelf Real E) z from c) =
        mfderiv (modelWithCornersSelf Real E) I
          (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E) c := by
    rw [hcz, hcbase] at hleftRaw
    exact hleftRaw
  have hdir := quarterDiffeo_mfd (I := I) Y x z v
  have hbase := quarterDiffeo_apply (I := I) Y x z
  change mfderiv (modelWithCornersSelf Real E) I
      (fun u : E ↦ expMapDiffeo (I := I) Y.metric x u) (z : E) c = _
  rw [← hleft, ← hresC, ← hdir, ← hbase]
  exact hpbAmbient

omit [NeZero (Module.finrank ℝ E)] in
theorem normalGeo_map
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x : Y.M)
    (gamma : Real → E) (s : Set Real) (hs : IsOpen s)
    (hmem : ∀ t ∈ s, gamma t ∈ (normalQuarter (I := I) Y x : Set E))
    (hgamma : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) ∞ gamma s)
    (hgeo : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn (I := 𝓘(Real, E))
      (normalTotal (I := I) Y x) gamma s) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn (I := I) Y.metric
      (fun t ↦ expMapDiffeo (I := I) Y.metric x (gamma t)) s := by
  classical
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : SigmaCompactSpace (normalQuarter (I := I) Y x) :=
    (letI := (normalQuarter (I := I) Y x).2.locallyCompactSpace;
      sigmaCompactSpace_of_locallyCompact_secondCountable)
  let : SigmaCompactSpace (normalQuarterImage (I := I) Y x) :=
    normalQuarterImageSigma (I := I) Y x
  let z0 : normalQuarter (I := I) Y x := ⟨0, by
    change (0 : E) ∈ Metric.ball (0 : E)
      (expMapC2Radius (I := I) Y.metric x / 4)
    rw [Metric.mem_ball, dist_self]
    exact div_pos (expMapC2Radius_pos (I := I) Y.metric x) (by norm_num)⟩
  let gammaQ : Real → normalQuarter (I := I) Y x := fun t ↦
    if ht : t ∈ s then ⟨gamma t, hmem t ht⟩ else z0
  have hval : ∀ t ∈ s, (gammaQ t : E) = gamma t := by
    intro t ht
    simp only [gammaQ, dite_eq_left ht]
  have hbaseSmooth : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) ∞
      (fun t ↦ (gammaQ t : E)) s :=
    hgamma.congr hval
  have hqSmooth : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) ∞ gammaQ s := by
    intro t ht
    exact (codRestr_contMDiffAt (I := 𝓘(Real, Real)) (J := 𝓘(Real, E))
      (V := normalQuarter (I := I) Y x) (f := fun r ↦ (gammaQ r : E))
      (fun r ↦ (gammaQ r).2)
      ((hbaseSmooth t ht).contMDiffAt (hs.mem_nhds ht))).contMDiffWithinAt
  have hqGeoAmbient : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn
      (I := 𝓘(Real, E)) (normalTotal (I := I) Y x)
      (fun t ↦ (gammaQ t : E)) s := by
    intro t ht
    have hev : (fun r ↦ (gammaQ r : E)) =ᶠ[nhds t] gamma :=
      (Set.EqOn.eventuallyEq_of_mem hval (hs.mem_nhds ht))
    exact DifferentialGeometry.Geometry.Geodesic.Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (hval t ht) hev (hgeo t ht)
  have hqGeoRestr : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn
      (I := 𝓘(Real, E))
      ((normalTotal (I := I) Y x).restrictOpen (I := 𝓘(Real, E))
        (normalQuarter (I := I) Y x)) gammaQ s :=
    (DifferentialGeometry.Geometry.Geodesic.Naturality.geodesicOn_open_iff
      (I := 𝓘(Real, E)) (normalTotal (I := I) Y x)
      (normalQuarter (I := I) Y x) gammaQ s).2 hqGeoAmbient
  rw [normalTotal_quarter (I := I) Y x] at hqGeoRestr
  have hmapRestr := DifferentialGeometry.Geometry.Geodesic.Naturality.geodesicOn_mapLocal
    (I := 𝓘(Real, E)) (J := I)
    (Y.metric.restrictOpen (I := I) (normalQuarterImage (I := I) Y x))
    (normalQuarterDiffeo (I := I) Y x) gammaQ s hs hqSmooth hqGeoRestr
  have hmapAmbient : DifferentialGeometry.Geometry.Geodesic.Equation.IsGeodesicOn (I := I)
      Y.metric
      (fun t ↦ ((normalQuarterDiffeo (I := I) Y x (gammaQ t) :
        normalQuarterImage (I := I) Y x) : Y.M)) s :=
    (DifferentialGeometry.Geometry.Geodesic.Naturality.geodesicOn_open_iff (I := I) Y.metric
      (normalQuarterImage (I := I) Y x)
      (fun t ↦ normalQuarterDiffeo (I := I) Y x (gammaQ t)) s).1 hmapRestr
  intro t ht
  have hev : (fun r ↦ expMapDiffeo (I := I) Y.metric x (gamma r)) =ᶠ[nhds t]
      (fun r ↦ ((normalQuarterDiffeo (I := I) Y x (gammaQ r) :
        normalQuarterImage (I := I) Y x) : Y.M)) := by
    filter_upwards [hs.mem_nhds ht] with r hr
    rw [← hval r hr]
    exact (quarterDiffeo_apply (I := I) Y x (gammaQ r)).symm
  exact DifferentialGeometry.Geometry.Geodesic.Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at
    hev.self_of_nhds hev (hmapAmbient t ht)


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric
