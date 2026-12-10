module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.NormalCoordinates.TransitionBounds
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.ChartFamily
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Proper
public import DifferentialGeometry.Geometry.Comparison.Convexity.Geodesic
import all DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds

public section


set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates


open _root_.Bundle _root_.Manifold Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Geometry.Comparison.Convexity
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates

variable {E : Type uE} [NormedAddCommGroup E]
variable [NormedSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] in
theorem normal_transition_dist_le
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I)) (x y : Y.M)
    {U V : Set E}
    (hx : NormalCoordinates.Metric.NormalCoordMetricEquivOn (I := I) Y x U)
    (hy : NormalCoordinates.Metric.NormalCoordMetricEquivOn (I := I) Y y V) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    ∀ {u v : E},
      (∀ z ∈ segment Real u v,
        z ∈ (expMapDiffeo (I := I) Y.metric x).source) →
      (∀ z ∈ segment Real u v,
        expMapDiffeo (I := I) Y.metric x z ∈
          (normalChartAt (I := I) Y.metric y).source) →
      segment Real u v ⊆ U →
      Set.MapsTo (NormalCoordinates.Metric.normalTransition (I := I) Y x y)
        (segment Real u v) V →
      dist (NormalCoordinates.Metric.normalTransition (I := I) Y x y u)
          (NormalCoordinates.Metric.normalTransition (I := I) Y x y v) ≤ 2 * dist u v := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  intro u v hsrc htgt hU hV
  let T := NormalCoordinates.Metric.normalTransition (I := I) Y x y
  have hdiff : ∀ z ∈ segment Real u v, DifferentiableAt Real T z := by
    intro z hz
    have hdx : MDifferentiableAt 𝓘(Real, E) I
        (expMapDiffeo (I := I) Y.metric x) z :=
      ((expMapDiffeo (I := I) Y.metric x).contMDiffOn_toFun.mdifferentiableOn
        one_ne_zero z (hsrc z hz)).mdifferentiableAt
          ((expMapDiffeo (I := I) Y.metric x).open_source.mem_nhds (hsrc z hz))
    have hcy : MDifferentiableAt I 𝓘(Real, E)
        (normalChartAt (I := I) Y.metric y)
        (expMapDiffeo (I := I) Y.metric x z) :=
      ((normalChartAt (I := I) Y.metric y).contMDiffOn_toFun.mdifferentiableOn
        one_ne_zero _ (htgt z hz)).mdifferentiableAt
          ((normalChartAt (I := I) Y.metric y).open_source.mem_nhds (htgt z hz))
    apply mdifferentiableAt_iff_differentiableAt.mp
    change MDifferentiableAt 𝓘(Real, E) 𝓘(Real, E)
      ((normalChartAt (I := I) Y.metric y).toPartialEquiv ∘
        (expMapDiffeo (I := I) Y.metric x).toPartialEquiv) z
    exact hcy.comp z hdx
  have hbound : ∀ z ∈ segment Real u v, ‖fderiv Real T z‖ ≤ 2 := by
    intro z hz
    exact BoundedGeometry.NormalCoordinates.normal_fderiv_le_two (I := I) Y x y hx hy
      (hsrc z hz) (htgt z hz) (hU hz) (hV hz)
  have hmean := (convex_segment u v).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound (left_mem_segment Real u v) (right_mem_segment Real u v)
  calc
    dist (NormalCoordinates.Metric.normalTransition (I := I) Y x y u)
        (NormalCoordinates.Metric.normalTransition (I := I) Y x y v) =
        ‖T v - T u‖ := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ 2 * ‖v - u‖ := hmean
    _ = 2 * dist u v := by rw [← dist_eq_norm, dist_comm]

section ProviderDistance

variable {F : Type uE} [NormedAddCommGroup F] [InnerProductSpace Real F]
variable [FiniteDimensional Real F] [CompleteSpace F]
variable [NeZero (Module.finrank Real F)]
variable {H' : Type uH} [TopologicalSpace H']
variable {J : ModelWithCorners Real F H'} [J.Boundaryless]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ F)] in
omit [CompleteSpace F] [J.Boundaryless] in
theorem hom_dist_le
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := J))
    (P : CheegerGromov.Pointed.Metric.ProperMetricOn (I := J) Y) {c : Y.M} :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H' Y.M := Y.charted
    letI : IsManifold J ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := P.ms
    ∀ (chi : Exponential.NormalBall.NormalBallChart (I := J) c) {U : Set F},
      chi.MetricEquivOn Y.metric U →
      U ⊆ chi.hom.source →
      ∀ {u v : F}, segment Real u v ⊆ U →
        dist (chi.hom u) (chi.hom v) ≤ Real.sqrt 2 * dist u v := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H' Y.M := Y.charted
  let : IsManifold J ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  intro chi U h hUsrc u v hseg
  let : RiemannianBundle (fun y : Y.M => TangentSpace J y) :=
    ⟨Y.metric.toRiemannianMetric⟩
  let eta := ContinuousAffineMap.lineMap (R := Real) u v
  let gamma : Real → Y.M := chi.hom ∘ eta
  have hetaU : MapsTo eta (Set.Icc (0 : Real) 1) U := by
    intro t ht
    apply hseg
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have hetaSource : MapsTo eta (Set.Icc (0 : Real) 1) chi.hom.source :=
    fun _ ht => hUsrc (hetaU ht)
  have hetaSmooth : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, F) 1 eta
      (Set.Icc (0 : Real) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact eta.contDiff.contDiffOn
  have hgammaSmooth : ContMDiffOn 𝓘(Real, Real) J 1 gamma
      (Set.Icc (0 : Real) 1) :=
    chi.hom.contMDiffOn.comp hetaSmooth hetaSource
  have hgammaZero : gamma 0 = chi.hom u := by
    simp only [gamma, Function.comp_apply, eta,
      ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_zero]
  have hgammaOne : gamma 1 = chi.hom v := by
    simp only [gamma, Function.comp_apply, eta,
      ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_one]
  have hpoint : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖mfderiv 𝓘(Real, Real) J gamma t 1‖ₑ ≤
        ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
    intro t ht
    have heDiff : MDifferentiableAt 𝓘(Real, F) J chi.hom (eta t) :=
      chi.hom.mdifferentiableAt one_ne_zero (hetaSource ht)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, F) eta t := by
      rw [mdifferentiableAt_iff_differentiableAt]
      exact eta.differentiableAt
    have hchain : mfderiv 𝓘(Real, Real) J gamma t 1 =
        mfderiv 𝓘(Real, F) J chi.hom (eta t)
          (mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t 1) := by
      rw [show gamma = chi.hom ∘ eta from rfl,
        mfderiv_comp t heDiff hetaDiff]
      rfl
    have hetaDeriv : mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t 1 = v - u := by
      rw [mfderiv_eq_fderiv]
      rw [eta.fderiv]
      change ((AffineMap.lineMap u v).linear : Real →ₗ[Real] F) 1 = v - u
      rw [AffineMap.lineMap_linear]
      simp
    rw [hchain, hetaDeriv, ← ofReal_norm,
      norm_eq_sqrt_real_inner]
    refine ENNReal.ofReal_le_ofReal ?_
    have hub := (h (eta t) (hetaU ht) (v - u)).2
    calc
      Real.sqrt (Y.metric.inner (chi.hom (eta t))
          (mfderiv 𝓘(Real, F) J chi.hom (eta t) (v - u))
          (mfderiv 𝓘(Real, F) J chi.hom (eta t) (v - u))) =
          Real.sqrt (chi.metric Y.metric (eta t) (v - u) (v - u)) := by
            rw [chi.metric_apply]
      _ ≤ Real.sqrt (2 * ‖v - u‖ ^ 2) := Real.sqrt_le_sqrt hub
      _ = Real.sqrt 2 * dist u v := by
        rw [Real.sqrt_mul (by norm_num : (0 : Real) ≤ 2),
          Real.sqrt_sq (norm_nonneg (v - u)), dist_eq_norm, norm_sub_rev]
  have hriem : Manifold.riemannianEDist J (chi.hom u) (chi.hom v) ≤
      ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
    have hpath : Manifold.riemannianEDist J (chi.hom u) (chi.hom v) ≤
        Manifold.pathELength J gamma 0 1 :=
      Manifold.riemannianEDist_le_pathELength hgammaSmooth hgammaZero
        hgammaOne zero_le_one
    refine hpath.trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    calc
      ∫⁻ t in Set.Icc (0 : Real) 1,
          ‖mfderiv 𝓘(Real, Real) J gamma t 1‖ₑ ≤
          ∫⁻ _ in Set.Icc (0 : Real) 1,
            ENNReal.ofReal (Real.sqrt 2 * dist u v) :=
        MeasureTheory.setLIntegral_mono' measurableSet_Icc hpoint
      _ = ENNReal.ofReal (Real.sqrt 2 * dist u v) *
          MeasureTheory.volume (Set.Icc (0 : Real) 1) :=
        MeasureTheory.setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
        rw [Real.volume_Icc]
        norm_num
  have hreal : Manifold.riemannianEDist J (chi.hom u) (chi.hom v) =
      ENNReal.ofReal (dist (chi.hom u) (chi.hom v)) := by
    rw [← P.realizes (chi.hom u) (chi.hom v)]
    let : EMetricSpace Y.M := Y.emetricSpace (I := J)
    exact (IsRiemannianManifold.out (I := J) (chi.hom u) (chi.hom v)).symm
  rw [hreal] at hriem
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hriem

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [CompleteSpace F] in
theorem inv_dist_le
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := J))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := J) Y)
    (hconn :
      letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (hEnorm :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H' Y.M := Y.charted
      letI : IsManifold J ∞ Y.M := Y.smooth
      letI : RiemannianBundle (fun x : Y.M ↦ TangentSpace J x) :=
        Y.riemBundle (I := J)
      ∀ (x : Y.M) (v : TangentSpace J x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (Y.metric.inner x v v)))
    {c : Y.M} (chi : NormalChartAt (I := J) Y c) {U : Set F}
    (h :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H' Y.M := Y.charted
      letI : IsManifold J ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
      chi.MetricEquivOn Y.metric U)
    {x y : Y.M}
    (hjoin :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H' Y.M := Y.charted
      letI : IsManifold J ∞ Y.M := Y.smooth
      letI : IsManifold J 1 Y.M := IsManifold.of_le
        (I := J) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace J Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace J z) :=
        Y.riemBundle (I := J)
      letI : (z : Y.M) → InnerProductSpace Real (TangentSpace J z) :=
        Y.riemInner (I := J)
      letI : IsContinuousRiemannianBundle F
          (fun z : Y.M ↦ TangentSpace J z) := Y.riemBundle_cont (I := J)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := J)
      letI : CompleteSpace Y.M :=
        CheegerGromov.Pointed.MetricComplete.complete (I := J) Y hcomplete
      Set.MapsTo (minJoin (I := J) Y.metric hEnorm x y)
        (Set.Icc (0 : Real) 1)
        (chi.hom.target ∩ chi.inv ⁻¹' U)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H' Y.M := Y.charted
    letI : IsManifold J ∞ Y.M := Y.smooth
    letI : IsManifold J 1 Y.M := IsManifold.of_le
      (I := J) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace J Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M ↦ TangentSpace J z) :=
      Y.riemBundle (I := J)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace J z) :=
      Y.riemInner (I := J)
    letI : IsContinuousRiemannianBundle F
        (fun z : Y.M ↦ TangentSpace J z) := Y.riemBundle_cont (I := J)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := J)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := J) Y hcomplete
    dist (chi.inv x) (chi.inv y) ≤
      Real.sqrt 2 * (riemannianEDist J x y).toReal := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H' Y.M := Y.charted
  let : IsManifold J ∞ Y.M := Y.smooth
  let : IsManifold J 1 Y.M := IsManifold.of_le
    (I := J) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle J Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace J Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M ↦ TangentSpace J z) :=
    Y.riemBundle (I := J)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace J z) :=
    Y.riemInner (I := J)
  let : IsContinuousRiemannianBundle F
      (fun z : Y.M ↦ TangentSpace J z) := Y.riemBundle_cont (I := J)
  let : EMetricSpace Y.M := Y.emetricSpace (I := J)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := J) Y hcomplete
  let w : TangentSpace J x := minimizingVec (I := J) Y.metric hEnorm x y
  let gamma : Real → Y.M := minJoin (I := J) Y.metric hEnorm x y
  let eta : Real → F := chi.inv ∘ gamma
  let d : Real := (riemannianEDist J x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hgammaCont : Continuous gamma := by
    simpa only [gamma] using minJoin_cont (I := J) Y.metric hEnorm x y
  have hdiff : ∀ t ∈ Set.Icc (0 : Real) 1,
      DifferentiableAt Real eta t := by
    intro t ht
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) J gamma t := by
      have hs := intrinsicGeodesic_contMDiffOn
        (I := J) Y.metric hEnorm x w
      have hm := hs.mdifferentiableOn one_ne_zero t (Set.mem_univ t)
      change MDifferentiableAt 𝓘(Real, Real) J
        (intrinsicGeodesic (I := J) Y.metric hEnorm x w) t
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ t))
    have hinvDiff : MDifferentiableAt J 𝓘(Real, F) chi.inv (gamma t) :=
      (chi.hom.symm.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin ht).1).mdifferentiableAt
          (chi.hom.open_target.mem_nhds (hjoin ht).1)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (by simpa only [eta] using hinvDiff.comp t hgammaDiff)
  have hbound : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖deriv eta t‖ ≤ Real.sqrt 2 * d := by
    intro t ht
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) J gamma t := by
      have hs := intrinsicGeodesic_contMDiffOn
        (I := J) Y.metric hEnorm x w
      have hm := hs.mdifferentiableOn one_ne_zero t (Set.mem_univ t)
      change MDifferentiableAt 𝓘(Real, Real) J
        (intrinsicGeodesic (I := J) Y.metric hEnorm x w) t
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ t))
    have hinvDiff : MDifferentiableAt J 𝓘(Real, F) chi.inv (gamma t) :=
      (chi.hom.symm.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin ht).1).mdifferentiableAt
          (chi.hom.open_target.mem_nhds (hjoin ht).1)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, F) eta t := by
      simpa only [eta] using hinvDiff.comp t hgammaDiff
    have hetaSource : eta t ∈ chi.hom.source :=
      chi.hom.map_target (hjoin ht).1
    have hhomDiff : MDifferentiableAt 𝓘(Real, F) J chi.hom (eta t) :=
      (chi.hom.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _ hetaSource)
        |>.mdifferentiableAt (chi.hom.open_source.mem_nhds hetaSource)
    have hnear : ∀ᶠ s in nhds t, gamma s ∈ chi.hom.target :=
      hgammaCont.continuousAt.eventually
        (chi.hom.open_target.mem_nhds (hjoin ht).1)
    have heq : chi.hom ∘ eta =ᶠ[nhds t] gamma := by
      filter_upwards [hnear] with s hs
      change chi.hom (chi.hom.symm (gamma s)) = gamma s
      exact chi.hom.right_inv hs
    have hcomp :
        (mfderiv 𝓘(Real, F) J chi.hom (eta t)).comp
            (mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t) =
          mfderiv 𝓘(Real, Real) J gamma t := by
      have hpoint : chi.hom (eta t) = gamma t := by
        change chi.hom (chi.hom.symm (gamma t)) = gamma t
        exact chi.hom.right_inv (hjoin ht).1
      have hpointComp : ((chi.hom : F → Y.M) ∘ eta) t = gamma t := by
        simpa only [Function.comp_apply] using hpoint
      have hderiv := Filter.EventuallyEq.mfderiv_eq
        (I := 𝓘(Real, Real)) (I' := J) heq
      rw [mfderiv_comp t hhomDiff hetaDiff] at hderiv
      rw [hpointComp] at hderiv
      rw [hpoint] at hderiv ⊢
      have hcast :
          (tangentSpaceCast J (gamma t) (gamma t) :
            TangentSpace J (gamma t) →L[Real] TangentSpace J (gamma t)) =
          ContinuousLinearMap.id Real _ := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [hcast] at hderiv
      simpa only [ContinuousLinearMap.id_comp] using hderiv
    have hetaVelocity : mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t 1 =
        deriv eta t := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    have hvel : mfderiv 𝓘(Real, F) J chi.hom (eta t) (deriv eta t) =
        mfderiv 𝓘(Real, Real) J gamma t 1 := by
      have hv := DFunLike.congr_fun hcomp (1 : Real)
      change (mfderiv 𝓘(Real, F) J chi.hom (eta t))
          (mfderiv 𝓘(Real, Real) 𝓘(Real, F) eta t 1) =
        mfderiv 𝓘(Real, Real) J gamma t 1 at hv
      rw [hetaVelocity] at hv
      exact hv
    have hlaunch : Y.metric.inner x w w = d ^ 2 := by
      have hnonneg : 0 ≤ Y.metric.inner x w w :=
        metric_inner_self_nonneg (I := J) Y.metric x w
      calc
        Y.metric.inner x w w = (Real.sqrt (Y.metric.inner x w w)) ^ 2 :=
          (Real.sq_sqrt hnonneg).symm
        _ = d ^ 2 := by
          rw [minimizingVec_len (I := J) Y.metric hEnorm x y]
    have hspeed : Y.metric.inner (gamma t)
          (mfderiv 𝓘(Real, Real) J gamma t 1)
          (mfderiv 𝓘(Real, Real) J gamma t 1) = d ^ 2 := by
      calc
        _ = Y.metric.inner x w w := by
          change Y.metric.inner
            (intrinsicGeodesic (I := J) Y.metric hEnorm x w t)
              (mfderiv 𝓘(Real, Real) J
                (intrinsicGeodesic (I := J) Y.metric hEnorm x w) t 1)
              (mfderiv 𝓘(Real, Real) J
                (intrinsicGeodesic (I := J) Y.metric hEnorm x w) t 1) =
            Y.metric.inner x w w
          exact Exponential.intrinsicGeodesic_speedSq_eq (I := J) Y.metric hEnorm x w t
        _ = d ^ 2 := hlaunch
    have hbase : chi.hom (eta t) = gamma t := heq.self_of_nhds
    have hmetric : chi.metric Y.metric (eta t)
          (deriv eta t) (deriv eta t) = d ^ 2 := by
      rw [chi.metric_apply, hbase]
      exact (congrArg
        (fun v => Y.metric.inner (gamma t) v v) hvel).trans hspeed
    have hlower := (h (eta t) (hjoin ht).2 (deriv eta t)).1
    rw [hmetric] at hlower
    have hsq : ‖deriv eta t‖ ^ 2 ≤
        (Real.sqrt 2 * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hd)
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := eta) hdiff hbound (convex_Icc (0 : Real) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hgamma_zero : gamma 0 = x := by
    dsimp only [gamma]
    exact minJoin_zero (I := J) Y.metric hEnorm x y
  have hgamma_one : gamma 1 = y := by
    dsimp only [gamma]
    exact minJoin_one (I := J) Y.metric hEnorm x y
  have heta_zero : eta 0 = chi.inv x := by
    dsimp only [eta, Function.comp_apply]
    rw [hgamma_zero]
  have heta_one : eta 1 = chi.inv y := by
    dsimp only [eta, Function.comp_apply]
    rw [hgamma_one]
  have hend : dist (chi.inv x) (chi.inv y) = ‖eta 1 - eta 0‖ := by
    rw [heta_zero, heta_one, dist_eq_norm]
    exact norm_sub_rev _ _
  rw [hend]
  norm_num at hmean
  simpa only [d] using hmean

end ProviderDistance

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [NeZero (Module.finrank Real E)] in
theorem Metric.NormalCoordMetricEquivOn.symm_dist_le
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (P : CheegerGromov.Pointed.Metric.ProperMetricOn (I := I) Y) {c : Y.M} {U : Set E}
    (h : NormalCoordMetricEquivOn (I := I) Y c U)
    (hUtgt :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      U ⊆ (normalChartAt (I := I) Y.metric c).target)
    {u v : E} (hseg : segment Real u v ⊆ U) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : MetricSpace Y.M := P.ms
    dist ((normalChartAt (I := I) Y.metric c).symm u)
        ((normalChartAt (I := I) Y.metric c).symm v) ≤
      Real.sqrt 2 * dist u v := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : MetricSpace Y.M := P.ms
  let : RiemannianBundle (fun y : Y.M => TangentSpace I y) :=
    ⟨Y.metric.toRiemannianMetric⟩
  let e := expMapDiffeo (I := I) Y.metric c
  let eta := ContinuousAffineMap.lineMap (R := Real) u v
  let gamma : Real → Y.M := e ∘ eta
  have hetaU : MapsTo eta (Set.Icc (0 : Real) 1) U := by
    intro t ht
    apply hseg
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have hetaSource : MapsTo eta (Set.Icc (0 : Real) 1) e.source := by
    intro t ht
    simpa only [e, normalChartAt_target_eq] using hUtgt (hetaU ht)
  have hetaSmooth : ContMDiffOn 𝓘(Real, Real) 𝓘(Real, E) 1 eta (Set.Icc (0 : Real) 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact eta.contDiff.contDiffOn
  have hgammaSmooth : ContMDiffOn 𝓘(Real, Real) I 1 gamma (Set.Icc (0 : Real) 1) :=
    e.contMDiffOn.comp hetaSmooth hetaSource
  have hgammaZero : gamma 0 = e u := by
    simp only [gamma, Function.comp_apply, eta, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_zero]
  have hgammaOne : gamma 1 = e v := by
    simp only [gamma, Function.comp_apply, eta, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_one]
  have hpoint : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖mfderiv 𝓘(Real, Real) I gamma t 1‖ₑ ≤
        ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
    intro t ht
    have heDiff : MDifferentiableAt 𝓘(Real, E) I e (eta t) :=
      e.mdifferentiableAt one_ne_zero (hetaSource ht)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) eta t := by
      rw [mdifferentiableAt_iff_differentiableAt]
      exact eta.differentiableAt
    have hchain : mfderiv 𝓘(Real, Real) I gamma t 1 =
        mfderiv 𝓘(Real, E) I e (eta t)
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t 1) := by
      rw [show gamma = e ∘ eta from rfl, mfderiv_comp t heDiff hetaDiff]
      rfl
    have hetaDeriv : mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t 1 = v - u := by
      rw [mfderiv_eq_fderiv]
      rw [eta.fderiv]
      change ((AffineMap.lineMap u v).linear : Real →ₗ[Real] E) 1 = v - u
      rw [AffineMap.lineMap_linear]
      simp
    rw [hchain, hetaDeriv, ← ofReal_norm, norm_eq_sqrt_real_inner]
    refine ENNReal.ofReal_le_ofReal ?_
    have hub := (h (eta t) (hetaU ht) (v - u)).2
    calc
      Real.sqrt (Y.metric.inner (e (eta t))
          (mfderiv 𝓘(Real, E) I e (eta t) (v - u))
          (mfderiv 𝓘(Real, E) I e (eta t) (v - u)))
          = Real.sqrt (normalCoordMetric (I := I) Y c (eta t) (v - u) (v - u)) := by
              rw [normal_coord_metric_apply (I := I)]
      _ ≤ Real.sqrt (2 * ‖v - u‖ ^ 2) := Real.sqrt_le_sqrt hub
      _ = Real.sqrt 2 * dist u v := by
          rw [Real.sqrt_mul (by norm_num : (0 : Real) ≤ 2),
            Real.sqrt_sq (norm_nonneg (v - u)), dist_eq_norm]
          rw [norm_sub_rev]
  have hriem : Manifold.riemannianEDist I (e u) (e v) ≤
      ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
    have hpath : Manifold.riemannianEDist I (e u) (e v) ≤
        Manifold.pathELength I gamma 0 1 :=
      Manifold.riemannianEDist_le_pathELength hgammaSmooth hgammaZero hgammaOne zero_le_one
    refine hpath.trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    calc
      ∫⁻ t in Set.Icc (0 : Real) 1, ‖mfderiv 𝓘(Real, Real) I gamma t 1‖ₑ
          ≤ ∫⁻ _ in Set.Icc (0 : Real) 1,
              ENNReal.ofReal (Real.sqrt 2 * dist u v) :=
        MeasureTheory.setLIntegral_mono' measurableSet_Icc hpoint
      _ = ENNReal.ofReal (Real.sqrt 2 * dist u v) *
            MeasureTheory.volume (Set.Icc (0 : Real) 1) :=
        MeasureTheory.setLIntegral_const _ _
      _ = ENNReal.ofReal (Real.sqrt 2 * dist u v) := by
        rw [Real.volume_Icc]
        norm_num
  have hreal : Manifold.riemannianEDist I (e u) (e v) =
      ENNReal.ofReal (dist (e u) (e v)) := by
    rw [← P.realizes (e u) (e v)]
    let : EMetricSpace Y.M := Y.emetricSpace (I := I)
    exact (IsRiemannianManifold.out (I := I) (e u) (e v)).symm
  rw [hreal] at hriem
  have hdist : dist (e u) (e v) ≤ Real.sqrt 2 * dist u v :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hriem
  exact hdist

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem Metric.NormalCoordMetricEquivOn.chart_dist_le
    (Y : CheegerGromov.Pointed.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (hcomplete : CheegerGromov.Pointed.MetricComplete (I := I) Y)
    (hconn :
      letI : TopologicalSpace Y.M := Y.topology
      ConnectedSpace Y.M)
    (hEnorm :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : RiemannianBundle (fun x : Y.M => TangentSpace I x) :=
        Y.riemBundle (I := I)
      ∀ (x : Y.M) (v : TangentSpace I x),
        ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (Y.metric.inner x v v)))
    {c : Y.M} {U : Set E}
    (h : NormalCoordMetricEquivOn (I := I) Y c U)
    {x y : Y.M}
    (hjoin :
      letI : TopologicalSpace Y.M := Y.topology
      letI : ChartedSpace H Y.M := Y.charted
      letI : IsManifold I ∞ Y.M := Y.smooth
      letI : IsManifold I 1 Y.M := IsManifold.of_le
        (I := I) (M := Y.M) (n := ∞) (by decide)
      letI : SigmaCompactSpace Y.M := Y.sigmaCompact
      letI : T2Space Y.M := Y.t2
      letI : ConnectedSpace Y.M := hconn
      letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
      letI : TopologicalSpace.MetrizableSpace Y.M :=
        Manifold.metrizableSpace I Y.M
      letI : T3Space Y.M := inferInstance
      letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
        Y.riemBundle (I := I)
      letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
        Y.riemInner (I := I)
      letI : IsContinuousRiemannianBundle E
          (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
      letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
      letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
      Set.MapsTo (minJoin (I := I) Y.metric hEnorm x y)
        (Set.Icc (0 : Real) 1)
        ((normalChartAt (I := I) Y.metric c).source ∩
          (normalChartAt (I := I) Y.metric c) ⁻¹' U)) :
    letI : TopologicalSpace Y.M := Y.topology
    letI : ChartedSpace H Y.M := Y.charted
    letI : IsManifold I ∞ Y.M := Y.smooth
    letI : IsManifold I 1 Y.M := IsManifold.of_le
      (I := I) (M := Y.M) (n := ∞) (by decide)
    letI : SigmaCompactSpace Y.M := Y.sigmaCompact
    letI : T2Space Y.M := Y.t2
    letI : ConnectedSpace Y.M := hconn
    letI : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
    letI : TopologicalSpace.MetrizableSpace Y.M :=
      Manifold.metrizableSpace I Y.M
    letI : T3Space Y.M := inferInstance
    letI : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
      Y.riemBundle (I := I)
    letI : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
      Y.riemInner (I := I)
    letI : IsContinuousRiemannianBundle E
        (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
    letI : EMetricSpace Y.M := Y.emetricSpace (I := I)
    letI : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
    dist (normalChartAt (I := I) Y.metric c x)
        (normalChartAt (I := I) Y.metric c y) ≤
      Real.sqrt 2 * (riemannianEDist I x y).toReal := by
  let : TopologicalSpace Y.M := Y.topology
  let : ChartedSpace H Y.M := Y.charted
  let : IsManifold I ∞ Y.M := Y.smooth
  let : IsManifold I 1 Y.M := IsManifold.of_le
    (I := I) (M := Y.M) (n := ∞) (by decide)
  let : SigmaCompactSpace Y.M := Y.sigmaCompact
  let : T2Space Y.M := Y.t2
  let : ConnectedSpace Y.M := hconn
  let : T2Space (TangentBundle I Y.M) := Y.t2TangentBundle
  let : TopologicalSpace.MetrizableSpace Y.M :=
    Manifold.metrizableSpace I Y.M
  let : T3Space Y.M := inferInstance
  let : RiemannianBundle (fun z : Y.M => TangentSpace I z) :=
    Y.riemBundle (I := I)
  let : (z : Y.M) → InnerProductSpace Real (TangentSpace I z) :=
    Y.riemInner (I := I)
  let : IsContinuousRiemannianBundle E
      (fun z : Y.M => TangentSpace I z) := Y.riemBundle_cont (I := I)
  let : EMetricSpace Y.M := Y.emetricSpace (I := I)
  let : CompleteSpace Y.M := CheegerGromov.Pointed.MetricComplete.complete (I := I) Y hcomplete
  let w : TangentSpace I x := minimizingVec (I := I) Y.metric hEnorm x y
  let gamma : Real → Y.M := minJoin (I := I) Y.metric hEnorm x y
  let chi := normalChartAt (I := I) Y.metric c
  let e := expMapDiffeo (I := I) Y.metric c
  let eta : Real → E := chi ∘ gamma
  let d : Real := (riemannianEDist I x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have hgammaCont : Continuous gamma := by
    simpa only [gamma] using minJoin_cont (I := I) Y.metric hEnorm x y
  have hdiff : ∀ t ∈ Set.Icc (0 : Real) 1,
      DifferentiableAt Real eta t := by
    intro t ht
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) I gamma t := by
      have hs := intrinsicGeodesic_contMDiffOn
        (I := I) Y.metric hEnorm x w
      have hm := hs.mdifferentiableOn one_ne_zero t (Set.mem_univ t)
      change MDifferentiableAt 𝓘(Real, Real) I
        (intrinsicGeodesic (I := I) Y.metric hEnorm x w) t
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ t))
    have hchiDiff : MDifferentiableAt I 𝓘(Real, E) chi (gamma t) :=
      (chi.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin ht).1).mdifferentiableAt
          (chi.open_source.mem_nhds (hjoin ht).1)
    exact mdifferentiableAt_iff_differentiableAt.mp
      (by simpa only [eta] using hchiDiff.comp t hgammaDiff)
  have hbound : ∀ t ∈ Set.Icc (0 : Real) 1,
      ‖deriv eta t‖ ≤ Real.sqrt 2 * d := by
    intro t ht
    have hgammaDiff : MDifferentiableAt 𝓘(Real, Real) I gamma t := by
      have hs := intrinsicGeodesic_contMDiffOn
        (I := I) Y.metric hEnorm x w
      have hm := hs.mdifferentiableOn one_ne_zero t (Set.mem_univ t)
      change MDifferentiableAt 𝓘(Real, Real) I
        (intrinsicGeodesic (I := I) Y.metric hEnorm x w) t
      exact hm.mdifferentiableAt (isOpen_univ.mem_nhds (Set.mem_univ t))
    have hchiDiff : MDifferentiableAt I 𝓘(Real, E) chi (gamma t) :=
      (chi.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _
        (hjoin ht).1).mdifferentiableAt
          (chi.open_source.mem_nhds (hjoin ht).1)
    have hetaDiff : MDifferentiableAt 𝓘(Real, Real) 𝓘(Real, E) eta t := by
      simpa only [eta] using hchiDiff.comp t hgammaDiff
    have hetaSource : eta t ∈ e.source := by
      rw [← normalChartAt_target_eq (I := I)]
      exact chi.map_source (hjoin ht).1
    have heDiff : MDifferentiableAt 𝓘(Real, E) I e (eta t) :=
      (e.contMDiffOn_toFun.mdifferentiableOn one_ne_zero _ hetaSource).mdifferentiableAt
        (e.open_source.mem_nhds hetaSource)
    have hnear : ∀ᶠ s in nhds t, gamma s ∈ chi.source :=
      hgammaCont.continuousAt.eventually (chi.open_source.mem_nhds (hjoin ht).1)
    have heq : e ∘ eta =ᶠ[nhds t] gamma := by
      filter_upwards [hnear] with s hs
      change chi.symm (chi (gamma s)) = gamma s
      exact chi.left_inv hs
    have hcomp :
        (mfderiv 𝓘(Real, E) I e (eta t)).comp
            (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t) =
          mfderiv 𝓘(Real, Real) I gamma t := by
      have hpoint : e (eta t) = gamma t := by
        change chi.symm (chi (gamma t)) = gamma t
        exact chi.left_inv (hjoin ht).1
      have hpointComp : ((e : E → Y.M) ∘ eta) t = gamma t := by
        simpa only [Function.comp_apply] using hpoint
      have hderiv := Filter.EventuallyEq.mfderiv_eq
        (I := 𝓘(Real, Real)) (I' := I) heq
      rw [mfderiv_comp t heDiff hetaDiff] at hderiv
      rw [hpointComp] at hderiv
      rw [hpoint] at hderiv ⊢
      have hcast :
          (tangentSpaceCast I (gamma t) (gamma t) :
            TangentSpace I (gamma t) →L[Real] TangentSpace I (gamma t)) =
          ContinuousLinearMap.id Real _ := by
        apply ContinuousLinearMap.ext
        intro v
        rfl
      rw [hcast] at hderiv
      simpa only [ContinuousLinearMap.id_comp] using hderiv
    have hetaVelocity : mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t 1 =
        deriv eta t := by
      rw [mfderiv_eq_fderiv]
      change (fderiv Real eta t : Real →L[Real] E) 1 = deriv eta t
      exact fderiv_apply_one_eq_deriv
    have hvel : mfderiv 𝓘(Real, E) I e (eta t) (deriv eta t) =
        mfderiv 𝓘(Real, Real) I gamma t 1 := by
      have hv := DFunLike.congr_fun hcomp (1 : Real)
      change (mfderiv 𝓘(Real, E) I e (eta t))
          (mfderiv 𝓘(Real, Real) 𝓘(Real, E) eta t 1) =
        mfderiv 𝓘(Real, Real) I gamma t 1 at hv
      rw [hetaVelocity] at hv
      exact hv
    have hlaunch : Y.metric.inner x w w = d ^ 2 := by
      have hnonneg : 0 ≤ Y.metric.inner x w w :=
        metric_inner_self_nonneg (I := I) Y.metric x w
      calc
        Y.metric.inner x w w = (Real.sqrt (Y.metric.inner x w w)) ^ 2 :=
          (Real.sq_sqrt hnonneg).symm
        _ = d ^ 2 := by
          rw [minimizingVec_len (I := I) Y.metric hEnorm x y]
    have hspeed : Y.metric.inner (gamma t)
          (mfderiv 𝓘(Real, Real) I gamma t 1)
          (mfderiv 𝓘(Real, Real) I gamma t 1) = d ^ 2 := by
      calc
        _ = Y.metric.inner x w w := by
          change Y.metric.inner
            (intrinsicGeodesic (I := I) Y.metric hEnorm x w t)
              (mfderiv 𝓘(Real, Real) I
                (intrinsicGeodesic (I := I) Y.metric hEnorm x w) t 1)
              (mfderiv 𝓘(Real, Real) I
                (intrinsicGeodesic (I := I) Y.metric hEnorm x w) t 1) =
            Y.metric.inner x w w
          exact Exponential.intrinsicGeodesic_speedSq_eq (I := I) Y.metric hEnorm x w t
        _ = d ^ 2 := hlaunch
    have hbase : e (eta t) = gamma t := by
      exact heq.self_of_nhds
    have hmetric : normalCoordMetric (I := I) Y c (eta t)
          (deriv eta t) (deriv eta t) = d ^ 2 := by
      rw [normal_coord_metric_apply (I := I), hbase]
      change Y.metric.inner (gamma t)
          (mfderiv 𝓘(Real, E) I e (eta t) (deriv eta t))
          (mfderiv 𝓘(Real, E) I e (eta t) (deriv eta t)) = d ^ 2
      rw [hvel]
      exact hspeed
    have hlower := (h (eta t) (hjoin ht).2 (deriv eta t)).1
    rw [hmetric] at hlower
    have hsq : ‖deriv eta t‖ ^ 2 ≤
        (Real.sqrt 2 * d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : Real) ≤ 2)]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg 2) hd)
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := eta) hdiff hbound (convex_Icc (0 : Real) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hgamma_zero : gamma 0 = x := by
    dsimp only [gamma]
    exact minJoin_zero (I := I) Y.metric hEnorm x y
  have hgamma_one : gamma 1 = y := by
    dsimp only [gamma]
    exact minJoin_one (I := I) Y.metric hEnorm x y
  have heta_zero : eta 0 = chi x := by
    dsimp only [eta, Function.comp_apply]
    rw [hgamma_zero]
  have heta_one : eta 1 = chi y := by
    dsimp only [eta, Function.comp_apply]
    rw [hgamma_one]
  have hend : dist (chi x) (chi y) = ‖eta 1 - eta 0‖ := by
    rw [heta_zero, heta_one, dist_eq_norm]
    exact norm_sub_rev _ _
  rw [hend]
  norm_num at hmean
  simpa only [d] using hmean


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates

end
