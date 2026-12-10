module

public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Comparison.Volume.UniversalCoverNoncollapse
public import Mathlib.Geometry.Manifold.Instances.Icc
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Completeness
public import DifferentialGeometry.Topology.Covering.SmoothLift
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism
public import DifferentialGeometry.Geometry.Comparison.Volume.PullbackBallVolume
public import DifferentialGeometry.Analysis.Integration.Measure.MeasureCast
public import DifferentialGeometry.Geometry.Metric.Product.SurfaceProductVolume
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

section

noncomputable section


namespace DifferentialGeometry.Geometry.Comparison.Volume

open MeasureTheory Set _root_.Bundle _root_.Manifold
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [ConnectedSpace M] in
theorem universalCover_image_ball_liftedMetric
    (g : SmoothRiemannianMetric I M) (x : UniversalCover M)
    (r : ℝ) :
    (UniversalCover.proj : UniversalCover M → M) ''
        riemannianBallOf (I := I) (UniversalCover.liftedMetric (I := I) g) x r =
      riemannianBallOf (I := I) g (UniversalCover.proj x) r := by
  let gL := UniversalCover.liftedMetric (I := I) g
  let _ : RiemannianBundle (fun z : M => TangentSpace I z) := ⟨g.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun z : UniversalCover M => TangentSpace I z) :=
    ⟨gL.toRiemannianMetric⟩
  let _ : ∀ z : M, InnerProductSpace ℝ (TangentSpace I z) :=
    fun z => Bundle.instInnerProductSpaceReal (E := fun z : M => TangentSpace I z) z
  let _ : ∀ z : UniversalCover M, InnerProductSpace ℝ (TangentSpace I z) :=
    fun z => Bundle.instInnerProductSpaceReal (E := fun z : UniversalCover M => TangentSpace I z) z
  let _ : ∀ z : M, NormedSpace ℝ (TangentSpace I z) := fun z => inferInstance
  let _ : ∀ z : UniversalCover M, NormedSpace ℝ (TangentSpace I z) := fun z => inferInstance
  have hcrb : IsContinuousRiemannianBundle E (fun z : M => TangentSpace I z) :=
    ⟨⟨fun z => g.inner z, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have hcrbL : IsContinuousRiemannianBundle E (fun z : UniversalCover M => TangentSpace I z) :=
    ⟨⟨fun z => gL.inner z, gL.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : RegularSpace M := inferInstance
  let _ : RegularSpace (UniversalCover M) := UniversalCover.uc_regularSpace (M := M) I
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace (UniversalCover M) :=
    UniversalCover.ucPseudoEMetricSpace (I := I) (M := M) gL
  have hnorm : ∀ (z : M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 1
  have hnormL : ∀ (z : UniversalCover M) (v : TangentSpace I z),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (gL.inner z v v)) := by
    intro z v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 1
  ext z
  constructor
  · rintro ⟨x', hx', rfl⟩
    have hlip := UniversalCover.proj_lipschitzWith_one (I := I) (M := M) g hnorm hnormL
    have h := hlip x x'
    rw [ENNReal.coe_one, one_mul] at h
    rw [IsRiemannianManifold.out (I := I) (M := UniversalCover M) x x',
      IsRiemannianManifold.out (I := I) (M := M) (UniversalCover.proj x)
        (UniversalCover.proj x')] at h
    exact lt_of_le_of_lt h hx'
  · intro hz
    obtain ⟨γ, hγ0, hγ1, hγsmooth, hγlen⟩ :=
      Manifold.exists_lt_of_riemannianEDist_lt (I := I) (M := M) hz
    let γc : C(unitInterval, M) :=
      ⟨fun t => γ (t : ℝ),
        hγsmooth.continuousOn.comp_continuous continuous_subtype_val (fun t => t.2)⟩
    have hγc0 : γc 0 = UniversalCover.proj x := by
      change γ (0 : ℝ) = UniversalCover.proj x
      rw [hγ0]
    let Γ : C(unitInterval, UniversalCover M) :=
      (UniversalCover.proj_isCoveringMap).liftPath γc x hγc0
    have hΓ_lifts : UniversalCover.proj ∘ Γ = γc :=
      IsCoveringMap.liftPath_lifts (UniversalCover.proj_isCoveringMap) γc x hγc0
    have hΓ0 : Γ 0 = x :=
      IsCoveringMap.liftPath_zero (UniversalCover.proj_isCoveringMap) γc x hγc0
    have hΓproj : ∀ t, UniversalCover.proj (Γ t) = γc t := fun t => congr_fun hΓ_lifts t
    have hγcsmooth : ContMDiff (𝓡∂ 1) I 1 γc := by
      rw [← contMDiffOn_comp_projIcc_iff (x := (0 : ℝ)) (y := 1)]
      refine hγsmooth.congr (fun t ht => ?_)
      change γ ↑(Set.projIcc 0 1 zero_le_one t) = γ t
      rw [Set.projIcc_of_mem zero_le_one ht]
    have hΓsmooth : ContMDiff (𝓡∂ 1) I 1 Γ :=
      DifferentialGeometry.Topology.contMDiff_one_of_lift_through_localDiffeomorph
        (p := (UniversalCover.proj : UniversalCover M → M))
        UniversalCover.proj_localDiffeo hγcsmooth Γ hΓproj
    let Γℝ : ℝ → UniversalCover M := fun t => Γ (Set.projIcc 0 1 zero_le_one t)
    have hΓℝsmooth : ContMDiffOn 𝓘(ℝ, ℝ) I 1 Γℝ (Set.Icc (0 : ℝ) 1) :=
      contMDiffOn_comp_projIcc_iff.mpr hΓsmooth
    have hΓℝ0 : Γℝ 0 = x := by
      change Γ (Set.projIcc 0 1 zero_le_one 0) = x
      simpa using hΓ0
    have hproj_Γℝ : ∀ t ∈ Set.Icc (0 : ℝ) 1, UniversalCover.proj (Γℝ t) = γ t := by
      intro t ht
      change UniversalCover.proj (Γ (Set.projIcc 0 1 zero_le_one t)) = γ t
      rw [hΓproj, Set.projIcc_of_mem zero_le_one ht]
      rfl
    have hlen_eq : pathELength I (fun t => UniversalCover.proj (Γℝ t)) 0 1 =
        pathELength I γ 0 1 :=
      pathELength_congr (fun t ht => hproj_Γℝ t ht)
    have hlen_proj : pathELength I (fun t => UniversalCover.proj (Γℝ t)) 0 1 =
        pathELength I Γℝ 0 1 :=
      UniversalCover.proj_pathELength_eq (I := I) (M := M) g hnorm hnormL hΓℝsmooth
    have hed : riemannianEDistOf (I := I) gL x (Γℝ 1) ≤ pathELength I Γℝ 0 1 :=
      Manifold.riemannianEDist_le_pathELength (I := I) (M := UniversalCover M) hΓℝsmooth
        hΓℝ0 rfl zero_le_one
    refine ⟨Γℝ 1, ?_, ?_⟩
    · calc riemannianEDistOf (I := I) gL x (Γℝ 1) ≤ pathELength I Γℝ 0 1 := hed
        _ = pathELength I (fun t => UniversalCover.proj (Γℝ t)) 0 1 := hlen_proj.symm
        _ = pathELength I γ 0 1 := hlen_eq
        _ < ENNReal.ofReal r := hγlen
    · rw [hproj_Γℝ 1 (by norm_num)]
      exact hγ1

end DifferentialGeometry.Geometry.Comparison.Volume

end
end

set_option autoImplicit false

noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.Geometry.Comparison.Volume

open _root_.Bundle Set MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance cylinderAvrSphereMeasurable : MeasurableSpace SphereTwo := borel SphereTwo
private local instance cylinderAvrSphereBorel : BorelSpace SphereTwo := ⟨rfl⟩
private local instance cylinderAvrProductMeasurable : MeasurableSpace (SphereTwo × ℝ) :=
  borel (SphereTwo × ℝ)
private local instance cylinderAvrProductBorel : BorelSpace (SphereTwo × ℝ) := ⟨rfl⟩

private theorem cylinderAvr_product_ball_volume_le
    (h : SmoothRiemannianMetric (𝓡 2) SphereTwo)
    (gP : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ, ℝ)) (SphereTwo × ℝ))
    (hprod : ∀ (p : SphereTwo × ℝ)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) p),
      gP.inner p v w = h.inner p.1 v.1 w.1 + v.2 * w.2)
    (p : SphereTwo × ℝ) (r : ℝ) (hr : 0 < r) :
    riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (M := SphereTwo × ℝ) gP
        (riemannianBallOf gP p r) ≤
      ENNReal.ofReal (2 * r) *
        riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ := by
  have hball : riemannianBallOf gP p r ⊆ univ ×ˢ Ioo (p.2 - r) (p.2 + r) := by
    intro q hq
    refine ⟨mem_univ _, ?_⟩
    have hline : edist p.2 q.2 < ENNReal.ofReal r :=
      lt_of_le_of_lt
        (Metric.surfaceProduct_snd_edist_le
          h gP hprod p q) hq
    rw [edist_dist, Real.dist_eq] at hline
    have habs := abs_lt.mp ((ENNReal.ofReal_lt_ofReal_iff hr).mp hline)
    change p.2 - r < q.2 ∧ q.2 < p.2 + r
    constructor <;> linarith [habs.1, habs.2]
  have hproduct : ∀ (y : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) y) (a b : ℝ),
      gP.inner (y, s) (v, a) (w, b) = h.inner y v w + a * b :=
    fun y s v w a b => hprod (y, s) (v, a) (w, b)
  calc
    riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (M := SphereTwo × ℝ) gP
        (riemannianBallOf gP p r) ≤
        riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (M := SphereTwo × ℝ) gP
          (univ ×ˢ Ioo (p.2 - r) (p.2 + r)) := measure_mono hball
    _ = riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ *
        (volume : Measure ℝ) (Ioo (p.2 - r) (p.2 + r)) := by
      rw [DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_product_real_of_inner_eq
          h gP hproduct,
        DifferentialGeometry.Analysis.Integration.Measure.measure_cast_apply
          (@BorelSpace.measurable_eq (SphereTwo × ℝ) _
            (@Prod.instMeasurableSpace SphereTwo ℝ _ _) inferInstance),
        Measure.prod_prod]
    _ = ENNReal.ofReal (2 * r) *
        riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ := by
      rw [Real.volume_Ioo]
      have hlength : (p.2 + r) - (p.2 - r) = 2 * r := by ring
      rw [hlength, mul_comm]

private theorem cylinderAvr_linear_volume_bound
    (area omega : ℝ≥0∞) (harea : area ≠ ⊤) (homega0 : omega ≠ 0)
    (homega_top : omega ≠ ⊤) (eps : NNReal) (heps : 0 < eps) :
    ∃ r : ℝ, 0 < r ∧
      ENNReal.ofReal (2 * r) * area ≤
        (eps : ℝ≥0∞) * (omega * ENNReal.ofReal (r ^ 3)) := by
  let a : ℝ := area.toReal
  let w : ℝ := omega.toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hw : 0 < w := ENNReal.toReal_pos homega0 homega_top
  have hepsReal : 0 < (eps : ℝ) := heps
  let t : ℝ := 2 * a / (w * eps)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha) (mul_pos hw hepsReal).le
  let r : ℝ := t + 1
  have hr : 0 < r := lt_add_of_le_of_pos ht zero_lt_one
  have htr : t ≤ r := le_add_of_nonneg_right zero_le_one
  have hone : 1 ≤ r := le_add_of_nonneg_left ht
  have hrsq : r ≤ r ^ 2 := by
    calc
      r = 1 * r := (one_mul r).symm
      _ ≤ r * r := mul_le_mul_of_nonneg_right hone hr.le
      _ = r ^ 2 := (pow_two r).symm
  have hcoef : 2 * a ≤ r ^ 2 * (w * eps) :=
    (div_le_iff₀ (mul_pos hw hepsReal)).mp (htr.trans hrsq)
  have hreal : 2 * r * a ≤ (eps : ℝ) * (w * r ^ 3) := by
    calc
      2 * r * a = r * (2 * a) := by ring
      _ ≤ r * (r ^ 2 * (w * eps)) := mul_le_mul_of_nonneg_left hcoef hr.le
      _ = (eps : ℝ) * (w * r ^ 3) := by ring
  refine ⟨r, hr, ?_⟩
  calc
    ENNReal.ofReal (2 * r) * area = ENNReal.ofReal (2 * r * a) := by
      rw [← ENNReal.ofReal_toReal harea, ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr.le)]
    _ ≤ ENNReal.ofReal ((eps : ℝ) * (w * r ^ 3)) := ENNReal.ofReal_le_ofReal hreal
    _ = (eps : ℝ≥0∞) * (omega * ENNReal.ofReal (r ^ 3)) := by
      rw [ENNReal.ofReal_mul hepsReal.le, ENNReal.ofReal_mul hw.le,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal homega_top]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

omit [CompleteSpace E] [T2Space M] [ConnectedSpace M] [LocallyPathConnectedSpace M]
  [SemilocallySimplyConnectedSpace M] [Inhabited M] in
private theorem cylinderAvrSecondCountable (I : ModelWithCorners ℝ E H) :
    SecondCountableTopology M := by
  let _ : SecondCountableTopology H := I.secondCountableTopology
  exact ChartedSpace.secondCountable_of_sigmaCompact H M
private local instance cylinderAvrMeasurable : MeasurableSpace M := borel M
private local instance cylinderAvrBorel : BorelSpace M := ⟨rfl⟩
private local instance cylinderAvrLiftMeasurable : MeasurableSpace (UniversalCover M) :=
  borel (UniversalCover M)
private local instance cylinderAvrLiftBorel : BorelSpace (UniversalCover M) := ⟨rfl⟩
private local instance cylinderAvrC1 : IsManifold I 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

omit [CompleteSpace E] in
theorem cylinderCover_ball_volume_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric (𝓡 2) SphereTwo)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover M)
    (hproduct : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        h.inner x v w + a * b)
    (p : M) (r : ℝ) (hr : 0 < r) :
    riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤
      ENNReal.ofReal (2 * r) *
        riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ := by
  let _ : SecondCountableTopology M := cylinderAvrSecondCountable (I := I)
  let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  let p' : UniversalCover M :=
    ⟨p, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (default : M) p)⟩
  let u := Psi.symm p'
  let gLift := UniversalCover.liftedMetric (I := I) g
  let gP := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross gLift Psi
  have hprod : ∀ (q : SphereTwo × ℝ)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q),
      gP.inner q v w = h.inner q.1 v.1 w.1 + v.2 * w.2 := by
    intro q v w
    change (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := I) g) Psi).inner
      q v w = _
    rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
    exact hproduct q.1 q.2 v.1 w.1 v.2 w.2
  have hopen : IsOpen (riemannianBallOf gLift p' r) :=
    isOpen_lt (continuous_riemannianEDist (I := I) gLift p') continuous_const
  have himage : (UniversalCover.proj : UniversalCover M → M) ''
      riemannianBallOf gLift p' r = riemannianBallOf g p r :=
    DifferentialGeometry.Geometry.Comparison.Volume.universalCover_image_ball_liftedMetric
      g p' r
  have hcover :=
    DifferentialGeometry.Geometry.Comparison.Volume.universalCover_volume_image_le_geometry
      g (riemannianBallOf gLift p' r) hopen
  rw [himage] at hcover
  have hcross :=
    DifferentialGeometry.Geometry.Comparison.Volume.riemannianBallOf_volume_pullbackMetricCross
      gLift Psi u r
  have hPu : Psi u = p' := Psi.apply_symm_apply p'
  rw [hPu] at hcross
  calc
    riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤
        riemannianVolumeMeasure (I := I) (M := UniversalCover M) gLift
          (riemannianBallOf gLift p' r) := hcover
    _ = riemannianVolumeMeasure (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (M := SphereTwo × ℝ) gP
        (riemannianBallOf gP u r) := hcross.symm
    _ ≤ ENNReal.ofReal (2 * r) *
        riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ :=
      cylinderAvr_product_ball_volume_le h gP hprod u r hr

omit [CompleteSpace E] in
theorem cylinderCover_asymptoticVolumeRatio_eq_zero
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 3)
    (h : SmoothRiemannianMetric (𝓡 2) SphereTwo)
    (Psi : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover M)
    (hproduct : ∀ (x : SphereTwo) (s : ℝ)
      (v w : TangentSpace (𝓡 2) x) (a b : ℝ),
      (UniversalCover.liftedMetric (I := I) g).inner (Psi (x, s))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (v, a))
          (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) I Psi (x, s) (w, b)) =
        h.inner x v w + a * b)
    (p : M) :
    DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio g p = 0 := by
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h) :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro eps heps _
  obtain ⟨r, hr, hsmall⟩ := cylinderAvr_linear_volume_bound
    (riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ)
    (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume 3)
    (measure_ne_top _ _)
    (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos 3).ne'
    (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top 3) eps heps
  have hratio : DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p r ≤ (eps : ℝ≥0∞) := by
    unfold DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio
    rw [hdim]
    apply (ENNReal.div_le_iff
      (mul_ne_zero (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos 3).ne'
        (ENNReal.ofReal_pos.mpr (pow_pos hr 3)).ne')
      (ENNReal.mul_ne_top (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top 3) ENNReal.ofReal_ne_top)).mpr
    exact (cylinderCover_ball_volume_le g h Psi hproduct p r hr).trans hsmall
  simpa only [bot_eq_zero, zero_add] using
    (DifferentialGeometry.Geometry.Comparison.Volume.asymptoticVolumeRatio_le_ratio g p hr).trans hratio

end DifferentialGeometry.Geometry.Comparison.Volume

end
