import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AsymptoticVolumeRatio
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossModelBallTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SurfaceProductVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CoverBallVolume
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Bundle Set MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance cylinderAvrSphereDimension :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
private local instance cylinderAvrSphereMeasurable : MeasurableSpace SphereTwo := borel SphereTwo
private local instance cylinderAvrSphereBorel : BorelSpace SphereTwo := ⟨rfl⟩
private local instance cylinderAvrProductMeasurable : MeasurableSpace (SphereTwo × ℝ) :=
  borel (SphereTwo × ℝ)
private local instance cylinderAvrProductBorel : BorelSpace (SphereTwo × ℝ) := ⟨rfl⟩

private theorem cylinderAvr_cast_apply {X : Type*}
    {m₁ m₂ : MeasurableSpace X} (hm : m₁ = m₂) (mu : @Measure X m₁) (U : Set X) :
    (cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) mu) U = mu U := by
  cases hm
  rfl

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
      lt_of_le_of_lt (surfaceProduct_snd_edist_le h gP hprod p q) hq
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
      rw [riemannianVolumeMeasure_product_real_of_inner_eq h gP hproduct,
        cylinderAvr_cast_apply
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
  let gP := Diffeomorph.pullbackMetricCross gLift Psi
  have hprod : ∀ (q : SphereTwo × ℝ)
      (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q),
      gP.inner q v w = h.inner q.1 v.1 w.1 + v.2 * w.2 := by
    intro q v w
    change (Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (I := I) g) Psi).inner
      q v w = _
    rw [Diffeomorph.pullbackMetricCross_inner]
    exact hproduct q.1 q.2 v.1 w.1 v.2 w.2
  have hopen : IsOpen (riemannianBallOf gLift p' r) :=
    isOpen_lt (continuous_riemannianEDist (I := I) gLift p') continuous_const
  have himage : (UniversalCover.proj : UniversalCover M → M) ''
      riemannianBallOf gLift p' r = riemannianBallOf g p r :=
    universalCover_image_ball_liftedMetric g p' r hr
  have hcover := universalCover_volume_image_le g (riemannianBallOf gLift p' r) hopen
  rw [himage] at hcover
  have hcross := riemannianBallOf_volume_pullbackMetricCross gLift Psi u r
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
    (p : M) : asymptoticVolumeRatio g p = 0 := by
  let _ : IsFiniteMeasure (riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro eps heps _
  obtain ⟨r, hr, hsmall⟩ := cylinderAvr_linear_volume_bound
    (riemannianVolumeMeasure (I := 𝓡 2) (M := SphereTwo) h univ)
    (euclideanUnitBallVolume 3) (measure_ne_top _ _)
    (euclideanUnitBallVolume_pos 3).ne' (euclideanUnitBallVolume_ne_top 3) eps heps
  have hratio : normalizedBallVolumeRatio g p r ≤ (eps : ℝ≥0∞) := by
    unfold normalizedBallVolumeRatio
    rw [hdim]
    apply (ENNReal.div_le_iff
      (mul_ne_zero (euclideanUnitBallVolume_pos 3).ne'
        (ENNReal.ofReal_pos.mpr (pow_pos hr 3)).ne')
      (ENNReal.mul_ne_top (euclideanUnitBallVolume_ne_top 3) ENNReal.ofReal_ne_top)).mpr
    exact (cylinderCover_ball_volume_le g h Psi hproduct p r hr).trans hsmall
  simpa only [bot_eq_zero, zero_add] using
    (asymptoticVolumeRatio_le_ratio g p hr).trans hratio

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

end
