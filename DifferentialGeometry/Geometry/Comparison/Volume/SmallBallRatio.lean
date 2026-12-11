module

public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import DifferentialGeometry.Geometry.Comparison.Volume.Ball.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball.ContinuityAtPositiveRadius
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.BallContinuity

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Metric Set Bundle Manifold Filter MeasureTheory
open scoped ENNReal Manifold _root_.Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison.Volume.Ball
open scoped ContDiff

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem smoothFramedBall_eq_small
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : Real} (hR : 0 < R)
    (hRexp : R < expDiffeoRadius (I := I) g hEnorm p) :
    framedExpDiffeo (I := I) g p '' ball (0 : E) R =
      Comparison.Convexity.smallNormalBall (I := I) p R := by
  classical
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzNorm : ‖z‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hz
    have hzExp : ‖z‖ < expDiffeoRadius (I := I) g hEnorm p :=
      hzNorm.trans hRexp
    have hvExp : Real.sqrt
        (g.inner p (normalFrame (I := I) g p z)
          (normalFrame (I := I) g p z)) <
        expDiffeoRadius (I := I) g hEnorm p := by
      simpa only [normalFrame_sqrt] using hzExp
    have hvSrc := expDiffeo_mem_of_lt (I := I) g hEnorm p hvExp
    have hvGp : Real.sqrt
        (g.inner p (normalFrame (I := I) g p z)
          (normalFrame (I := I) g p z)) < GaussLemma.metricCoerciveExpRadius (I := I) g p :=
      hvExp.trans_le (min_le_right _ _)
    have hzFramedSrc : z ∈ (framedExpDiffeo (I := I) g p).source := by
      rw [framedExp_source]
      exact hvSrc
    rw [Comparison.Convexity.mem_smallNormalBall, framedExp_eq_expMap (I := I) g p hzFramedSrc,
      framedExpMap_apply,
      GaussLemma.edist_exp_eq_radius (I := I) g p hEnorm hvGp,
      normalFrame_sqrt]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)).2 hzNorm
  · intro hq
    obtain ⟨v, hvExp, hvLen⟩ :=
      hopf_rinow_expMapIntrinsic_surjective_minimizing (I := I) g hEnorm p q
    have hdist : (Manifold.riemannianEDist I p q).toReal < R := by
      have hlt := (ENNReal.toReal_lt_toReal
        (riemannianEDist_ne_top (I := I) p q) ENNReal.ofReal_ne_top).2 hq
      simpa only [ENNReal.toReal_ofReal hR.le] using hlt
    have hvSmall : Real.sqrt (g.inner p (v : E) (v : E)) <
        expDiffeoRadius (I := I) g hEnorm p := by
      rw [hvLen]
      exact hdist.trans hRexp
    let z : E := (normalFrame (I := I) g p).symm v
    have hzFrame : normalFrame (I := I) g p z = v := by
      exact (normalFrame (I := I) g p).apply_symm_apply v
    have hzNorm : ‖z‖ = Real.sqrt (g.inner p (v : E) (v : E)) := by
      have h := normalFrame_sqrt (I := I) g p z
      rw [hzFrame] at h
      exact h.symm
    have hzBall : z ∈ ball (0 : E) R := by
      rw [mem_ball, dist_zero_right, hzNorm, hvLen]
      exact hdist
    refine ⟨z, hzBall, ?_⟩
    rw [framedExp_apply, hzFrame]
    calc
      NormalCoordinates.expMapDiffeo (I := I) g p
          (tangentSpaceModelContinuousLinearEquiv (I := I) p v) =
          Intrinsic.Geodesic.expMapIntrinsic (I := I) g hEnorm p v := by
        with_unfolding_all
          exact expDiffeo_eq_intr (I := I) g hEnorm p hvSmall
      _ = q := hvExp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private def smoothLocalBallVolume
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (p : M) (R : Real) : ENNReal :=
  let _ : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  riemannianVolumeMeasure (I := I) (M := M) g (ball p R)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem smoothLocalBall_eq_normal
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : Real} (hR : 0 < R)
    (hRexp : R < expDiffeoRadius (I := I) g hEnorm p) :
    smoothLocalBallVolume (I := I) g p R =
      riemannianVolumeMeasure (I := I) (M := M) g
        (framedExpDiffeo (I := I) g p '' ball (0 : E) R) := by
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hball : ball p R = Comparison.Convexity.smallNormalBall (I := I) p R :=
    Set.Subset.antisymm
      (metricBall_subset_smallNormalBall (I := I) (M := M))
      (smallNormalBall_subset_metricBall (I := I) (M := M))
  rw [smoothLocalBallVolume, hball]
  congr 1
  exact (smoothFramedBall_eq_small (I := I) g hEnorm p hR hRexp).symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem smoothExistsBallRatio
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (ε : Real) (hε : 0 < ε) :
    ∃ c : Real,
      c = Analysis.Integration.Measure.Parametric.paramDensity (I := I) g (framedExpDiffeo (I := I) g p) 0 ∧
      0 < c ∧ ∃ ρ : Real, 0 < ρ ∧ ∀ {r : Real}, 0 < r → r < ρ →
        ENNReal.ofReal ((1 - ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) 1)) ≤
          smoothLocalBallVolume (I := I) g p r ∧
        smoothLocalBallVolume (I := I) g p r ≤
          ENNReal.ofReal ((1 + ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) 1)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let Ψ := framedExpDiffeo (I := I) g p
  let f : E → Real := Analysis.Integration.Measure.Parametric.paramDensity (I := I) g Ψ
  have hzero : (0 : E) ∈ Ψ.source := by
    simpa only [Ψ] using zero_mem_framedExp_source (I := I) g p
  have hfpos : 0 < f 0 := by
    exact Analysis.Integration.Measure.Parametric.paramDensity_pos (I := I) g Ψ hzero
  refine ⟨f 0, by rfl, hfpos, ?_⟩
  have hcont : ContinuousWithinAt f Ψ.source 0 := by
    exact (Analysis.Integration.Measure.Parametric.paramDensity_contOn (I := I) g Ψ) 0 hzero
  obtain ⟨δ, hδ, hclose⟩ :=
    (Metric.continuousWithinAt_iff.mp hcont) (ε * f 0) (mul_pos hε hfpos)
  obtain ⟨s, hs, hsource⟩ := InjectivityRadius.exists_framed_ball (I := I) g p
  let e : Real := expDiffeoRadius (I := I) g hEnorm p
  let ρ : Real := min δ (min s e)
  have he : 0 < e := by
    simpa only [e] using expDiffeoRadius_pos (I := I) g hEnorm p
  have hρ : 0 < ρ := by
    simpa only [ρ] using lt_min hδ (lt_min hs he)
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ
  have hrδ : r < δ := hrρ.trans_le (min_le_left _ _)
  have hrs : r < s :=
    hrρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hre : r < expDiffeoRadius (I := I) g hEnorm p := by
    simpa only [e] using
      hrρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrsource : ball (0 : E) r ⊆ Ψ.source := by
    simpa only [Ψ] using (_root_.Metric.ball_subset_ball hrs.le).trans hsource
  have hdens (z : E) (hz : z ∈ ball (0 : E) r) :
      (1 - ε) * f 0 ≤ f z ∧ f z ≤ (1 + ε) * f 0 := by
    have hzδ : dist z (0 : E) < δ :=
      (Metric.mem_ball.mp hz).trans hrδ
    have hzclose := hclose (hrsource hz) hzδ
    rw [Real.dist_eq] at hzclose
    exact ⟨by nlinarith [neg_lt_of_abs_lt hzclose],
      by nlinarith [lt_of_abs_lt hzclose]⟩
  have hlow :
      ENNReal.ofReal ((1 - ε) * f 0) *
          (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) r) ≤
        riemannianVolumeMeasure (I := I) (M := M) g
          (Ψ '' ball (0 : E) r) := by
    exact Analysis.Integration.Measure.Parametric.param_vol_ge (I := I) g Ψ measurableSet_ball hrsource
      (fun z hz => (hdens z hz).1)
  have hupp :
      riemannianVolumeMeasure (I := I) (M := M) g
          (Ψ '' ball (0 : E) r) ≤
        ENNReal.ofReal ((1 + ε) * f 0) *
          (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) r) := by
    rw [Analysis.Integration.Measure.Parametric.riemannianVolumeMeasure_image_param_eq
      (I := I) g Ψ measurableSet_ball hrsource]
    calc
      (∫⁻ z in ball (0 : E) r, ENNReal.ofReal (f z)
          ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E))) ≤
          ∫⁻ _z in ball (0 : E) r, ENNReal.ofReal ((1 + ε) * f 0)
            ∂(Analysis.Integration.Measure.Chart.modelHaar (E := E)) := by
        refine MeasureTheory.setLIntegral_mono' measurableSet_ball ?_
        intro z hz
        exact ENNReal.ofReal_le_ofReal (hdens z hz).2
      _ = ENNReal.ofReal ((1 + ε) * f 0) *
          (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) r) := by
        rw [MeasureTheory.setLIntegral_const]
  have hball : smoothLocalBallVolume (I := I) g p r =
      riemannianVolumeMeasure (I := I) (M := M) g
        (Ψ '' ball (0 : E) r) := by
    exact smoothLocalBall_eq_normal (I := I) g hEnorm p hr hre
  constructor
  · rw [hball]
    simpa only [f, Ψ, modelHaar_ball (E := E) hr] using hlow
  · rw [hball]
    simpa only [f, Ψ, modelHaar_ball (E := E) hr] using hupp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem smoothExistsEuclidRatio
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (ε : Real) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ : Real, 0 < ρ ∧ ∀ {r : Real}, 0 < r → r < ρ →
      ENNReal.ofReal (1 - ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) ≤
        smoothLocalBallVolume (I := I) g p r ∧
      smoothLocalBallVolume (I := I) g p r ≤
        ENNReal.ofReal (1 + ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) := by
  obtain ⟨c, hc, _hcpos, ρ, hρ, hratio⟩ :=
    smoothExistsBallRatio (I := I) g hEnorm p ε hε
  have hhaar :
      ENNReal.ofReal c * (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) 1) =
        (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1) := by
    have h := congrArg (fun μ : MeasureTheory.Measure E => μ (ball (0 : E) 1))
      (Bishop.framedDens_haar (I := I) g p)
    simpa only [smul_apply, smul_eq_mul, hc] using h
  have hoflow : ENNReal.ofReal ((1 - ε) * c) =
      ENNReal.ofReal (1 - ε) * ENNReal.ofReal c :=
    ENNReal.ofReal_mul (sub_nonneg.mpr hε1.le)
  have hofupp : ENNReal.ofReal ((1 + ε) * c) =
      ENNReal.ofReal (1 + ε) * ENNReal.ofReal c :=
    ENNReal.ofReal_mul (by positivity)
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ
  obtain ⟨hlow, hupp⟩ := hratio hr hrρ
  constructor
  · calc
      ENNReal.ofReal (1 - ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) =
          ENNReal.ofReal ((1 - ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) 1)) := by
        rw [hoflow, ← hhaar]
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ smoothLocalBallVolume (I := I) g p r := hlow
  · calc
      smoothLocalBallVolume (I := I) g p r ≤
          ENNReal.ofReal ((1 + ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) 1)) := hupp
      _ = ENNReal.ofReal (1 + ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) := by
        rw [hofupp, ← hhaar]
        simp only [mul_assoc, mul_comm, mul_left_comm]

private theorem model_unitBall_volume_eq :
    (volume : Measure E) (Metric.ball (0 : E) 1) =
      DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  let : Nonempty (Fin (Module.finrank ℝ E)) :=
    Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  simp only [DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume, InnerProductSpace.volume_ball,
    finrank_euclideanSpace, Fintype.card_fin]

variable [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianBallOf_volume_small_radius_bounds
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
      ENNReal.ofReal (1 - ε) *
          (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
            ENNReal.ofReal (r ^ Module.finrank ℝ E)) ≤
        riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ∧
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) ≤
        ENNReal.ofReal (1 + ε) *
          (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
            ENNReal.ofReal (r ^ Module.finrank ℝ E)) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hvolume (r : ℝ) : smoothLocalBallVolume (I := I) g p r =
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) := by
    let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
    change riemannianVolumeMeasure (I := I) (M := M) g (Metric.ball p r) = _
    congr 1
    ext z
    simp only [Metric.mem_ball, riemannianBallOf, Set.mem_ofPred_eq]
    rw [dist_comm, HopfRinow.riemMetric_dist_eq (I := I)]
    change (Manifold.riemannianEDist I p z).toReal < r ↔
      Manifold.riemannianEDist I p z < ENNReal.ofReal r
    exact (ENNReal.lt_ofReal_iff_toReal_lt
      (riemannianEDist_ne_top (I := I) p z)).symm
  obtain ⟨ρ, hρ, hbounds⟩ := smoothExistsEuclidRatio (I := I) g hEnorm p ε hε hε1
  refine ⟨ρ, hρ, ?_⟩
  intro r hr hrρ
  simpa only [hvolume, model_unitBall_volume_eq, mul_comm] using hbounds hr hrρ

end DifferentialGeometry.Geometry.Comparison.Volume

end

end

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Comparison.Volume

open _root_.Bundle _root_.Manifold Filter Set MeasureTheory
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Volume.Ball
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

private theorem tendsto_one_of_eventual_real_bounds
    {α : Type*} {l : Filter α} {f : α → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ a in l,
      ENNReal.ofReal (1 - ε) ≤ f a ∧ f a ≤ ENNReal.ofReal (1 + ε)) :
    Tendsto f l (𝓝 1) := by
  have hfinite : ∀ᶠ a in l, f a ≠ ⊤ := by
    filter_upwards [h (1 / 2) (by norm_num) (by norm_num)] with a ha
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha.2
  have hreal : Tendsto (fun a => (f a).toReal) l (𝓝 (1 : ℝ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    filter_upwards [h δ hδ hδ1, hfinite] with a ha hfin
    have hlo := ENNReal.toReal_mono hfin ha.1
    have hhi := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha.2
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1.le)] at hlo
    rw [ENNReal.toReal_ofReal (by linarith only [hδ] : 0 ≤ 1 + δ)] at hhi
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith only [hlo, hδε], by linarith only [hhi, hδε]⟩
  have hback : (fun a => ENNReal.ofReal (f a).toReal) =ᶠ[l] f := by
    filter_upwards [hfinite] with a ha
    exact ENNReal.ofReal_toReal ha
  simpa only [_root_.ENNReal.ofReal_one] using (ENNReal.tendsto_ofReal hreal).congr' hback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [ConnectedSpace M]

private local instance smallBallModelMeasurable : MeasurableSpace E := borel E
private local instance smallBallModelBorel : BorelSpace E := ⟨rfl⟩
private local instance smallBallMeasurable : MeasurableSpace M := borel M
private local instance smallBallBorel : BorelSpace M := ⟨rfl⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem tendsto_normalizedBallVolumeRatio_nhdsGT_zero
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    Tendsto (DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio g p) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  apply tendsto_one_of_eventual_real_bounds
  intro ε hε hε1
  obtain ⟨ρ, hρ, hbounds⟩ := riemannianBallOf_volume_small_radius_bounds
    g hcomplete p hε hε1
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  have hden0 : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
      ENNReal.ofReal (r ^ Module.finrank ℝ E) ≠ 0 :=
    mul_ne_zero (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos _).ne'
      (ENNReal.ofReal_pos.mpr (pow_pos hr.1 _)).ne'
  have hdent : DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
      ENNReal.ofReal (r ^ Module.finrank ℝ E) ≠ ⊤ :=
    ENNReal.mul_ne_top (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top _) ENNReal.ofReal_ne_top
  obtain ⟨hlo, hhi⟩ := hbounds r hr.1 hr.2
  constructor
  · exact (ENNReal.le_div_iff_mul_le (Or.inl hden0) (Or.inl hdent)).mpr hlo
  · exact (ENNReal.div_le_iff hden0 hdent).mpr hhi

theorem tendsto_riemannianBallOf_volume_div_pow_nhdsGT_zero
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    Tendsto (fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r) /
        ENNReal.ofReal (r ^ Module.finrank ℝ E))
      (𝓝[>] (0 : ℝ)) (𝓝 (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E))) := by
  have hlim := ENNReal.Tendsto.const_mul
    (a := DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E))
    (tendsto_normalizedBallVolumeRatio_nhdsGT_zero g hcomplete p) (Or.inl one_ne_zero)
  rw [mul_one] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro r
  unfold DifferentialGeometry.Geometry.Comparison.Volume.normalizedBallVolumeRatio
  simpa only [mul_div_assoc] using
    (ENNReal.mul_div_mul_left
      (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r))
      (ENNReal.ofReal (r ^ Module.finrank ℝ E))
      (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_pos _).ne' (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top _))

theorem tendsto_riemannianBallOf_realVolume_div_pow_nhdsGT_zero
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    Tendsto (fun r : ℝ =>
      (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)).toReal /
        r ^ Module.finrank ℝ E)
      (𝓝[>] (0 : ℝ)) (𝓝 (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E)).toReal) := by
  have hlim := (ENNReal.tendsto_toReal (DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume_ne_top _)).comp
    (tendsto_riemannianBallOf_volume_div_pow_nhdsGT_zero g hcomplete p)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hrpos : 0 < r := hr
  simp only [Function.comp_apply, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (pow_nonneg hrpos.le _)]

private theorem riemannianBallOf_volume_continuity_data
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) R ∧
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p R) ≠ ⊤ := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g := fun x v =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hcont : ContinuousAt (fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) R := by
    have h := DifferentialGeometry.Analysis.Integration.Measure.Riemannian.continuousAt_riemannianBallOf_volume
      (I := I) (M := M) g hcomplete p hR
    have hpath : ContinuousAt (fun r : ℝ => (p, r)) R :=
      (continuousAt_const (y := p) : ContinuousAt (fun _ : ℝ => p) R).prodMk continuousAt_id
    exact h.comp hpath
  exact ⟨hcont, (Segment.Polar.segmentBall_vol_fin (I := I) g hEnorm p (R := R)).ne⟩

theorem continuousAt_riemannianBallOf_volume
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) R :=
  (riemannianBallOf_volume_continuity_data g hcomplete p hR).1

theorem continuousAt_riemannianBallOf_realVolume_div_pow
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g)
    (p : M) {R : ℝ} (hR : 0 < R) :
    ContinuousAt (fun r : ℝ =>
      (riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)).toReal /
        r ^ Module.finrank ℝ E) R := by
  obtain ⟨hvol, hfinite⟩ := riemannianBallOf_volume_continuity_data g hcomplete p hR
  exact ((ENNReal.continuousAt_toReal hfinite).comp
    (f := fun r : ℝ =>
      riemannianVolumeMeasure (I := I) (M := M) g (riemannianBallOf g p r)) hvol).div
    (continuousAt_id.pow _) (pow_ne_zero _ hR.ne')

end DifferentialGeometry.Geometry.Comparison.Volume

end
