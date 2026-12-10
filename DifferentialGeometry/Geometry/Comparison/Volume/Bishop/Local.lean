module

public import DifferentialGeometry.Geometry.Comparison.Volume.Ball.Basic
public import DifferentialGeometry.Geometry.Comparison.Volume.BishopGromovLocal
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.VolumePushforward

@[expose] public section


noncomputable section

open Metric Set Bundle
open scoped ENNReal Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Comparison.Volume.Bishop

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (∞ : WithTop ℕ∞) M] [T2Space M] [SigmaCompactSpace M]

attribute [local instance] borelMeasurableSpace
attribute [local instance] Exponential.instBorelSpace_differentialGeometry

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem framedBall_eq_small
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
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
    have hvSource := expDiffeo_mem_of_lt (I := I) g hEnorm p hvExp
    have hvGp : Real.sqrt
        (g.inner p (normalFrame (I := I) g p z)
          (normalFrame (I := I) g p z)) < GaussLemma.metricCoerciveExpRadius (I := I) g p :=
      hvExp.trans_le (min_le_right _ _)
    have hzFramedSource : z ∈ (framedExpDiffeo (I := I) g p).source := by
      rw [framedExp_source]
      exact hvSource
    rw [Comparison.Convexity.mem_smallNormalBall, framedExp_eq_expMap (I := I) g p hzFramedSource,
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
def localBallVolume
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (p : M) (R : Real) : ENNReal :=
  letI : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  riemannianVolumeMeasure (I := I) (M := M) g (ball p R)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem localBall_eq_normal
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : Real} (hR : 0 < R)
    (hRexp : R < expDiffeoRadius (I := I) g hEnorm p) :
    localBallVolume (I := I) g p R = normalBallVolume (I := I) g p R := by
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have hball : ball p R = Comparison.Convexity.smallNormalBall (I := I) p R :=
    Set.Subset.antisymm
      (Ball.metricBall_subset_smallNormalBall (I := I) (M := M))
      (Ball.smallNormalBall_subset_metricBall (I := I) (M := M))
  rw [localBallVolume, normalBallVolume, hball]
  congr 1
  exact (framedBall_eq_small (I := I) g hEnorm p hR hRexp).symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_ball_ratio
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (ε : Real) (hε : 0 < ε) :
    ∃ c : Real,
      c = Analysis.Integration.Measure.Parametric.paramDensity (I := I) g (framedExpDiffeo (I := I) g p) 0 ∧
      0 < c ∧ ∃ ρ : Real, 0 < ρ ∧ ∀ {r : Real}, 0 < r → r < ρ →
        ENNReal.ofReal ((1 - ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) 1)) ≤
          localBallVolume (I := I) g p r ∧
        localBallVolume (I := I) g p r ≤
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
  have hball : localBallVolume (I := I) g p r =
      riemannianVolumeMeasure (I := I) (M := M) g
        (Ψ '' ball (0 : E) r) := by
    rw [localBall_eq_normal (I := I) g hEnorm p hr hre]
    rfl
  constructor
  · rw [hball]
    simpa only [f, Ψ, Ball.modelHaar_ball (E := E) hr] using hlow
  · rw [hball]
    simpa only [f, Ψ, Ball.modelHaar_ball (E := E) hr] using hupp

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_euclid_ratio
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (ε : Real) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ : Real, 0 < ρ ∧ ∀ {r : Real}, 0 < r → r < ρ →
      ENNReal.ofReal (1 - ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) ≤
        localBallVolume (I := I) g p r ∧
      localBallVolume (I := I) g p r ≤
        ENNReal.ofReal (1 + ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) := by
  obtain ⟨c, hc, _hcpos, ρ, hρ, hratio⟩ :=
    exists_ball_ratio (I := I) g hEnorm p ε hε
  have hhaar :
      ENNReal.ofReal c * (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) 1) =
        (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1) := by
    have h := congrArg (fun μ : MeasureTheory.Measure E => μ (ball (0 : E) 1))
      (framedDens_haar (I := I) g p)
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
      _ ≤ localBallVolume (I := I) g p r := hlow
  · calc
      localBallVolume (I := I) g p r ≤
          ENNReal.ofReal ((1 + ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank Real E) *
              (Analysis.Integration.Measure.Chart.modelHaar (E := E)) (ball (0 : E) 1)) := hupp
      _ = ENNReal.ofReal (1 + ε) *
          (ENNReal.ofReal (r ^ Module.finrank Real E) *
            (MeasureTheory.volume : MeasureTheory.Measure E) (ball (0 : E) 1)) := by
        rw [hofupp, ← hhaar]
        simp only [mul_assoc, mul_comm, mul_left_comm]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem localBall_cross
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (q : Real) (hq : 0 ≤ q)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ ρ : Real, 0 < ρ ∧
      ENNReal.ofReal ρ < InjectivityRadius.injRadius (I := I) g p ∧
      ∀ {r R : Real}, 0 < r → r ≤ R → R < ρ →
        localBallVolume (I := I) g p R *
            ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank Real E - 1) r) ≤
          localBallVolume (I := I) g p r *
            ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
  obtain ⟨ri, hri, hiinj⟩ :=
    InjectivityRadius.exists_pos_injOn_tangent_ball (I := I) g p
  let re : Real := expDiffeoRadius (I := I) g hEnorm p
  let a : Real := min re ri
  let ρ : Real := a / 2
  have hre : 0 < re := by
    simpa only [re] using expDiffeoRadius_pos (I := I) g hEnorm p
  have ha : 0 < a := by
    simpa only [a] using lt_min hre hri
  have hρ : 0 < ρ := by
    simpa only [ρ] using div_pos ha (by norm_num : (0 : Real) < 2)
  have hρa : ρ < a := by
    dsimp only [ρ]
    linarith
  have hρre : ρ < re := hρa.trans_le (min_le_left _ _)
  have hρri : ρ < ri := hρa.trans_le (min_le_right _ _)
  have hriMem : ENNReal.ofReal ri ∈ InjectivityRadius.injRadiusSet (I := I) g p := by
    rw [InjectivityRadius.mem_injRadiusSet_iff]
    simpa only [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)] using hiinj
  have hρinj : ENNReal.ofReal ρ < InjectivityRadius.injRadius (I := I) g p := by
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ.le).2 hρri).trans_le
      (InjectivityRadius.le_injRadius_of_mem (I := I) g p hriMem)
  have hlocal : ∀ {s : Real}, 0 < s → s < re →
      localBallVolume (I := I) g p s =
        riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | Manifold.riemannianEDist I p y < ENNReal.ofReal s} := by
    intro s hs hse
    rw [localBall_eq_normal (I := I) g hEnorm p hs hse, normalBallVolume,
      framedBall_eq_small (I := I) g hEnorm p hs hse]
    rfl
  let n : Nat := Module.finrank Real E
  let c : Real := (n : Real) * Volume.Model.euclideanUnitBallVolume n
  have hc : 0 < c := by
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (Volume.Model.euclideanUnitBallVolume_pos n)
  have hmodel : ∀ s : Real,
      Volume.Model.modelVolume (-(q ^ 2)) n s =
        c * hyperbolicRadialVolume q (n - 1) s := by
    intro s
    simpa only [c, n] using Volume.Model.modelVolume_neg_sq q n s hq
  refine ⟨ρ, hρ, hρinj, ?_⟩
  intro r R hr hrR hRρ
  have hR : 0 < R := hr.trans_le hrR
  have hRexp : R < re := hRρ.trans hρre
  have hrexp : r < re := hrR.trans_lt hRexp
  have hRicOn : BonnetMyers.ricciBoundedBelowOn (I := I) g
      {y : M | Manifold.riemannianEDist I p y < ENNReal.ofReal R}
      (((Module.finrank Real E - 1 : Nat) : Real) * (-(q ^ 2))) := by
    simpa only [mul_neg] using
      (BonnetMyers.ricciBoundedBelowOn_of_global (I := I) (g := g) hRic)
  have hcross := modelVolume_cross_endpoint_of_ricciBoundedBelowOn
    (I := I) (K := -(q ^ 2)) g hEnorm p hr hrR
      (fun hK => by nlinarith [sq_nonneg q]) hRicOn
  rw [hlocal hR hRexp, hlocal hr hrexp]
  have hcross' : riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | Manifold.riemannianEDist I p y < ENNReal.ofReal R} *
        (ENNReal.ofReal c *
          ENNReal.ofReal (hyperbolicRadialVolume q (n - 1) r)) ≤
      (ENNReal.ofReal c *
          ENNReal.ofReal (hyperbolicRadialVolume q (n - 1) R)) *
        riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | Manifold.riemannianEDist I p y < ENNReal.ofReal r} := by
    simpa only [n, hmodel, ENNReal.ofReal_mul hc.le] using hcross
  have hcancel : ENNReal.ofReal c *
      (riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | Manifold.riemannianEDist I p y < ENNReal.ofReal R} *
        ENNReal.ofReal (hyperbolicRadialVolume q (n - 1) r)) ≤
      ENNReal.ofReal c *
        (ENNReal.ofReal (hyperbolicRadialVolume q (n - 1) R) *
          riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | Manifold.riemannianEDist I p y < ENNReal.ofReal r}) := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hcross'
  have hout := (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp hcancel
  simpa only [n, mul_comm, mul_left_comm, mul_assoc] using hout

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem localBall_cross_of_complete_metric
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) (q : Real) (hq : 0 ≤ q)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M := inferInstance
    letI : CompleteSpace M := hcomplete.complete
    ∃ ρ : Real, 0 < ρ ∧
      ENNReal.ofReal ρ < InjectivityRadius.injRadius (I := I) g p ∧
      ∀ {r R : Real}, 0 < r → r ≤ R → R < ρ →
        localBallVolume (I := I) g p R *
            ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank Real E - 1) r) ≤
          localBallVolume (I := I) g p r *
            ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank Real E - 1) R) := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact localBall_cross (I := I) (M := M) g hEnorm p q hq hRic

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem localBall_ratio
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [T3Space M] [ConnectedSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (q : Real) (hq : 0 ≤ q)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    ∃ ρ : Real, 0 < ρ ∧
      ENNReal.ofReal ρ < InjectivityRadius.injRadius (I := I) g p ∧
      letI : MetricSpace M :=
        HopfRinow.riemMetricSpace (I := I) (M := M)
      AntitoneOn
        (fun R => riemannianVolumeMeasure (I := I) (M := M) g (ball p R) /
          ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank Real E - 1) R))
        (Ioo (0 : Real) ρ) := by
  obtain ⟨ρ, hρ, hρinj, hcross⟩ :=
    localBall_cross (I := I) g hEnorm p q hq hRic
  refine ⟨ρ, hρ, hρinj, ?_⟩
  intro r hr R hR hrR
  have hmr : 0 < hyperbolicRadialVolume q (Module.finrank Real E - 1) r :=
    hyperbolicRadialVolume_pos hq hr.1
  have hmR : 0 < hyperbolicRadialVolume q (Module.finrank Real E - 1) R :=
    hyperbolicRadialVolume_pos hq hR.1
  have hmr0 : ENNReal.ofReal
      (hyperbolicRadialVolume q (Module.finrank Real E - 1) r) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hmr
  have hmR0 : ENNReal.ofReal
      (hyperbolicRadialVolume q (Module.finrank Real E - 1) R) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hmR
  rw [ENNReal.div_le_iff hmR0 ENNReal.ofReal_ne_top]
  rw [← ENNReal.mul_div_right_comm]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hmr0) (Or.inl ENNReal.ofReal_ne_top)]
  exact hcross hr.1 hrR hR.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem localBall_ratio_of_complete_metric
    [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M)
    (hcomplete : RiemannianMetricComplete (I := I) g)
    (p : M) (q : Real) (hq : 0 ≤ q)
    (hRic : BonnetMyers.RicciBoundedBelow (I := I) g
      (-(((Module.finrank Real E - 1 : Nat) : Real) * q ^ 2))) :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
        (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    letI : PseudoEMetricSpace M := inferInstance
    letI : CompleteSpace M := hcomplete.complete
    ∃ ρ : Real, 0 < ρ ∧
      ENNReal.ofReal ρ < InjectivityRadius.injRadius (I := I) g p ∧
      letI : MetricSpace M :=
        HopfRinow.riemMetricSpace (I := I) (M := M)
      AntitoneOn
        (fun R => riemannianVolumeMeasure (I := I) (M := M) g (ball p R) /
          ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank Real E - 1) R))
        (Ioo (0 : Real) ρ) := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := inferInstance
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g := by
    intro x v
    exact DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  exact localBall_ratio (I := I) (M := M) g hEnorm p q hq hRic

end DifferentialGeometry.Geometry.Comparison.Volume.Bishop

end
