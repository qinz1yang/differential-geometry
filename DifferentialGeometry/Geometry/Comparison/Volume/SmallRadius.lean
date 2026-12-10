module

public import DifferentialGeometry.Geometry.Comparison.Volume.AsymptoticVolumeRatio
public import DifferentialGeometry.Analysis.Integration.Interval.AsymptoticRatio
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Asymptotics
public import Mathlib.MeasureTheory.Measure.OpenPos
public import DifferentialGeometry.Geometry.Comparison.Convexity.Geodesic

public section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Analysis.Integration.Measure.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]

attribute [local instance] Analysis.Integration.Measure.Riemannian.borelMeasurableSpace
attribute [local instance] Exponential.instBorelSpace_differentialGeometry

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
variable [PseudoEMetricSpace M] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

theorem volume_unitBall_eq_ofReal_euclideanUnitBallVolume :
    (volume : Measure E) (Metric.ball (0 : E) 1) =
      ENNReal.ofReal (Volume.Model.euclideanUnitBallVolume (Module.finrank ℝ E)) := by
  let _ : Nontrivial E :=
    Module.nontrivial_of_finrank_pos
      (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E)))
  rw [InnerProductSpace.volume_ball]
  simp [Volume.Model.euclideanUnitBallVolume]

theorem framedBall_eq_small_smooth [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : ℝ} (hR : 0 < R)
    (hRexp : R < expDiffeoRadius (I := I) g hEnorm p) :
    framedExpDiffeo (I := I) g p '' Metric.ball (0 : E) R =
      Comparison.Convexity.smallNormalBall (I := I) p R := by
  classical
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzNorm : ‖z‖ < R := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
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
    have hdist : (riemannianEDist I p q).toReal < R := by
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
    have hzBall : z ∈ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right, hzNorm, hvLen]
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

theorem ballVolume_eq_framedExp_image [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {R : ℝ} (hR : 0 < R)
    (hRexp : R < expDiffeoRadius (I := I) g hEnorm p) :
    AsymptoticVolumeRatio.ballVolume g p R =
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
        (framedExpDiffeo (I := I) g p '' Metric.ball (0 : E) R) := by
  rw [framedBall_eq_small_smooth (I := I) g hEnorm p hR hRexp]
  unfold AsymptoticVolumeRatio.ballVolume
  congr 1

theorem exists_ballVolume_chart_ratio [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ,
      c = Analysis.Integration.Measure.Parametric.paramDensity (I := I) g (framedExpDiffeo (I := I) g p) 0 ∧
      0 < c ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ {r : ℝ}, 0 < r → r < ρ →
        ENNReal.ofReal ((1 - ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
              (modelHaar (E := E)) (Metric.ball (0 : E) 1)) ≤
          AsymptoticVolumeRatio.ballVolume g p r ∧
        AsymptoticVolumeRatio.ballVolume g p r ≤
          ENNReal.ofReal ((1 + ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
              (modelHaar (E := E)) (Metric.ball (0 : E) 1)) := by
  classical
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 :=
    framedExpDiffeo (I := I) g p
  let f : E → ℝ := Analysis.Integration.Measure.Parametric.paramDensity (I := I) g Ψ
  have hzero : (0 : E) ∈ Ψ.source := by
    simpa only [Ψ] using zero_mem_framedExp_source (I := I) g p
  have hcpos : 0 < f 0 := Analysis.Integration.Measure.Parametric.paramDensity_pos (I := I) g Ψ hzero
  have hfcont : ContinuousAt f 0 :=
    ((Analysis.Integration.Measure.Parametric.paramDensity_contOn (I := I) g Ψ) 0 hzero).continuousAt
      (Ψ.open_source.mem_nhds hzero)
  let c : ℝ := f 0
  have hlim :=
    DifferentialGeometry.Analysis.Integration.tendsto_lintegral_ball_div_volume
      (E := E) hfcont hcpos
  have hvol : (volume : Measure E) =
      ENNReal.ofReal c • modelHaar (E := E) := by
    simpa only [c, Ψ] using (Bishop.framedDens_haar (I := I) g p).symm
  have hlimChart : Tendsto (fun r : ℝ =>
      (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
        ∂(modelHaar (E := E))) /
        (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
          (modelHaar (E := E)) (Metric.ball (0 : E) 1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (ENNReal.ofReal c)) := by
    refine hlim.congr' ?_
    filter_upwards with r
    have hnum : (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
          ∂(volume : Measure E)) =
        ENNReal.ofReal c *
          ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
            ∂(modelHaar (E := E)) := by
      rw [hvol, setLIntegral_smul_measure, smul_eq_mul]
    have hden : (volume : Measure E) (Metric.ball (0 : E) 1) =
        ENNReal.ofReal c *
          (modelHaar (E := E)) (Metric.ball (0 : E) 1) := by
      rw [hvol, smul_apply, smul_eq_mul]
    rw [hnum, hden]
    rw [show ENNReal.ofReal (r ^ Module.finrank ℝ E) *
          (ENNReal.ofReal c *
            (modelHaar (E := E)) (Metric.ball (0 : E) 1)) =
        ENNReal.ofReal c *
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (modelHaar (E := E)) (Metric.ball (0 : E) 1)) by ac_rfl]
    exact ENNReal.mul_div_mul_left _
      (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        (modelHaar (E := E)) (Metric.ball (0 : E) 1))
      (ENNReal.ofReal_pos.2 hcpos).ne' ENNReal.ofReal_ne_top
  have hlow_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal ((1 - ε) * c) ≤
        (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
          ∂(modelHaar (E := E))) /
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (modelHaar (E := E)) (Metric.ball (0 : E) 1)) := by
    rcases lt_or_ge ε 1 with hεlt | hεge
    · have htarget : ENNReal.ofReal ((1 - ε) * c) <
          ENNReal.ofReal c := by
        refine (ENNReal.ofReal_lt_ofReal_iff hcpos).2 ?_
        have hlt : 1 - ε < 1 := by linarith
        simpa using mul_lt_mul_of_pos_right hlt hcpos
      exact ((tendsto_order.1 hlimChart).1 _ htarget).mono
        fun r hr => hr.le
    · have hnonpos : (1 - ε) * c ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hcpos.le
      refine Eventually.of_forall fun r => ?_
      rw [ENNReal.ofReal_eq_zero.2 hnonpos]
      exact bot_le
  have hupp_ev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
        ∂(modelHaar (E := E))) /
        (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
          (modelHaar (E := E)) (Metric.ball (0 : E) 1)) ≤
      ENNReal.ofReal ((1 + ε) * c) := by
    have htarget : ENNReal.ofReal c < ENNReal.ofReal ((1 + ε) * c) := by
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      have hlt : (1 : ℝ) < 1 + ε := by linarith
      simpa using mul_lt_mul_of_pos_right hlt hcpos
    exact ((tendsto_order.1 hlimChart).2 _ htarget).mono fun r hr => hr.le
  have hDpos : 0 < (modelHaar (E := E)) (Metric.ball (0 : E) 1) := by
    have hvolunit : 0 < (volume : Measure E) (Metric.ball (0 : E) 1) :=
      Metric.measure_ball_pos volume (0 : E) one_pos
    have hhaar_unit : ENNReal.ofReal c *
        (modelHaar (E := E)) (Metric.ball (0 : E) 1) =
        (volume : Measure E) (Metric.ball (0 : E) 1) := by
      have := congrArg (fun μ : Measure E => μ (Metric.ball (0 : E) 1))
        (Bishop.framedDens_haar (I := I) g p)
      simpa only [c, Ψ, smul_apply, smul_eq_mul] using this
    have hprodpos : 0 < ENNReal.ofReal c *
        (modelHaar (E := E)) (Metric.ball (0 : E) 1) := by
      rw [hhaar_unit]
      exact hvolunit
    exact pos_of_mul_pos_right hprodpos (ENNReal.ofReal_pos.2 hcpos).le
  have hDtop : (modelHaar (E := E)) (Metric.ball (0 : E) 1) ≠ ⊤ := by
    have hvoltop : (volume : Measure E) (Metric.ball (0 : E) 1) ≠ ⊤ :=
      (measure_ball_lt_top (μ := (volume : Measure E))).ne
    intro htop
    apply hvoltop
    have hhaar_unit : ENNReal.ofReal c *
        (modelHaar (E := E)) (Metric.ball (0 : E) 1) =
        (volume : Measure E) (Metric.ball (0 : E) 1) := by
      have := congrArg (fun μ : Measure E => μ (Metric.ball (0 : E) 1))
        (Bishop.framedDens_haar (I := I) g p)
      simpa only [c, Ψ, smul_apply, smul_eq_mul] using this
    rw [← hhaar_unit, htop, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 hcpos).ne']
  obtain ⟨s, hs, hsource⟩ := InjectivityRadius.exists_framed_ball (I := I) g p
  let e : ℝ := expDiffeoRadius (I := I) g hEnorm p
  have he : 0 < e := by
    simpa only [e] using expDiffeoRadius_pos (I := I) g hEnorm p
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      AsymptoticVolumeRatio.ballVolume g p r =
        ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
          ∂(modelHaar (E := E)) := by
    have hrexp : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < e :=
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
        (Iio_mem_nhds he)
    have hrsrc : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        Metric.ball (0 : E) r ⊆ Ψ.source := by
      have : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < s :=
        (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left)
          (Iio_mem_nhds hs)
      filter_upwards [this] with r hr
      exact (_root_.Metric.ball_subset_ball hr.le).trans hsource
    filter_upwards [self_mem_nhdsWithin, hrexp, hrsrc] with r hr hre hrs
    rw [ballVolume_eq_framedExp_image (I := I) g hEnorm p hr hre]
    exact Analysis.Integration.Measure.Parametric.riemannianVolumeMeasure_image_param_eq (I := I) g Ψ
      measurableSet_ball hrs
  have hcombined : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      AsymptoticVolumeRatio.ballVolume g p r =
          ∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
            ∂(modelHaar (E := E)) ∧
      ENNReal.ofReal ((1 - ε) * c) ≤
        (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
          ∂(modelHaar (E := E))) /
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (modelHaar (E := E)) (Metric.ball (0 : E) 1)) ∧
      (∫⁻ x in Metric.ball 0 r, ENNReal.ofReal (f x)
        ∂(modelHaar (E := E))) /
        (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
          (modelHaar (E := E)) (Metric.ball (0 : E) 1)) ≤
      ENNReal.ofReal ((1 + ε) * c) := by
    filter_upwards [hsmall, hlow_ev, hupp_ev] with r hb hl hu
    exact ⟨hb, hl, hu⟩
  obtain ⟨ρ, hρ, hρsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hcombined
  refine ⟨c, rfl, hcpos, ρ, hρ, ?_⟩
  intro r hr hrρ
  have hprop := hρsub ⟨hr, hrρ.le⟩
  obtain ⟨hball, hlowI, huppI⟩ := hprop
  have hBpos : 0 < ENNReal.ofReal (r ^ Module.finrank ℝ E) :=
    ENNReal.ofReal_pos.2
      (pow_pos hr (Module.finrank ℝ E))
  have hdenpos : 0 < ENNReal.ofReal (r ^ Module.finrank ℝ E) *
      (modelHaar (E := E)) (Metric.ball (0 : E) 1) :=
    ENNReal.mul_pos hBpos.ne' hDpos.ne'
  have hdentop : ENNReal.ofReal (r ^ Module.finrank ℝ E) *
      (modelHaar (E := E)) (Metric.ball (0 : E) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hDtop
  constructor
  · rw [hball]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hdenpos.ne')
      (Or.inl hdentop)).1 hlowI
  · rw [hball]
    exact (ENNReal.div_le_iff hdenpos.ne' hdentop).1 huppI

theorem exists_ballVolume_euclidean_ratio [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {r : ℝ}, 0 < r → r < ρ →
      ENNReal.ofReal (1 - ε) *
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (volume : Measure E) (Metric.ball (0 : E) 1)) ≤
        AsymptoticVolumeRatio.ballVolume g p r ∧
      AsymptoticVolumeRatio.ballVolume g p r ≤
        ENNReal.ofReal (1 + ε) *
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (volume : Measure E) (Metric.ball (0 : E) 1)) := by
  obtain ⟨c, hc, _hcpos, ρ, hρ, hratio⟩ :=
    exists_ballVolume_chart_ratio (I := I) g hEnorm p ε hε
  have hhaar :
      ENNReal.ofReal c * (modelHaar (E := E)) (Metric.ball (0 : E) 1) =
        (volume : Measure E) (Metric.ball (0 : E) 1) := by
    have h := congrArg (fun μ : Measure E => μ (Metric.ball (0 : E) 1))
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
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (volume : Measure E) (Metric.ball (0 : E) 1)) =
          ENNReal.ofReal ((1 - ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
              (modelHaar (E := E)) (Metric.ball (0 : E) 1)) := by
        rw [hoflow, ← hhaar]
        simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ AsymptoticVolumeRatio.ballVolume g p r := hlow
  · calc
      AsymptoticVolumeRatio.ballVolume g p r ≤
          ENNReal.ofReal ((1 + ε) * c) *
            (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
              (modelHaar (E := E)) (Metric.ball (0 : E) 1)) := hupp
      _ = ENNReal.ofReal (1 + ε) *
          (ENNReal.ofReal (r ^ Module.finrank ℝ E) *
            (volume : Measure E) (Metric.ball (0 : E) 1)) := by
        rw [hofupp, ← hhaar]
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem eventually_ballVolume_div_modelVolume_zero_mem_Icc
    [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      AsymptoticVolumeRatio.ballVolume g p r /
          ENNReal.ofReal (Volume.Model.modelVolume 0 (Module.finrank ℝ E) r) ∈
        Set.Icc (ENNReal.ofReal (1 - ε)) (ENNReal.ofReal (1 + ε)) := by
  let n : ℕ := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  obtain ⟨ρ, hρ, hsmall⟩ :=
    exists_ballVolume_euclidean_ratio (I := I) g hEnorm p ε hε hε1
  have hevent : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < ρ :=
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from inf_le_left) (Iio_mem_nhds hρ)
  filter_upwards [self_mem_nhdsWithin, hevent] with r hr hrρ
  have hmodel : ENNReal.ofReal (Volume.Model.modelVolume 0 n r) =
      ENNReal.ofReal (r ^ n) * (volume : Measure E) (Metric.ball (0 : E) 1) := by
    rw [Volume.Model.modelVolume_zero n r hn,
      volume_unitBall_eq_ofReal_euclideanUnitBallVolume (E := E),
      ENNReal.ofReal_mul (Volume.Model.euclideanUnitBallVolume_pos n).le]
    ac_rfl
  have hmodel_pos : 0 < ENNReal.ofReal (Volume.Model.modelVolume 0 n r) := by
    exact ENNReal.ofReal_pos.2
      (Volume.Model.modelVolume_pos hn hr ⟨hr.le, by simp⟩)
  obtain ⟨hlow, hupp⟩ := hsmall hr hrρ
  rw [← hmodel] at hlow hupp
  constructor
  · exact (ENNReal.le_div_iff_mul_le
      (Or.inl hmodel_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).2 hlow
  · exact (ENNReal.div_le_iff hmodel_pos.ne' ENNReal.ofReal_ne_top).2 hupp

theorem tendsto_ballVolume_div_modelVolume_zero [ConnectedSpace M]
    [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) :
    Tendsto (fun r : ℝ => AsymptoticVolumeRatio.ballVolume g p r /
      ENNReal.ofReal (Volume.Model.modelVolume 0 (Module.finrank ℝ E) r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hatop : a ≠ ⊤ := by
      exact ne_top_of_lt (ha.trans ENNReal.one_lt_top)
    have hareal : a.toReal < 1 := by
      have h := (ENNReal.toReal_lt_toReal hatop ENNReal.one_ne_top).2 ha
      simpa using h
    let ε : ℝ := min (1 / 2 : ℝ) ((1 - a.toReal) / 2)
    have hgap : 0 < 1 - a.toReal := sub_pos.2 hareal
    have hε : 0 < ε := by
      exact lt_min (by norm_num) (div_pos hgap (by norm_num))
    have hεhalf : ε ≤ (1 / 2 : ℝ) := min_le_left _ _
    have hε1 : ε < 1 := by linarith
    have haε : a < ENNReal.ofReal (1 - ε) := by
      apply (ENNReal.lt_ofReal_iff_toReal_lt hatop).2
      have hεle : ε ≤ (1 - a.toReal) / 2 := min_le_right _ _
      linarith
    filter_upwards
      [eventually_ballVolume_div_modelVolume_zero_mem_Icc
        (I := I) g hEnorm p hε hε1] with r hr
    exact haε.trans_le hr.1
  · intro b hb
    by_cases hbtop : b = ⊤
    · subst b
      have hε : (0 : ℝ) < 1 / 2 := by norm_num
      have hε1 : (1 / 2 : ℝ) < 1 := by norm_num
      filter_upwards
        [eventually_ballVolume_div_modelVolume_zero_mem_Icc
          (I := I) g hEnorm p hε hε1] with r hr
      exact hr.2.trans_lt ENNReal.ofReal_lt_top
    · have hbreal : 1 < b.toReal := by
        have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hbtop).2 hb
        simpa using h
      let ε : ℝ := min (1 / 2 : ℝ) ((b.toReal - 1) / 2)
      have hgap : 0 < b.toReal - 1 := sub_pos.2 hbreal
      have hε : 0 < ε := by
        exact lt_min (by norm_num) (div_pos hgap (by norm_num))
      have hεhalf : ε ≤ (1 / 2 : ℝ) := min_le_left _ _
      have hε1 : ε < 1 := by linarith
      have hεb : ENNReal.ofReal (1 + ε) < b := by
        apply (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hbtop).2
        have hεle : ε ≤ (b.toReal - 1) / 2 := min_le_right _ _
        linarith
      filter_upwards
        [eventually_ballVolume_div_modelVolume_zero_mem_Icc
          (I := I) g hEnorm p hε hε1] with r hr
      exact hr.2.trans_lt hεb

private theorem modelArea_ratio_eq_pow (K : ℝ) (n : ℕ) (hn : 1 ≤ n) {t : ℝ} :
    Volume.Model.modelArea K n t / Volume.Model.modelArea 0 n t = (Volume.Model.modelRadius K t / t) ^ (n - 1) := by
  have hcoef : (n : ℝ) * Volume.Model.euclideanUnitBallVolume n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.zero_lt_of_lt hn)))
      (Volume.Model.euclideanUnitBallVolume_pos n).ne'
  rw [Volume.Model.modelArea, Volume.Model.modelArea, Volume.Model.modelRadius_zero]
  rw [mul_div_mul_left _ _ hcoef, div_pow]

private theorem tendsto_modelArea_ratio (K : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    Tendsto (fun t : ℝ => Volume.Model.modelArea K n t / Volume.Model.modelArea 0 n t)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hpow := (Volume.Model.modelRadiusRatio_tendsto K).pow (n - 1)
  have hEq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Volume.Model.modelArea K n t / Volume.Model.modelArea 0 n t =
        (Volume.Model.modelRadius K t / t) ^ (n - 1) :=
    Eventually.of_forall fun t => modelArea_ratio_eq_pow K n hn
  have h := hpow.congr' (hEq.mono fun t ht => ht.symm)
  simpa using h

theorem eventually_modelVolume_between_euclidean_multiples
    (K : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (1 - δ) ^ (n - 1) * Volume.Model.modelVolume 0 n r ≤ Volume.Model.modelVolume K n r ∧
      Volume.Model.modelVolume K n r ≤ (1 + δ) ^ (n - 1) * Volume.Model.modelVolume 0 n r := by
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · filter_upwards with r
    simp [Volume.Model.modelVolume, Volume.Model.modelArea]
  · have hn : 1 ≤ n := hnpos
    have hratio := Volume.Model.modelRadiusRatio_tendsto K
    have hlower : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        1 - δ < Volume.Model.modelRadius K t / t :=
      (tendsto_order.1 hratio).1 (1 - δ) (by linarith)
    have hupper : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Volume.Model.modelRadius K t / t < 1 + δ :=
      (tendsto_order.1 hratio).2 (1 + δ) (by linarith)
    have hfg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (1 - δ) ^ (n - 1) ≤ Volume.Model.modelArea K n t / Volume.Model.modelArea 0 n t ∧
        Volume.Model.modelArea K n t / Volume.Model.modelArea 0 n t ≤ (1 + δ) ^ (n - 1) := by
      filter_upwards [hlower, hupper] with t hlow hupp
      rw [modelArea_ratio_eq_pow K n hn]
      have hbase : 0 ≤ 1 - δ := sub_nonneg.2 hδ1.le
      have hratiopos : 0 < Volume.Model.modelRadius K t / t :=
        (sub_pos.2 hδ1).trans hlow
      exact ⟨pow_le_pow_left₀ hbase hlow.le _,
        pow_le_pow_left₀ hratiopos.le hupp.le _⟩
    have hmain := DifferentialGeometry.Analysis.Integration.eventually_intervalIntegral_ratio_between
      (f := Volume.Model.modelArea K n) (g := Volume.Model.modelArea 0 n) (b := 1)
      (c := (1 - δ) ^ (n - 1)) (C := (1 + δ) ^ (n - 1))
      one_pos (Volume.Model.modelArea_continuous K n).continuousOn
      (Volume.Model.modelArea_continuous 0 n).continuousOn
      (fun t ht => Volume.Model.modelArea_pos hn ⟨ht.1,
        fun hK => (lt_irrefl (0 : ℝ) hK).elim⟩) hfg
    simpa only [Volume.Model.modelVolume] using hmain

theorem eventually_modelVolume_div_modelVolume_zero_mem_Icc
    (K : ℝ) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Volume.Model.modelVolume K n r) /
          ENNReal.ofReal (Volume.Model.modelVolume 0 n r) ∈
        Set.Icc (ENNReal.ofReal ((1 - δ) ^ (n - 1)))
          (ENNReal.ofReal ((1 + δ) ^ (n - 1))) := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_modelVolume_between_euclidean_multiples K n hδ hδ1]
      with r hr hbounds
  have hden_pos : 0 < ENNReal.ofReal (Volume.Model.modelVolume 0 n r) :=
    ENNReal.ofReal_pos.2 (Volume.Model.modelVolume_pos hn hr ⟨hr.le, by simp⟩)
  have hlow_nonneg : 0 ≤ (1 - δ) ^ (n - 1) :=
    pow_nonneg (sub_nonneg.mpr hδ1.le) _
  have hupp_nonneg : 0 ≤ (1 + δ) ^ (n - 1) := by positivity
  have hlow := ENNReal.ofReal_le_ofReal hbounds.1
  have hupp := ENNReal.ofReal_le_ofReal hbounds.2
  rw [ENNReal.ofReal_mul hlow_nonneg] at hlow
  rw [ENNReal.ofReal_mul hupp_nonneg] at hupp
  constructor
  · exact (ENNReal.le_div_iff_mul_le
      (Or.inl hden_pos.ne') (Or.inl ENNReal.ofReal_ne_top)).2 hlow
  · exact (ENNReal.div_le_iff hden_pos.ne' ENNReal.ofReal_ne_top).2 hupp

theorem tendsto_modelVolume_div_modelVolume_zero
    (K : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun r : ℝ =>
      ENNReal.ofReal (Volume.Model.modelVolume K n r) /
        ENNReal.ofReal (Volume.Model.modelVolume 0 n r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hreal : Tendsto (fun r : ℝ =>
      Volume.Model.modelVolume K n r / Volume.Model.modelVolume 0 n r) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hmain :=
      DifferentialGeometry.Analysis.Integration.tendsto_intervalIntegral_ratio_of_tendsto_ratio
        (f := Volume.Model.modelArea K n) (g := Volume.Model.modelArea 0 n) (b := 1) one_pos
        (Volume.Model.modelArea_continuous K n).continuousOn
        (Volume.Model.modelArea_continuous 0 n).continuousOn
        (fun t ht => Volume.Model.modelArea_pos hn ⟨ht.1,
          fun hK => (lt_irrefl (0 : ℝ) hK).elim⟩)
        (tendsto_modelArea_ratio K n hn)
    simpa only [Volume.Model.modelVolume] using hmain
  have hEq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (Volume.Model.modelVolume K n r / Volume.Model.modelVolume 0 n r) =
        ENNReal.ofReal (Volume.Model.modelVolume K n r) /
          ENNReal.ofReal (Volume.Model.modelVolume 0 n r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [ENNReal.ofReal_div_of_pos
      (Volume.Model.modelVolume_pos hn hr ⟨hr.le,
        fun hK => (lt_irrefl (0 : ℝ) hK).elim⟩)]
  simpa using (ENNReal.tendsto_ofReal hreal).congr' hEq

theorem tendsto_ballVolume_div_modelVolume [ConnectedSpace M] [CompleteSpace M]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (p : M) (K : ℝ) :
    Tendsto (fun r : ℝ => AsymptoticVolumeRatio.ballVolume g p r /
      ENNReal.ofReal (Volume.Model.modelVolume K (Module.finrank ℝ E) r))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let n : ℕ := Module.finrank ℝ E
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  let A : ℝ → ℝ≥0∞ := fun r =>
    AsymptoticVolumeRatio.ballVolume g p r / ENNReal.ofReal (Volume.Model.modelVolume 0 n r)
  let B : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (Volume.Model.modelVolume K n r) /
      ENNReal.ofReal (Volume.Model.modelVolume 0 n r)
  have hA : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [A, n] using
      tendsto_ballVolume_div_modelVolume_zero (I := I) g hEnorm p
  have hB : Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [B] using tendsto_modelVolume_div_modelVolume_zero K hn
  have hdiv : Tendsto (fun r => A r / B r)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using
      ENNReal.Tendsto.div hA (Or.inl one_ne_zero) hB
        (Or.inl ENNReal.one_ne_top)
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      A r / B r = AsymptoticVolumeRatio.ballVolume g p r /
        ENNReal.ofReal (Volume.Model.modelVolume K n r) := by
    filter_upwards [self_mem_nhdsWithin,
      Volume.Model.eventually_modelRadiusAdmissible K] with r hr hadm
    let C : ℝ≥0∞ := ENNReal.ofReal (Volume.Model.modelVolume 0 n r)
    let D : ℝ≥0∞ := ENNReal.ofReal (Volume.Model.modelVolume K n r)
    have hC0 : C ≠ 0 := (ENNReal.ofReal_pos.2
      (Volume.Model.modelVolume_pos hn hr ⟨hr.le, by simp⟩)).ne'
    have hD0 : D ≠ 0 := (ENNReal.ofReal_pos.2
      (Volume.Model.modelVolume_pos hn hr ⟨hr.le, fun hK => (hadm.2 hK).le⟩)).ne'
    have hCt : C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hDt : D ≠ ⊤ := ENNReal.ofReal_ne_top
    change (AsymptoticVolumeRatio.ballVolume g p r / C) / (D / C) = AsymptoticVolumeRatio.ballVolume g p r / D
    apply (ENNReal.div_eq_div_iff hD0 hDt
      (ENNReal.div_pos hD0 hCt).ne' (ENNReal.div_ne_top hDt hC0)).2
    simp only [div_eq_mul_inv]
    ac_rfl
  exact hdiv.congr' heq

end DifferentialGeometry.Geometry.Comparison.Volume
