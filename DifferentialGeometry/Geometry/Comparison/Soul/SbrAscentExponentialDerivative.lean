module

public import DifferentialGeometry.Geometry.Comparison.Soul.SbrFlowUniqueness
public import DifferentialGeometry.Geometry.Comparison.Soul.SbrMetricVelocity

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [T2Space (TangentBundle I M)]

variable (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
  (hconc : ∀ (p : M) (v : TangentSpace I p),
    ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))

set_option backward.isDefEq.respectTransparency false in
theorem normalized_ascent_level_increment (eta : ℝ → M) {a b : ℝ}
    (heta : ContinuousOn eta (Icc a b))
    (hvelocity : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta t)
      G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta t) G G)⁻¹ • G))) :
    ∀ s ∈ Icc a b, F (eta s) = F (eta a) + (s - a) := by
  have hslopes : ∀ t ∈ Ico a b,
      Tendsto (fun u => slope (fun v => F (eta v)) t u) (𝓝[>] t) (𝓝 1) := by
    intro t ht
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta t)
    let V := (g.inner (eta t) G G)⁻¹ • G
    obtain ⟨hG, hder⟩ := hvelocity t ht
    have hnorm : 0 < g.inner (eta t) G G := g.pos (eta t) G hG
    have hD : intrinsicRightDerivative g hEnorm F (eta t) V = 1 := by
      dsimp only [V]
      rw [intrinsicRightDerivative_smul g hEnorm F (eta t) G (hconc (eta t) G)
        (inv_nonneg.mpr hnorm.le),
        (intrinsicGeneralizedGradient_spec g hEnorm hF hconc (eta t)).2,
        inv_mul_cancel₀ hnorm.ne']
    have houter : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici t) (0 + t)
        (ContinuousLinearMap.toSpanSingleton ℝ V) := by
      rw [zero_add]
      exact hder
    have htime : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun h : ℝ => h + t) (Ici 0) 0 (ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (0 : ℝ)).add_const t).hasMFDerivAt.hasMFDerivWithinAt
    have hzero : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun h => eta (h + t)) (Ici 0) 0
        (ContinuousLinearMap.toSpanSingleton ℝ V) := by
      have hcomp := houter.comp (f := fun h : ℝ => h + t) 0 htime (by
        intro h hh
        change t ≤ h + t
        linarith [show 0 ≤ h from hh])
      convert! hcomp using 1
    have hquot : Tendsto (fun h => (F (eta (h + t)) - F (eta t)) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hchain := tendsto_intrinsicRightDerivative_of_right_velocity
        g hEnorm hF hzero (hconc _ _)
      rw [zero_add] at hchain
      change Tendsto (fun h : ℝ => (F (eta (h + t)) - F (eta t)) / h)
        (𝓝[>] (0 : ℝ)) (𝓝 (intrinsicRightDerivative g hEnorm F (eta t) ((1 : ℝ) • V)))
        at hchain
      rw [one_smul, hD] at hchain
      exact hchain
    have hshift : Tendsto (fun u : ℝ => u - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hcontinuous : Continuous (fun u : ℝ => u - t) :=
          continuous_id.sub continuous_const
        simpa only [sub_self] using
          (hcontinuous.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        change t < u at hu
        exact sub_pos.mpr hu
    simpa only [Function.comp_def, slope_def_field, sub_add_cancel] using hquot.comp hshift
  have hcont : ContinuousOn (fun t => F (eta t)) (Icc a b) :=
    hF.continuous.comp_continuousOn heta
  have hupper := Analysis.Calculus.image_le_affine_of_upper_right_slope_le (c := 1) hcont
    (fun t ht r hr => (hslopes t ht).eventually (gt_mem_nhds hr))
  have hnegSlopes : ∀ t ∈ Ico a b,
      Tendsto (fun u => slope (fun v => -F (eta v)) t u) (𝓝[>] t) (𝓝 (-1)) := by
    intro t ht
    convert! (hslopes t ht).neg using 1
    funext u
    simp only [slope_def_field]
    ring
  have hnegative := Analysis.Calculus.image_le_affine_of_upper_right_slope_le (c := -1) hcont.neg
    (fun t ht r hr => (hnegSlopes t ht).eventually (gt_mem_nhds hr))
  intro s hs
  have hhi := hupper s hs
  have hlo := hnegative s hs
  change -F (eta s) ≤ -F (eta a) + -1 * (s - a) at hlo
  linarith

theorem normalized_ascent_calibration_of_lt (eta : ℝ → M) {a b m : ℝ}
    (heta : ContinuousOn eta (Icc a b)) (hmax : ∃ q : M, F q = m)
    (hbelow : ∀ t ∈ Ico a b, F (eta t) < m)
    (hvelocity : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta t)
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta t) G G)⁻¹ • G)))
    (hstart : F (eta a) = a) : ∀ s ∈ Icc a b, F (eta s) = s := by
  obtain ⟨q, hq⟩ := hmax
  have hcal := normalized_ascent_level_increment g hEnorm hF hconc eta heta (by
    intro t ht
    refine ⟨?_, hvelocity t ht⟩
    apply intrinsicGeneralizedGradient_ne_zero_of_lt g hEnorm hF hconc (q := q)
    simpa only [hq] using hbelow t ht)
  intro s hs
  rw [hcal s hs, hstart]
  ring

theorem eqOn_normalized_ascent_curves (xi zeta : ℝ → M) {a b : ℝ}
    (hxi : ContinuousOn xi (Icc a b)) (hzeta : ContinuousOn zeta (Icc a b))
    (hX : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (xi t)
      G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I xi (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (xi t) G G)⁻¹ • G)))
    (hY : ∀ t ∈ Ico a b,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (zeta t)
      G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I zeta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (zeta t) G G)⁻¹ • G)))
    (hinitial : xi a = zeta a) : EqOn xi zeta (Icc a b) := by
  have hxLevel := normalized_ascent_level_increment g hEnorm hF hconc xi hxi hX
  have hyLevel := normalized_ascent_level_increment g hEnorm hF hconc zeta hzeta hY
  apply eqOn_normalized_intrinsicGeneralizedGradient_curves
    g hEnorm hF hconc xi zeta hxi hzeta
    (fun t ht => (hX t ht).2) (fun t ht => (hY t ht).2) ?_ hinitial
  intro t ht
  rw [hxLevel t ⟨ht.1, ht.2.le⟩, hyLevel t ⟨ht.1, ht.2.le⟩, hinitial]

end DifferentialGeometry.Geometry.Comparison.Soul

end
end

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.Soul

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
theorem hasMFDerivWithinAt_of_normalChart_right_limit
    (g : SmoothRiemannianMetric I M) (eta : ℝ → M)
    (V : TangentSpace I (eta 0))
    (heta : ContinuousWithinAt eta (Ici 0) 0)
    (hlimit : Tendsto (fun h : ℝ => h⁻¹ •
      NormalCoordinates.normalChartAt (I := I) g (eta 0) (eta h))
      (𝓝[>] (0 : ℝ)) (𝓝 (V : E))) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ V) := by
  let chart := NormalCoordinates.normalChartAt (I := I) g (eta 0)
  let xi : ℝ → E := fun h => chart (eta h)
  have hxi0 : xi 0 = 0 := NormalCoordinates.normalChartAt_centre g (eta 0)
  have hxider : HasDerivWithinAt xi (V : E) (Ioi 0) 0 := by
    apply (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mpr
    change Tendsto (fun h => slope xi 0 h) (𝓝[>] (0 : ℝ)) (𝓝 (V : E))
    simpa only [slope_def_module, hxi0, sub_zero] using hlimit
  have hzero : (0 : E) ∈ chart.target :=
    NormalCoordinates.zero_mem_normalChartAt_target g (eta 0)
  have he : HasMFDerivAt 𝓘(ℝ, E) I chart.symm (0 : E)
      (ContinuousLinearMap.id ℝ E) := by
    have hd := ((chart.contMDiffOn_invFun.mdifferentiableOn one_ne_zero)
      0 hzero).mdifferentiableAt (chart.open_target.mem_nhds hzero)
    apply hd.hasMFDerivAt.congr_mfderiv
    exact NormalCoordinates.mfderiv_normalChartAt_symm_zero g (eta 0)
  have he' : HasMFDerivAt 𝓘(ℝ, E) I chart.symm (xi 0)
      (ContinuousLinearMap.id ℝ E) := by rw [hxi0]; exact he
  have hxiMF : HasMFDerivWithinAt (M := ℝ) (M' := E) 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
      xi (Ici 0) 0 (ContinuousLinearMap.toSpanSingleton ℝ (V : E)) :=
    (hxider.Ici_of_Ioi.hasFDerivWithinAt (F := E)).hasMFDerivWithinAt (E := ℝ) (E' := E)
  have hcomp := he'.comp_hasMFDerivWithinAt 0 hxiMF
  have hcomp' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I
      (fun h => chart.symm (xi h)) (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ V) := by
    convert! hcomp using 1
  have hsource : eta 0 ∈ chart.source :=
    NormalCoordinates.normalChartAt_source g (eta 0)
  have hmem : ∀ᶠ h in 𝓝[≥] (0 : ℝ), eta h ∈ chart.source :=
    heta.tendsto.eventually (chart.open_source.mem_nhds hsource)
  apply hcomp'.congr_of_eventuallyEq
  · exact hmem.mono fun h hh => (chart.left_inv hh).symm
  · exact (chart.left_inv hsource).symm

set_option backward.isDefEq.respectTransparency false in
theorem eventually_dist_div_le_of_right_velocity
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (eta : ℝ → M) (V : TangentSpace I (eta 0))
    (hvelocity : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici 0) 0
      (ContinuousLinearMap.toSpanSingleton ℝ V)) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ h in 𝓝[>] (0 : ℝ),
      dist (eta 0) (eta h) / h ≤ Real.sqrt (g.inner (eta 0) V V) + epsilon := by
  let beta := intrinsicGeodesic g hEnorm (eta 0) V
  have hbeta : MDifferentiableAt 𝓘(ℝ, ℝ) I beta (0 : ℝ) :=
    (intrinsicGeodesic_contMDiff g hEnorm (eta 0) V).contMDiffAt
      |>.mdifferentiableAt (by simp)
  have hagree : Tendsto (fun h => dist (eta h) (beta h) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := tendsto_dist_div_sub_of_same_right_velocity hvelocity
      hbeta.hasMFDerivAt.hasMFDerivWithinAt (by simp [beta]) (by
        change (1 : ℝ) • (V : E) = (mfderiv 𝓘(ℝ, ℝ) I beta 0 1 : E)
        rw [one_smul]
        exact (intrinsicGeodesic_mfderiv_zero g hEnorm (eta 0) V).symm)
    simpa only [sub_zero] using h
  have hgeod (h : ℝ) (hh : 0 < h) :
      dist (eta 0) (beta h) / h ≤ Real.sqrt (g.inner (eta 0) V V) := by
    have hd := Exponential.intrinsicGeodesic_riemannianEDist_le g hEnorm (eta 0) V hh.le
    rw [← IsRiemannianManifold.out (I := I), edist_dist] at hd
    have hd' := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hh.le))).mp hd
    apply (div_le_iff₀ hh).mpr
    simpa only [beta, intrinsicGeodesic_zero, sub_zero] using hd'
  intro epsilon hepsilon
  filter_upwards [hagree.eventually (gt_mem_nhds hepsilon), self_mem_nhdsWithin]
    with h herror hh
  change 0 < h at hh
  calc
    dist (eta 0) (eta h) / h ≤
        (dist (eta 0) (beta h) + dist (beta h) (eta h)) / h :=
      div_le_div_of_nonneg_right (dist_triangle _ _ _) hh.le
    _ = dist (eta 0) (beta h) / h + dist (eta h) (beta h) / h := by
      rw [add_div, dist_comm (beta h)]
    _ ≤ Real.sqrt (g.inner (eta 0) V V) + dist (eta h) (beta h) / h :=
      add_le_add (hgeod h hh) le_rfl
    _ ≤ Real.sqrt (g.inner (eta 0) V V) + epsilon :=
      add_le_add le_rfl herror.le

variable [T2Space (TangentBundle I M)]

set_option backward.isDefEq.respectTransparency false in
theorem exists_normalized_ascent_minimizing_exp_secants
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (eta : ℝ → M) {T : ℝ} (hT : 0 < T)
    (heta : ContinuousOn eta (Icc 0 T))
    (hvelocity : ∀ t ∈ Ico 0 T,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta t)
      G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta t) G G)⁻¹ • G))) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta 0)
    ∃ xi : ℝ → TangentSpace I (eta 0), xi 0 = 0 ∧
      (∀ h : ℝ, expMapIntrinsic g hEnorm (eta 0) (xi h) = eta h ∧
        Real.sqrt (g.inner (eta 0) (xi h) (xi h)) = dist (eta 0) (eta h)) ∧
      Tendsto (fun h => h⁻¹ • xi h) (𝓝[>] (0 : ℝ))
        (𝓝 ((g.inner (eta 0) G G)⁻¹ • G)) := by
  let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta 0)
  obtain ⟨hG, hder⟩ := hvelocity 0 ⟨le_rfl, hT⟩
  have hspec := intrinsicGeneralizedGradient_spec g hEnorm hF hconc (eta 0)
  have hcal := normalized_ascent_level_increment g hEnorm hF hconc eta heta hvelocity
  have hlevel : ∀ᶠ h in 𝓝[>] (0 : ℝ), F (eta h) = F (eta 0) + h := by
    filter_upwards [Ioo_mem_nhdsGT hT] with h hh
    simpa only [sub_zero] using hcal h ⟨hh.1.le, hh.2.le⟩
  have hnorm : 0 < g.inner (eta 0) G G := g.pos (eta 0) G hG
  have hlength : Real.sqrt (g.inner (eta 0)
      ((g.inner (eta 0) G G)⁻¹ • G) ((g.inner (eta 0) G G)⁻¹ • G)) =
        (Real.sqrt (g.inner (eta 0) G G))⁻¹ := by
    rw [Exponential.sqrt_gInner_smul_self g (eta 0) (inv_nonneg.mpr hnorm.le)]
    have hsquare := Real.sq_sqrt hnorm.le
    have hroot : 0 < Real.sqrt (g.inner (eta 0) G G) := Real.sqrt_pos.mpr hnorm
    field_simp [hnorm.ne', hroot.ne']
    nlinarith [hsquare]
  have hspeed := eventually_dist_div_le_of_right_velocity g hEnorm eta
    ((g.inner (eta 0) G G)⁻¹ • G) hder
  rw [hlength] at hspeed
  exact exists_minimizing_exp_velocity_of_metric_speed g hEnorm F hconc eta G
    hspec.1 hspec.2 hG hlevel hspeed

set_option backward.isDefEq.respectTransparency false in
theorem tendsto_normalChart_normalized_ascent
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    {F : M → ℝ} {L : ℝ≥0} (hF : LipschitzWith L F)
    (hconc : ∀ (p : M) (v : TangentSpace I p),
      ConcaveOn ℝ univ (fun t => F (intrinsicGeodesic g hEnorm p v t)))
    (eta : ℝ → M) {T : ℝ} (hT : 0 < T)
    (heta : ContinuousOn eta (Icc 0 T))
    (hvelocity : ∀ t ∈ Ico 0 T,
      let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta t)
      G ≠ 0 ∧ HasMFDerivWithinAt 𝓘(ℝ, ℝ) I eta (Ici t) t
        (ContinuousLinearMap.toSpanSingleton ℝ ((g.inner (eta t) G G)⁻¹ • G))) :
    let G := intrinsicGeneralizedGradient g hEnorm hF hconc (eta 0)
    Tendsto (fun h : ℝ => h⁻¹ •
      NormalCoordinates.normalChartAt (I := I) g (eta 0) (eta h))
      (𝓝[>] (0 : ℝ)) (𝓝 (((g.inner (eta 0) G G)⁻¹ • G : TangentSpace I (eta 0)) : E)) := by
  obtain ⟨xi, _hxi0, hxi, hlim⟩ :=
    exists_normalized_ascent_minimizing_exp_secants g hEnorm hF hconc eta hT heta hvelocity
  have hcont : Tendsto eta (𝓝[>] (0 : ℝ)) (𝓝 (eta 0)) :=
    (hvelocity 0 ⟨le_rfl, hT⟩).2.continuousWithinAt.tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hsmall : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      dist (eta 0) (eta h) < Exponential.expDiffeoRadius g hEnorm (eta 0) := by
    have h := hcont.eventually
      (Metric.ball_mem_nhds (eta 0) (Exponential.expDiffeoRadius_pos g hEnorm (eta 0)))
    simpa only [Metric.mem_ball, dist_comm] using h
  have heq : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      NormalCoordinates.normalChartAt (I := I) g (eta 0) (eta h) = (xi h : E) := by
    filter_upwards [hsmall] with h hh
    have hlen : Real.sqrt (g.inner (eta 0) (xi h) (xi h)) <
        Exponential.expDiffeoRadius g hEnorm (eta 0) := by
      rw [(hxi h).2]
      exact hh
    have hsrc := Exponential.expDiffeo_mem_of_lt g hEnorm (eta 0) hlen
    have hexp : NormalCoordinates.expMapDiffeo (I := I) g (eta 0) (xi h : E) = eta h :=
      (Exponential.expDiffeo_eq_intr g hEnorm (eta 0) hlen).trans (hxi h).1
    have hleft := (NormalCoordinates.expMapDiffeo (I := I) g (eta 0)).left_inv hsrc
    rw [hexp] at hleft
    exact hleft
  convert! hlim.congr' (heq.mono (fun h hh => congrArg (fun v : E => h⁻¹ • v) hh.symm)) using 1

end DifferentialGeometry.Geometry.Comparison.Soul

end
