module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceFlowMaximalTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceFlowShiTower
public import DifferentialGeometry.Geometry.Operator.TracelessHessianField
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.RateComparison
public import DifferentialGeometry.Geometry.Comparison.BallVolumeDiameterBound
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceNormalizedScalarUpperBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceTracelessHessianEvolutionDecay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceNormalizedMetricScalarRate

public section

section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.DimensionTwo
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

omit [CompactSpace M] [ConnectedSpace M] in
theorem surfaceFlow_scalar_heatSupersolution (hdim : Module.finrank ℝ E = 2)
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D) :
    IsHeatPotSupersolutionOn D (DifferentialGeometry.Geometry.Metric.Family.flowG S) (fun s x => S.scalar s x) (fun s x => S.scalar s x) where
  jointSmooth := scalar_joint S hS
  jointCont := hS.scalarCont
  sliceSmooth := fun t _ => scalarSmoothOfSolution S t
  timeDiff := fun t ht x => (surfaceScalar_hasDerivAt S hS hdim ht x).differentiableAt
  equation_ge := by
    intro t ht x
    rw [(surfaceScalar_hasDerivAt S hS hdim ht x).deriv]
    have hlap : Family.laplacianAt (DifferentialGeometry.Geometry.Metric.Family.flowG S) t (S.scalar t) x =
        ΔG (S.metric t) ⟨S.scalar t, scalarSmoothOfSolution S t⟩ x :=
      laplacian_levi_eq (S.metric t) (scalarSmoothOfSolution S t) x
    rw [hlap]
    nlinarith

omit [ConnectedSpace M] in
theorem surfaceFlow_scalar_ge_of_initial (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    {m : ℝ} (hm : ∀ x, m ≤ S.scalar 0 x) {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) :
    m ≤ S.scalar t x := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rcases ht.1.eq_or_lt with h0 | _
  · rw [← h0]
    exact hm x
  let U := S
  have hU : IsSolutionOn U (Analysis.TimeInterval.RealTimeInterval.closed 0 t ht.1) := isSolutionOn_timeRestrict hS
    (fun s hs => (⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩ : s ∈ Ico 0 T))
    (fun s hs => (⟨hs.1, hs.2.trans ht.2⟩ : s ∈ Ioo 0 T))
  have hcmp := scalar_weak_maximum_principle_ode_compare_supersolution_autonomous_of_heat_pot
    (DifferentialGeometry.Geometry.Metric.Family.flowG U) t ht.1 (fun s y => U.scalar s y) (fun _ => m) (fun _ => 0) 0 _
    (surfaceFlow_scalar_heatSupersolution hdim U hU) continuousOn_const
    (fun _ _ _ => differentiableWithinAt_const _)
    (fun _ _ y => mul_self_nonneg _)
    (fun _ _ _ => by simp)
    (fun y => hm y)
    (fun _ _ => (LipschitzWith.const 0).lipschitzOnWith)
  exact hcmp t ⟨ht.1, le_rfl⟩ x

theorem surfaceFlow_normalized_diam_le (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ico 0 T,
      surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0) / 2 ≤ t →
      ∀ x y : M, riemannianEDistOf (S.metric t) x y ≤
        ENNReal.ofReal (D * Real.sqrt (surfaceArea (S.metric 0) /
          totalScalarCurvature (S.metric 0) - t)) := by
  obtain ⟨C, hC⟩ := surfaceFlow_normalized_scalar_upper hdim S hS hscal
  obtain ⟨κ, hκ, hvol⟩ := surfaceFlow_exists_ball_volume_lower hdim S hS one_pos
  set C₀ := totalScalarCurvature (S.metric 0)
  set A₀ := surfaceArea (S.metric 0)
  have hC₀ : 0 < C₀ := totalScalarCurvature_pos _ hscal
  set Tst := A₀ / C₀ with hTst
  have hTT : T ≤ Tst := surfaceFlow_le_extinctionTime hT S hS hdim hscal
  have hTstpos : 0 < Tst := hT.trans_le hTT
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ε := 1 / (1 + Tst + C') with hεdef
  have hε : 0 < ε := by positivity
  have hεT : ε * Tst ≤ 1 := by
    rw [hεdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hεC : ε * C' ≤ 1 := by
    rw [hεdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]
    linarith
  refine ⟨2 * C₀ / (κ * Real.sqrt ε), by positivity, fun t ht htlow x y => ?_⟩
  set s := Tst - t with hsdef
  have hs : 0 < s := by linarith [ht.2]
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) htlow
  set r := Real.sqrt (ε * s) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = ε * s := Real.sq_sqrt (by positivity)
  have hr1 : r ≤ 1 := by
    rw [hrdef, Real.sqrt_le_one]
    calc ε * s ≤ ε * Tst := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hε.le
      _ ≤ 1 := hεT
  have hrt : r ^ 2 ≤ t := by
    rw [hr2]
    calc ε * s ≤ 1 * s := mul_le_mul_of_nonneg_right hε1 hs.le
      _ ≤ t := by rw [hsdef]; linarith
  have hcurv : ∀ u ∈ Icc (t - r ^ 2) t, ∀ z,
      r ^ 4 * normSq0S (S.metric u) z 4 (metricRm04At (S.metric u) z) ≤ 1 := by
    intro u hu z
    rw [Curvature.metricRm_normSq_eq_scalar_sq_of_finrank_two _ hdim]
    have hu0 : u ∈ Ico 0 T := ⟨by linarith [hu.1], lt_of_le_of_lt hu.2 ht.2⟩
    have hRpos : 0 < S.scalar u z := surfaceFlow_scalar_pos S hS hscal hu0 z
    have hRu := (hC u hu0 z).trans (le_max_left C 1)
    have hgap : s ≤ Tst - u := by rw [hsdef]; linarith [hu.2]
    have hRs : S.scalar u z * (2 * s) ≤ C' :=
      (mul_le_mul_of_nonneg_left (by linarith) hRpos.le).trans hRu
    have hrR : r ^ 2 * S.scalar u z ≤ 1 / 2 := by
      rw [hr2]
      have : ε * s * S.scalar u z = ε * (S.scalar u z * (2 * s)) / 2 := by ring
      rw [this, div_le_div_iff_of_pos_right (by norm_num)]
      calc ε * (S.scalar u z * (2 * s)) ≤ ε * C' := mul_le_mul_of_nonneg_left hRs hε.le
        _ ≤ 1 := hεC
    have hnn : 0 ≤ r ^ 2 * S.scalar u z := by positivity
    have : r ^ 4 * metricScalarAt (S.metric u) z ^ 2 = (r ^ 2 * S.scalar u z) ^ 2 := by
      change r ^ 4 * S.scalar u z ^ 2 = _
      ring
    rw [this]
    nlinarith
  have hball : ∀ z, ENNReal.ofReal (κ * r ^ 2) ≤
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M (S.metric t)
        {w | riemannianEDistOf (S.metric t) z w < ENNReal.ofReal r} := by
    intro z
    rw [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hr.le]
    exact hvol t ⟨htpos, ht.2⟩ z r hr hr1 hrt hcurv
  have hpack := riemannianEDistOf_toReal_lt_of_ball_volume (S.metric t) hr
    (by positivity) hball x y
  have hA : surfaceArea (S.metric t) = C₀ * s := by
    rw [surfaceFlow_area_eq_initial_sub hT S hS hdim ht, hsdef, hTst]
    field_simp
    ring
  rw [hA] at hpack
  have hsq : Real.sqrt (ε * s) = Real.sqrt ε * Real.sqrt s := Real.sqrt_mul hε.le s
  have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  have hsqε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsqs : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have heq : 2 * r * (C₀ * s / (κ * r ^ 2)) = 2 * C₀ / (κ * Real.sqrt ε) * Real.sqrt s := by
    rw [hrdef, hsq]
    field_simp
    rw [hss]
  rw [heq] at hpack
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (S.metric t) x y)]
  exact ENNReal.ofReal_le_ofReal hpack.le

theorem surfaceFlow_normalized_scalar_lower (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Ico 0 T, ∀ x, c ≤ S.scalar t x *
      (2 * (surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0) - t)) := by
  obtain ⟨D, hD, hdiam⟩ := surfaceFlow_normalized_diam_le hdim S hS hscal
  set C₀ := totalScalarCurvature (S.metric 0)
  set A₀ := surfaceArea (S.metric 0)
  have hC₀ : 0 < C₀ := totalScalarCurvature_pos _ hscal
  set Tst := A₀ / C₀ with hTst
  have hTT : T ≤ Tst := surfaceFlow_le_extinctionTime hT S hS hdim hscal
  have hTstpos : 0 < Tst := hT.trans_le hTT
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := M))
    (scalarSmoothOfSolution S 0).continuous.continuousOn
  set m₀ := S.scalar 0 x₀
  have hm₀ : 0 < m₀ := hscal x₀
  have hge : ∀ t ∈ Ico 0 T, ∀ x, m₀ ≤ S.scalar t x := fun t ht x =>
    surfaceFlow_scalar_ge_of_initial hdim S hS (fun y => hx₀ (Set.mem_univ y)) ht x
  refine ⟨min (Real.exp (-(D ^ 2 / 2)) / 3) (m₀ * Tst / 2), by positivity, fun t ht x => ?_⟩
  have hgap : 0 < Tst - t := by linarith [ht.2]
  by_cases hlate : 3 * Tst / 4 ≤ t
  swap
  · push Not at hlate
    refine (min_le_right _ _).trans ?_
    have h1 : Tst / 2 ≤ 2 * (Tst - t) := by linarith
    calc m₀ * Tst / 2 = m₀ * (Tst / 2) := by ring
      _ ≤ S.scalar t x * (2 * (Tst - t)) :=
        mul_le_mul (hge t ht x) h1 (by positivity) (hm₀.le.trans (hge t ht x))
  refine (min_le_left _ _).trans ?_
  set t₁ := 2 * t - Tst with ht₁def
  have ht₁low : Tst / 2 ≤ t₁ := by rw [ht₁def]; linarith
  have ht₁pos : 0 < t₁ := lt_of_lt_of_le (by positivity) ht₁low
  have ht₁t : t₁ < t := by rw [ht₁def]; linarith [ht.2]
  have ht₁ : t₁ ∈ Ico 0 T := ⟨ht₁pos.le, ht₁t.trans ht.2⟩
  have hgap₁ : Tst - t₁ = 2 * (Tst - t) := by rw [ht₁def]; ring
  have hdt : t - t₁ = Tst - t := by rw [ht₁def]; ring
  obtain ⟨x₁, hx₁⟩ := exists_totalScalarCurvature_le_scalar_mul_area (S.metric t₁)
  rw [surfaceFlow_totalScalarCurvature_eq_initial hT S hS hdim ht₁,
    surfaceFlow_area_eq_initial_sub hT S hS hdim ht₁] at hx₁
  have hA₁ : A₀ - C₀ * t₁ = C₀ * (Tst - t₁) := by
    rw [hTst]
    field_simp
  change C₀ ≤ S.scalar t₁ x₁ * (A₀ - C₀ * t₁) at hx₁
  rw [hA₁] at hx₁
  have hR₁ : 1 ≤ S.scalar t₁ x₁ * (2 * (Tst - t)) := by
    rw [← hgap₁]
    have : C₀ * 1 ≤ C₀ * (S.scalar t₁ x₁ * (Tst - t₁)) := by linarith
    exact le_of_mul_le_mul_left this hC₀
  set o := t₁ / 2 with hodef
  have ho : 0 < o := by positivity
  have ho₁ : o < t₁ := by rw [hodef]; linarith
  have hh := surfaceFlow_harnack hdim S hS hscal ho ho₁ ht₁t ht.2 x₁ x
  set d := (riemannianEDistOf (S.metric t₁) x₁ x).toReal with hddef
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hdD : d ≤ D * Real.sqrt (Tst - t₁) := by
    have hle := hdiam t₁ ht₁ ht₁low x₁ x
    have hDnn : 0 ≤ D * Real.sqrt (Tst - t₁) := mul_nonneg hD.le (Real.sqrt_nonneg _)
    exact ENNReal.toReal_le_of_le_ofReal hDnn hle
  have hd2 : d ^ 2 ≤ D ^ 2 * (2 * (Tst - t)) := by
    have h := pow_le_pow_left₀ hd0 hdD 2
    rw [mul_pow, Real.sq_sqrt (by linarith), hgap₁] at h
    exact h
  have harg : -(D ^ 2 / 2) ≤ -(d ^ 2 / (4 * (t - t₁))) := by
    rw [neg_le_neg_iff, hdt, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hE := Real.exp_le_exp.mpr harg
  have hcoef : 1 / 3 ≤ (t₁ - o) / (t - o) := by
    rw [le_div_iff₀ (by rw [hodef]; linarith), hodef]
    linarith
  have hR₁pos : 0 < S.scalar t₁ x₁ := surfaceFlow_scalar_pos S hS hscal ht₁ x₁
  have hmain : 1 / 3 * Real.exp (-(D ^ 2 / 2)) * S.scalar t₁ x₁ ≤ S.scalar t x :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hcoef hE (Real.exp_pos _).le (by linarith)) hR₁pos.le) hh
  have h2 : 0 ≤ 2 * (Tst - t) := by positivity
  calc Real.exp (-(D ^ 2 / 2)) / 3 ≤
        1 / 3 * Real.exp (-(D ^ 2 / 2)) * (S.scalar t₁ x₁ * (2 * (Tst - t))) := by
        have hEpos := Real.exp_pos (-(D ^ 2 / 2))
        nlinarith
    _ = 1 / 3 * Real.exp (-(D ^ 2 / 2)) * S.scalar t₁ x₁ * (2 * (Tst - t)) := by ring
    _ ≤ S.scalar t x * (2 * (Tst - t)) := mul_le_mul_of_nonneg_right hmain h2

end DifferentialGeometry.Geometry
end
end

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow
open Bundle Filter Topology Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
theorem surfaceFlow_rate_extend_to_zero {T : ℝ} {hT : 0 < T}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    [CompactSpace M] {t₀ C δ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (hδ : 0 < δ)
    (h : ∀ t ∈ Ico t₀ T, ∀ x, |S.scalar t x * (2 * (T - t)) - 2| ≤ C * (T - t) ^ δ) :
    ∃ C' : ℝ, ∀ t ∈ Ico 0 T, ∀ x, |S.scalar t x * (2 * (T - t)) - 2| ≤ C' * (T - t) ^ δ := by
  have hcont : ContinuousOn (fun q : ℝ × M => S.scalar q.1 q.2 * (2 * (T - q.1)) - 2)
      (Icc 0 t₀ ×ˢ univ) := by
    have hsub : Icc 0 t₀ ×ˢ (univ : Set M) ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).carrier ×ˢ univ :=
      _root_.Set.prod_mono (fun s hs => (⟨hs.1, hs.2.trans_lt ht₀.2⟩ : s ∈ Ico 0 T)) le_rfl
    exact ((hS.scalarCont.mono hsub).mul (continuousOn_const.mul
      (continuousOn_const.sub continuous_fst.continuousOn))).sub continuousOn_const
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hcont
  have hgap : 0 < T - t₀ := by linarith [ht₀.2]
  refine ⟨max C (|K| / (T - t₀) ^ δ), fun t ht x => ?_⟩
  have hτ : 0 < T - t := by linarith [ht.2]
  rcases lt_or_ge t t₀ with hlt | hge
  · have hb := hK (t, x) ⟨⟨ht.1, hlt.le⟩, mem_univ x⟩
    simp only [Real.norm_eq_abs] at hb
    have hpos : 0 < (T - t) ^ δ := Real.rpow_pos_of_pos hτ _
    have hle : (T - t₀) ^ δ ≤ (T - t) ^ δ := Real.rpow_le_rpow hgap.le (by linarith) hδ.le
    have hpos₀ : 0 < (T - t₀) ^ δ := Real.rpow_pos_of_pos hgap _
    calc |S.scalar t x * (2 * (T - t)) - 2| ≤ |K| := hb.trans (le_abs_self K)
      _ = |K| / (T - t₀) ^ δ * (T - t₀) ^ δ := by field_simp
      _ ≤ |K| / (T - t₀) ^ δ * (T - t) ^ δ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ ≤ max C (|K| / (T - t₀) ^ δ) * (T - t) ^ δ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
  · calc |S.scalar t x * (2 * (T - t)) - 2| ≤ C * (T - t) ^ δ := h t ⟨hge, ht.2⟩ x
      _ ≤ max C (|K| / (T - t₀) ^ δ) * (T - t) ^ δ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hτ.le _)

theorem surfaceFlow_normalized_scalar_rate [CompactSpace M]
    [ConnectedSpace M] {T : ℝ} {hT : 0 < T} (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) (hTeq : T = flowExtinctionTime S)
    (hshi : ∀ t₀ ∈ Ioo 0 T, ∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ T, ∀ x,
      normSq0S (S.metric t) x (4 + q)
          (iterCov (S.metric t) 4 (metricRm04 (S.metric t)) q x) ≤
        B * (flowExtinctionTime S - t) ^ (-(2 + q : ℝ)))
    (hpot : ∃ f : ℝ → C^∞⟮I, M; ℝ⟯,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
        (Ioo 0 T ×ˢ univ) ∧
      (∀ t ∈ Ico 0 T, (∫ x, f t x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M (S.metric t)) = 0 ∧
        ∀ x, ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t)) ∧
      ∃ a : ℝ → ℝ, ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => f s x)
        (S.scalar t x + f t x / (flowExtinctionTime S - t) + a t) t)
    (hiii : ∀ (f : ℝ → C^∞⟮I, M; ℝ⟯)
      (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
        (Ioo 0 T ×ˢ univ))
      (_ : ∀ t ∈ Ioo 0 T, ∀ x,
        ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
      (a : ℝ → ℝ) (_ : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s => f s x)
        (S.scalar t x + f t x / (flowExtinctionTime S - t) + a t) t)
      (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
      (_ : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
      (t₀ C₀ c : ℝ) (_ : t₀ ∈ Ioo 0 T) (_ : 0 < c)
      (_ : ∀ t ∈ Ico t₀ T, ∀ x,
        (flowExtinctionTime S - t) ^ 2 * normSq0S (S.metric t) x 2 (Mf t x) ≤
          C₀ * (flowExtinctionTime S - t) ^ c)
      (_ : ∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ T, ∀ x,
        normSq0S (S.metric t) x (4 + q)
            (iterCov (S.metric t) 4 (metricRm04 (S.metric t)) q x) ≤
          B * (flowExtinctionTime S - t) ^ (-(2 + q : ℝ))),
      ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ T, ∀ x,
        (flowExtinctionTime S - t) ^ (2 + q) *
            normSq0S (S.metric t) x (2 + q) (iterCov (S.metric t) 2 (Mf t) q x) ≤
          C * (flowExtinctionTime S - t) ^ γ)
    (hgauge : ∀ (f : ℝ → C^∞⟮I, M; ℝ⟯)
      (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
        (Ioo 0 T ×ˢ univ))
      (_ : ∀ t ∈ Ico 0 T, (∫ x, f t x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M (S.metric t)) = 0 ∧
        ∀ x, ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
      (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
      (_ : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
      (t₀ : ℝ) (_ : t₀ ∈ Ioo 0 T)
      (_ : ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ T, ∀ x,
        (flowExtinctionTime S - t) ^ (2 + q) *
            normSq0S (S.metric t) x (2 + q) (iterCov (S.metric t) 2 (Mf t) q x) ≤
          C * (flowExtinctionTime S - t) ^ γ)
      (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)) (_ : ∀ x, ψ t₀ x = x)
      (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) (Ioo t₀ T ×ˢ univ))
      (_ : ∀ x, ContinuousWithinAt (fun s => ψ s x) (Ici t₀) t₀)
      (_ : ∀ t ∈ Ioo t₀ T, ∀ x (v w : TangentSpace I x),
        HasDerivAt (fun s => 1 / (2 * (flowExtinctionTime S - s)) *
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric s) (ψ s)).inner x v w)
          (1 / (flowExtinctionTime S - t) *
            tracelessHessAt (S.metric t) (f t) (ψ t x)
              (vec2 (mfderiv I I (ψ t) x v) (mfderiv I I (ψ t) x w))) t)
      (c : ℝ) (_ : 0 < c)
      (_ : ∀ t ∈ Ico 0 T, ∀ x, c ≤ S.scalar t x * (2 * (flowExtinctionTime S - t))),
      ∃ lam : ℝ, 0 < lam ∧ ∃ kInf : SmoothRiemannianMetric I M,
        (∀ t ∈ Ico t₀ T, ∀ x (v : TangentSpace I x), lam * (S.metric 0).inner x v v ≤
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)).inner x v v) ∧
        (∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ T, ∀ x, Bounds.metricCovDerivNorm q
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) (S.metric 0) x ≤
            B) ∧
        (∀ N : ℕ, ∃ B β : ℝ, 0 < β ∧ ∀ t ∈ Ico t₀ T, ∀ q ≤ N, ∀ x,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf
            (S.metric 0) x ≤ B * (flowExtinctionTime S - t) ^ β) ∧
        ∀ x, metricScalarAt kInf x = 2) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico 0 T, ∀ x,
      |S.scalar t x * (2 * (T - t)) - 2| ≤ C * (T - t) ^ δ := by
  obtain ⟨c, hc, hlowA⟩ := surfaceFlow_normalized_scalar_lower hdim S hS hscal
  obtain ⟨f, hf, hfeq0, a, hft⟩ := hpot
  have hfeqI : ∀ t ∈ Ioo 0 T, ∀ x,
      ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t) :=
    fun t ht => (hfeq0 t (Ioo_subset_Ico_self ht)).2
  set Mf := fun t => tracelessHessField (S.metric t) (f t) with hMfdef
  have hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x :=
    fun t _ x => tracelessHessField_apply _ _ x
  set t₀ := T / 2 with ht₀def
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨by positivity, by linarith⟩
  obtain ⟨C₀, hC₀⟩ := surfaceFlow_tracelessHess_decay hdim S hS hscal f hf hfeqI hft Mf hM
    hlowA ht₀
  have hdecayAll := hiii f hf hfeqI a hft Mf hM t₀ C₀ c ht₀ hc hC₀ (hshi t₀ ht₀)
  obtain ⟨ψ, hψ0, hψsm, hψc, -, hψd⟩ :=
    surfaceFlow_exists_potential_gauge hdim S hS hscal f hf hfeqI ht₀
  obtain ⟨lam, hlam, kInf, hlowk, hbddk, hratek, hround⟩ :=
    hgauge f hf hfeq0 Mf hM t₀ ht₀ hdecayAll ψ hψ0 hψsm hψc hψd c hc hlowA
  obtain ⟨B0, hB0⟩ := hbddk 0
  obtain ⟨B1, hB1⟩ := hbddk 1
  obtain ⟨B2, hB2⟩ := hbddk 2
  obtain ⟨Br, β, hβ, hBr⟩ := hratek 2
  set Bm := max (max (max B0 B1) B2) (max Br 0) with hBm
  have hBm0 : 0 ≤ Bm := le_trans (le_max_right _ _) (le_max_right _ _)
  have hTT : t₀ < flowExtinctionTime S := hTeq ▸ ht₀.2
  set k := fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t) with hkdef
  have hbddm : ∀ t ∈ Ico t₀ (flowExtinctionTime S), ∀ x, ∀ q ≤ 2,
      Bounds.metricCovDerivNorm q (k t) (S.metric 0) x ≤ Bm := by
    intro t ht x q hq
    rw [← hTeq] at ht
    interval_cases q
    · exact (hB0 t ht x).trans (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact (hB1 t ht x).trans (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact (hB2 t ht x).trans (le_trans (le_max_right _ _) (le_max_left _ _))
  have hratem : ∀ t ∈ Ico t₀ (flowExtinctionTime S), ∀ q ≤ 2, ∀ x,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (k t) kInf (S.metric 0) x ≤
        Bm * (flowExtinctionTime S - t) ^ β := by
    intro t ht q hq x
    have ht' : t ∈ Ico t₀ T := hTeq ▸ ht
    have hτ : 0 ≤ (flowExtinctionTime S - t) ^ β :=
      Real.rpow_nonneg (by linarith [ht.2]) _
    exact (hBr t ht' q hq x).trans (mul_le_mul_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) hτ)
  have hlowm : ∀ t ∈ Ico t₀ (flowExtinctionTime S), ∀ x (v : TangentSpace I x),
      lam * (S.metric 0).inner x v v ≤ (k t).inner x v v := fun t ht =>
    hlowk t (hTeq ▸ ht)
  obtain ⟨hlowInf, hbddInf⟩ := kInf_bounds_of_rate (S.metric 0) kInf k hTT hlam hβ
    hlowm hbddm hratem
  set Bf := Bm + Bm * (flowExtinctionTime S - t₀) ^ β with hBf
  have hτ₀ : 0 ≤ Bm * (flowExtinctionTime S - t₀) ^ β :=
    mul_nonneg hBm0 (Real.rpow_nonneg (by linarith) _)
  obtain ⟨C, hC⟩ := normalizedFlowMetric_scalar_rate_of_gauge hdim S hS hscal (t₀ := t₀) ψ
    (lam := lam / 2) (B := Bf) (by positivity) kInf
    (fun t ht x v => le_trans (by
        have := (S.metric 0).pos x v
        by_cases hv : v = 0
        · simp [hv]
        · nlinarith [this hv]) (hlowk t ht x v))
    hlowInf
    (fun t ht x q hq => (hbddm t (hTeq ▸ ht) x q hq).trans (by linarith))
    hbddInf
    (fun t ht q hq x => (hratem t (hTeq ▸ ht) q hq x).trans (mul_le_mul_of_nonneg_right
      (by linarith) (Real.rpow_nonneg (by rw [← hTeq]; linarith [ht.2]) _)))
    hround
  have hfinal : ∀ t ∈ Ico t₀ T, ∀ x,
      |S.scalar t x * (2 * (T - t)) - 2| ≤ C * (T - t) ^ β := by
    intro t ht x
    have h := hC t ht x
    have e : flowExtinctionTime S - t = T - t := by rw [← hTeq]
    rwa [e] at h
  obtain ⟨C', hC'⟩ := surfaceFlow_rate_extend_to_zero S hS ht₀ hβ hfinal
  exact ⟨C', β, hβ, hC'⟩

theorem a5_decay [CompactSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 2) {Tm : ℝ} (hTm : 0 < Tm)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 Tm hTm)) (hscal : ∀ x, 0 < S.scalar 0 x)
    (hmax : isMaximalAtTerminalTime (I := I) S 0 Tm)
    (hpot : ∃ f : ℝ → C^∞⟮I, M; ℝ⟯,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
        (Ioo 0 Tm ×ˢ univ) ∧
      (∀ t ∈ Ico 0 Tm, (∫ x, f t x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M (S.metric t)) = 0 ∧
        ∀ x, ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t)) ∧
      ∃ a : ℝ → ℝ, ∀ t ∈ Ioo 0 Tm, ∀ x, HasDerivAt (fun s => f s x)
        (S.scalar t x + f t x / (flowExtinctionTime S - t) + a t) t)
    (hiii : ∀ (f : ℝ → C^∞⟮I, M; ℝ⟯)
      (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
        (Ioo 0 Tm ×ˢ univ))
      (_ : ∀ t ∈ Ioo 0 Tm, ∀ x,
        ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
      (a : ℝ → ℝ) (_ : ∀ t ∈ Ioo 0 Tm, ∀ x, HasDerivAt (fun s => f s x)
        (S.scalar t x + f t x / (flowExtinctionTime S - t) + a t) t)
      (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
      (_ : ∀ t ∈ Ioo 0 Tm, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
      (t₀ C₀ c : ℝ) (_ : t₀ ∈ Ioo 0 Tm) (_ : 0 < c)
      (_ : ∀ t ∈ Ico t₀ Tm, ∀ x,
        (flowExtinctionTime S - t) ^ 2 * normSq0S (S.metric t) x 2 (Mf t x) ≤
          C₀ * (flowExtinctionTime S - t) ^ c)
      (_ : ∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ Tm, ∀ x,
        normSq0S (S.metric t) x (4 + q)
            (iterCov (S.metric t) 4 (metricRm04 (S.metric t)) q x) ≤
          B * (flowExtinctionTime S - t) ^ (-(2 + q : ℝ))),
      ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ Tm, ∀ x,
        (flowExtinctionTime S - t) ^ (2 + q) *
            normSq0S (S.metric t) x (2 + q) (iterCov (S.metric t) 2 (Mf t) q x) ≤
          C * (flowExtinctionTime S - t) ^ γ)
    (hgauge : ∀ (f : ℝ → C^∞⟮I, M; ℝ⟯)
      (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
        (Ioo 0 Tm ×ˢ univ))
      (_ : ∀ t ∈ Ico 0 Tm, (∫ x, f t x ∂Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M (S.metric t)) = 0 ∧
        ∀ x, ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
      (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 2)
      (_ : ∀ t ∈ Ioo 0 Tm, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
      (t₀ : ℝ) (_ : t₀ ∈ Ioo 0 Tm)
      (_ : ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ Tm, ∀ x,
        (flowExtinctionTime S - t) ^ (2 + q) *
            normSq0S (S.metric t) x (2 + q) (iterCov (S.metric t) 2 (Mf t) q x) ≤
          C * (flowExtinctionTime S - t) ^ γ)
      (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)) (_ : ∀ x, ψ t₀ x = x)
      (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) (Ioo t₀ Tm ×ˢ univ))
      (_ : ∀ x, ContinuousWithinAt (fun s => ψ s x) (Ici t₀) t₀)
      (_ : ∀ t ∈ Ioo t₀ Tm, ∀ x (v w : TangentSpace I x),
        HasDerivAt (fun s => 1 / (2 * (flowExtinctionTime S - s)) *
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric s) (ψ s)).inner x v w)
          (1 / (flowExtinctionTime S - t) *
            tracelessHessAt (S.metric t) (f t) (ψ t x)
              (vec2 (mfderiv I I (ψ t) x v) (mfderiv I I (ψ t) x w))) t)
      (c : ℝ) (_ : 0 < c)
      (_ : ∀ t ∈ Ico 0 Tm, ∀ x, c ≤ S.scalar t x * (2 * (flowExtinctionTime S - t))),
      ∃ lam : ℝ, 0 < lam ∧ ∃ kInf : SmoothRiemannianMetric I M,
        (∀ t ∈ Ico t₀ Tm, ∀ x (v : TangentSpace I x), lam * (S.metric 0).inner x v v ≤
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)).inner x v v) ∧
        (∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ Tm, ∀ x, Bounds.metricCovDerivNorm q
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) (S.metric 0) x ≤
            B) ∧
        (∀ N : ℕ, ∃ B β : ℝ, 0 < β ∧ ∀ t ∈ Ico t₀ Tm, ∀ q ≤ N, ∀ x,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf
            (S.metric 0) x ≤ B * (flowExtinctionTime S - t) ^ β) ∧
        ∀ x, metricScalarAt kInf x = 2) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico 0 Tm, ∀ x,
      |S.scalar t x * (2 * (Tm - t)) - 2| ≤ C * (Tm - t) ^ δ :=
  surfaceFlow_normalized_scalar_rate hdim S hS hscal
    (surfaceFlow_maximal_time_eq hdim hTm S hS hscal hmax)
    (surfaceFlow_shi_iterCov_bound hdim S hS hscal) hpot hiii hgauge

end DifferentialGeometry.Geometry
