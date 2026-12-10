module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.EquivariantRoundMetricNormalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Thurston.SurfaceFlowAreaBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FiniteTime

public section

section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open MeasureTheory Filter Topology Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

theorem surfaceFlow_exists_ball_volume_lower (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ioo 0 T, ∀ (x : M) (r : ℝ), 0 < r → r ≤ ρ → r ^ 2 ≤ t →
      (∀ u ∈ Icc (t - r ^ 2) t, ∀ y,
        r ^ 4 * normSq0S (S.metric u) y 4 (metricRm04At (S.metric u) y) ≤ 1) →
      ENNReal.ofReal κ * ENNReal.ofReal r ^ 2 ≤
        riemannianVolumeMeasure I M (S.metric t)
          {y | riemannianEDistOf (S.metric t) x y < ENNReal.ofReal r} := by
  obtain ⟨κ, hκ, -, hcol⟩ := no_local_collapsing hT S hS hρ
  refine ⟨κ, hκ, fun t ht x r hr hrρ hrt hcurv => ?_⟩
  let tt : Analysis.TimeInterval.RealTimeInterval.FlowTime (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) :=
    ⟨t, (⟨ht.1.le, ht.2⟩ : t ∈ Ico 0 T)⟩
  let B : Noncollapsing.FlowMetricBall S tt := ⟨x, r, hr⟩
  have hctrl : B.IsRmControlled := by
    refine ⟨fun u hu => (⟨by linarith [hu.1], lt_of_le_of_lt hu.2 ht.2⟩ : u ∈ Ico 0 T),
      fun u hu y _ => ?_⟩
    exact hcurv u hu y
  have h := (hcol tt B hrρ hctrl).2
  rw [hdim] at h
  exact h

end DifferentialGeometry.Geometry
end
end

open DifferentialGeometry.RicciFlow.Perelman

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

theorem surfaceFlow_normalized_scalar_upper (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 T, ∀ x, S.scalar t x *
      (2 * (surfaceArea (S.metric 0) / totalScalarCurvature (S.metric 0) - t)) ≤
        C := by
  obtain ⟨κ, hκ, hvol⟩ := surfaceFlow_exists_ball_volume_lower hdim S hS one_pos
  set b := harnackBallConstant
  have hb : 0 < b := harnackBallConstant_pos
  set K₁ := max (1 / b)
    (Real.exp (4 * (surfaceEntropy (S.metric 0) + 1) / (b * κ)) / b) with hK₁
  have hK₁pos : 0 < K₁ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set C₀ := totalScalarCurvature (S.metric 0)
  set A₀ := surfaceArea (S.metric 0)
  have hC₀ : 0 < C₀ := totalScalarCurvature_pos _ hscal
  set Tst := A₀ / C₀ with hTst
  have hTT : T ≤ Tst := surfaceFlow_le_extinctionTime hT S hS hdim hscal
  have hTstpos : 0 < Tst := hT.trans_le hTT
  have hslab : IsCompact (Icc (0 : ℝ) (T / 2) ×ˢ (Set.univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨Q₀, hQ₀⟩ := (hslab.image_of_continuousOn (hS.scalarCont.mono (Set.prod_mono
    (fun s hs => (⟨hs.1, by linarith [hs.2]⟩ : s ∈ Ico 0 T)) le_rfl))).bddAbove
  set Q₁ := max Q₀ 0
  refine ⟨2 * Tst * Q₁ + 4 * Tst / T + Tst / 2 + 2 * K₁ / C₀, fun t ht x => ?_⟩
  obtain ⟨xt, -, hxt⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := M))
    (scalarSmoothOfSolution S t).continuous.continuousOn
  have hmax : ∀ y, S.scalar t y ≤ S.scalar t xt := fun y => hxt (Set.mem_univ y)
  set Q := S.scalar t xt with hQdef
  have hQpos : 0 < Q := surfaceFlow_scalar_pos S hS hscal ht xt
  have hgap : 0 < Tst - t := by linarith [ht.2]
  have hgap' : Tst - t ≤ Tst := by linarith [ht.1]
  have h1 : 0 ≤ 2 * Tst * Q₁ := by positivity
  have h2 : 0 ≤ 4 * Tst / T := by positivity
  have h3 : 0 ≤ Tst / 2 := by positivity
  have h4 : 0 ≤ 2 * K₁ / C₀ := by positivity
  have hreduce : S.scalar t x * (2 * (Tst - t)) ≤ Q * (2 * (Tst - t)) :=
    mul_le_mul_of_nonneg_right (hmax x) (by positivity)
  refine hreduce.trans ?_
  by_cases hearly : t ≤ T / 2
  · have hQQ : Q ≤ Q₁ := (hQ₀ ⟨(t, xt), ⟨⟨ht.1, hearly⟩, trivial⟩, rfl⟩).trans (le_max_left _ _)
    have : Q * (2 * (Tst - t)) ≤ Q₁ * (2 * Tst) :=
      mul_le_mul hQQ (by linarith) (by positivity) (le_max_right _ _)
    linarith
  push Not at hearly
  have htpos : 0 < t := by linarith
  by_cases hQt : Q * t < 1
  · have hQle : Q ≤ 2 / T := by
      rw [le_div_iff₀ hT]
      nlinarith
    have : Q * (2 * (Tst - t)) ≤ 2 / T * (2 * Tst) :=
      mul_le_mul hQle (by linarith) (by positivity) (by positivity)
    have heq : 2 / T * (2 * Tst) = 4 * Tst / T := by ring
    linarith
  push Not at hQt
  by_cases hQs : Q < 1 / 4
  · have : Q * (2 * (Tst - t)) ≤ 1 / 4 * (2 * Tst) :=
      mul_le_mul hQs.le (by linarith) (by positivity) (by norm_num)
    linarith
  push Not at hQs
  have hmain := surfaceFlow_area_bound_main hdim S hS hscal hκ
    (fun s hs y r hr hr1 hrs hc => hvol s hs y r hr hr1 hrs hc) htpos ht.2 hmax hQt hQs
  have hA : surfaceArea (S.metric t) = C₀ * (Tst - t) := by
    rw [surfaceFlow_area_eq_initial_sub hT S hS hdim ht, hTst]
    field_simp
    ring
  rw [hA] at hmain
  have : Q * (2 * (Tst - t)) = 2 * (Q * (C₀ * (Tst - t))) / C₀ := by
    field_simp
  rw [this]
  have : 2 * (Q * (C₀ * (Tst - t))) / C₀ ≤ 2 * K₁ / C₀ := by
    apply div_le_div_of_nonneg_right _ hC₀.le
    linarith
  linarith

end DifferentialGeometry.Geometry
