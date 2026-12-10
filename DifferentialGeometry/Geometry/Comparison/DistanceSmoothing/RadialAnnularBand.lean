module

public import DifferentialGeometry.Geometry.Comparison.AnnularDirections
public import DifferentialGeometry.Geometry.Geodesic.DistanceBound
public import DifferentialGeometry.Geometry.Comparison.Soul.DistanceGradient
public import DifferentialGeometry.Geometry.Comparison.Soul.NoncriticalDistance
public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation
public import DifferentialGeometry.Geometry.Metric.RadialConeData
public import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

@[expose] public section

section

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Filter
open scoped Topology ContDiff Manifold ENNReal NNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Soul
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Geodesic

namespace DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]


theorem one_sub_le_norm_gradFun_and_le_one_add (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (p : M) {ε : ℝ} (hε : 0 ≤ ε) {F : M → ℝ}
    (hlip : ∀ x y, |(F x - dist x p) - (F y - dist y p)| ≤ ε * dist x y) {q : M} (hqp : q ≠ p)
    (hF : MDifferentiableAt I 𝓘(ℝ, ℝ) F q) :
    1 - ε ≤ Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ∧
      Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ≤ 1 + ε := by
  constructor
  · obtain ⟨u, hu, hend⟩ := minimizingDirectionsTo_nonempty g hEnorm (singleton_nonempty p)
      isCompact_singleton (by simpa only [mem_singleton_iff] using hqp)
    set d := Metric.infDist q {p} with hd_def
    have hd : 0 < d := by rw [hd_def, Metric.infDist_singleton]; exact dist_pos.mpr hqp
    let γ := intrinsicGeodesic g hEnorm q u
    have hγ0 : γ 0 = q := intrinsicGeodesic_zero g hEnorm q u
    have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff g hEnorm q u
    have hcomp := hasDerivAt_comp_mfderiv_along I F γ 0 (by simpa only [hγ0] using hF)
      (hγ.contMDiffAt.mdifferentiableAt (by simp))
    have hstep (t : ℝ) (ht : t ∈ Icc 0 d) : F (γ t) - F (γ 0) ≤ -(1 - ε) * t := by
      have hdist := infDist_intrinsicGeodesic_to_set g hEnorm hu hend ht
      rw [Metric.infDist_singleton, Metric.infDist_singleton] at hdist
      have hqt : dist q (γ t) ≤ t := by
        simpa only [intrinsicGeodesic_zero, hu, Real.sqrt_one, one_mul, sub_zero] using
          dist_intrinsicGeodesic_le_mul g hEnorm q u ht.1
      have hdist' : dist (γ t) p = dist q p - t := hdist
      have hl := (abs_le.mp (hlip (γ t) q)).2
      rw [dist_comm (γ t) q] at hl
      rw [hγ0]
      nlinarith
    have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Set.Ioi (0 : ℝ))
      (by simp)).mp hcomp.hasDerivWithinAt
    have hD : _ ≤ -(1 - ε) := le_of_tendsto hslope (by
      filter_upwards [Ioo_mem_nhdsGT hd] with t ht
      rw [slope_def_field, sub_zero, div_le_iff₀ ht.1]
      exact hstep t ⟨ht.1.le, ht.2.le⟩)
    change mvfderiv (I := I) F (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) ≤ -(1 - ε) at hD
    have hvel : (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) : E) = (u : E) :=
      intrinsicGeodesic_mfderiv_zero g hEnorm q u
    rw [hvel] at hD
    erw [hγ0] at hD
    have hinner : g.inner q (gradFun g F q) u ≤ -(1 - ε) := by
      have h := inner_gradientFun g F q u
      exact h.trans_le hD
    have hcs := _root_.DifferentialGeometry.SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq g q (gradFun g F q) u
    rw [hu, mul_one] at hcs
    rcases le_or_gt (1 - ε) 0 with hneg | hpos
    · exact hneg.trans (Real.sqrt_nonneg _)
    · apply Real.le_sqrt_of_sq_le
      nlinarith
  · have hL : 0 ≤ 1 + ε := by linarith
    let L : ℝ≥0 := ⟨1 + ε, hL⟩
    have hu : ∀ y z, edist (F y) (F z) ≤ (L : ℝ≥0∞) * riemannianEDistOf g y z := by
      intro y z
      rw [riemannianEDistOf_eq_riemannianEDist g hEnorm, ← IsRiemannianManifold.out (I := I),
        edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)]
      apply ENNReal.ofReal_le_ofReal
      change |F y - F z| ≤ (1 + ε) * dist y z
      have hl := abs_le.mp (hlip y z)
      have htri := abs_dist_sub_le y z p
      rw [abs_le]
      constructor <;> nlinarith [abs_le.mp htri]
    exact Operator.Gradient.grad_norm_le_lip_ne g hu hF

theorem one_sub_le_norm_gradFun_and_le_one_add_on (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (p : M) {ε : ℝ} (hε : 0 ≤ ε) {F : M → ℝ}
    (hlip : ∀ x y, |(F x - dist x p) - (F y - dist y p)| ≤ ε * dist x y) {W : Set M}
    (hW : IsOpen W) (hpW : p ∉ W) (hF : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F W) :
    ∀ q ∈ W, 1 - ε ≤ Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ∧
      Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ≤ 1 + ε := fun q hq =>
  one_sub_le_norm_gradFun_and_le_one_add g hEnorm p hε hlip (fun h => hpW (h ▸ hq))
    ((hF.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))

end DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
end
end

set_option autoImplicit false

noncomputable section
open Bundle Manifold Set Real
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Comparison.Soul
open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

namespace DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

def radialSmoothingConeError (θ : ℝ) : ℝ :=
  min (1 / 600) ((1 - Real.cos (min (π / 4) (θ / 4))) / 1800)

theorem radialSmoothingConeError_pos {θ : ℝ} (hθ : 0 < θ) : 0 < radialSmoothingConeError θ := by
  have hτ : 0 < min (π / 4) (θ / 4) := lt_min (by positivity) (by positivity)
  have hτπ : min (π / 4) (θ / 4) < 2 * π := by
    linarith [min_le_left (π / 4) (θ / 4), Real.pi_pos]
  have hcos : Real.cos (min (π / 4) (θ / 4)) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (by linarith [min_le_left (π / 4) (θ / 4), Real.pi_pos]) hτ
  unfold radialSmoothingConeError
  exact lt_min (by norm_num) (by linarith [hcos])

theorem exists_pos_lt_radialSmoothingConeError {θ δ' : ℝ} (hθ : 0 < θ) (hδ' : 0 < δ') :
    ∃ δ : ℝ, 0 < δ ∧ δ < δ' ∧ δ < radialSmoothingConeError θ := by
  have hθ' : 0 < radialSmoothingConeError θ := radialSmoothingConeError_pos hθ
  refine ⟨min δ' (radialSmoothingConeError θ) / 2, by positivity, ?_, ?_⟩
  · have := min_le_left δ' (radialSmoothingConeError θ)
    linarith
  · have := min_le_right δ' (radialSmoothingConeError θ)
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem minimizingDirectionsTo_pairwise_lt_of_kleinerLottApprox (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) {p : M} {C : Type*} [MetricSpace C] {o : C} {δ θ : ℝ}
    (φ : KleinerLottApprox p o δ) (H : DifferentialGeometry.Geometry.Metric.RadialConeData o)
    (hsec : ∀ y ∈ Metric.ball p 400, SectionalBoundedBelowAt g y (-(1 / 60) ^ 2))
    (hθ : 0 < θ) (hδ : δ < radialSmoothingConeError θ) :
    ∀ q ∈ {x : M | 1 / 20 < dist x p ∧ dist x p < 20},
      ∀ v ∈ minimizingDirectionsTo g hEnorm {p} q, ∀ v' ∈ minimizingDirectionsTo g hEnorm {p} q,
        Real.sqrt (g.inner q (v - v') (v - v')) < θ := by
  intro q hq v hv v' hv'
  set τ := min (π / 4) (θ / 4) with hτ_def
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hτπ : τ < π / 2 := by linarith [min_le_left (π / 4) (θ / 4), Real.pi_pos]
  have hδ1 : δ < 1 / 600 := hδ.trans_le (min_le_left _ _)
  have hδ2 : δ < (1 - Real.cos τ) / 1800 := hδ.trans_le (min_le_right _ _)
  obtain ⟨w, -, -, -, hdiam, hsin⟩ := exists_outward_unit_direction_of_kleinerLottApprox g hEnorm
    φ H (a := 1 / 20) (b := 20) (κ := 1 / 60) (τ := τ) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simpa only [show (20 : ℝ) * 20 = 400 by norm_num] using hsec) hτ hτπ
    (by linarith) (by linarith) (by linarith)
    ⟨by rw [dist_comm]; exact hq.1.le, by rw [dist_comm]; exact hq.2.le⟩
  have h := hdiam v hv v' hv'
  have hτθ : τ ≤ θ / 4 := min_le_right _ _
  linarith

theorem radialFunction_of_smoothing (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) {ε e : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1) (he : e < 1 / 40) {F : M → ℝ} {O : Set M}
    (hO : IsOpen O) (hCO : {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ⊆ O)
    (hFO : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O)
    (hclose : ∀ x, |F x - Metric.infDist x {p}| < e)
    (hout : ∀ x, x ∉ {x : M | 1 / 20 < dist x p ∧ dist x p < 20} → F x = Metric.infDist x {p})
    (hlip : ∀ x y,
      |(F x - Metric.infDist x {p}) - (F y - Metric.infDist y {p})| ≤ ε * dist x y) :
    (∀ x, 0 ≤ F x) ∧ F p = 0 ∧
    (∀ q ∈ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
      1 - ε ≤ Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ∧
        Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ≤ 1 + ε) ∧
    (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x p ∧ dist x p < 2 + e) ∧
    F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10} ∧
    ∃ O' : Set M, IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q ∈ O', gradFun g F q ≠ 0 := by
  simp only [Metric.infDist_singleton] at hclose hout hlip
  have hgrad : ∀ q ∈ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
      1 - ε ≤ Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ∧
        Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ≤ 1 + ε := by
    intro q hq
    have hqp : q ≠ p := by
      rintro rfl
      have h1 := hq.1
      rw [dist_self] at h1
      norm_num at h1
    exact one_sub_le_norm_gradFun_and_le_one_add g hEnorm p hε hlip hqp
      ((hFO.contMDiffAt (hO.mem_nhds (hCO hq))).mdifferentiableAt (by simp))
  have hband : ∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x p ∧ dist x p < 2 + e := by
    intro x hx
    have h := abs_lt.mp (hclose x)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hepos : 0 < e := (abs_nonneg _).trans_lt (hclose p)
  refine ⟨fun x => ?_, ?_, hgrad, hband, fun x hx => ?_, ?_⟩
  · by_cases hx : x ∈ {x : M | 1 / 20 < dist x p ∧ dist x p < 20}
    · have h := abs_lt.mp (hclose x)
      linarith [hx.1]
    · rw [hout x hx]
      exact dist_nonneg
  · have hp : p ∉ {x : M | 1 / 20 < dist x p ∧ dist x p < 20} := by
      intro hp
      have h1 := hp.1
      rw [dist_self] at h1
      norm_num at h1
    rw [hout p hp, dist_self]
  · obtain ⟨h1, h2⟩ := hband x hx
    exact ⟨by linarith, by linarith⟩
  · refine ⟨{x : M | 1 / 10 < dist x p ∧ dist x p < 10}, ?_, fun x hx => ?_, ?_, ?_⟩
    · exact (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
        (isOpen_lt (continuous_id.dist continuous_const) continuous_const)
    · obtain ⟨h1, h2⟩ := hband x hx
      exact ⟨by linarith, by linarith⟩
    · exact hFO.mono fun x hx => hCO ⟨hx.1.le, hx.2.le⟩
    · intro q hq hzero
      have h := (hgrad q ⟨hq.1.le, hq.2.le⟩).1
      rw [hzero] at h
      simp only [map_zero, Real.sqrt_zero] at h
      linarith

end DifferentialGeometry.Geometry.Comparison.DistanceSmoothing
