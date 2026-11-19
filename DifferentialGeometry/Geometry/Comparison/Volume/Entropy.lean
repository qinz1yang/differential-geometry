module

public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.SmoothEntropyNormalization
public import DifferentialGeometry.Analysis.Integration.EntropyJensen
public import DifferentialGeometry.Analysis.Integration.L2.Basic
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Cutoff
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.H1
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.PositiveEntropyApproximation
public import DifferentialGeometry.Geometry.Comparison.Volume.LocalDoubling
public import DifferentialGeometry.Geometry.Comparison.Volume.SmallBall
public import DifferentialGeometry.Geometry.Coordinates.TensorRegularity
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Topology.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
open DifferentialGeometry.Analysis.Laplacian

universe u uE uH

section CutoffConstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [CompactSpace M] [T2Space M] [I.Boundaryless]

omit [CompactSpace M] [T2Space M] in
private lemma gradFun_eq_zero_of_nonneg_of_eq_zero
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} (hu : ∀ y, 0 ≤ u y)
    {x : M} (hx : u x = 0) : gradFun g u x = 0 := by
  by_cases hd : MDifferentiableAt I 𝓘(ℝ) u x
  · have hmin : IsLocalMin u x := Eventually.of_forall fun y => by rw [hx]; exact hu y
    exact gradFun_eq_zero_of_mfderiv_eq_zero g u (mfderiv_eq_zero_at_spatial_min hmin hd)
  · exact gradFun_eq_zero_of_mfderiv_eq_zero g u (mfderiv_zero_of_not_mdifferentiableAt hd)

omit [CompactSpace M] [I.Boundaryless] in
private lemma ball_isOpen (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ) :
    IsOpen (riemannianBallOf g x r) :=
  isOpen_lt (by
    unfold riemannianEDistOf
    exact Geometry.Riemannian.continuous_riemannianEDist g x) continuous_const

omit [I.Boundaryless] in
private lemma energy_integrable (g : SmoothRiemannianMetric I M)
    {G : ∀ x : M, TangentSpace I x}
    (hG : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) 2
      (riemannianVolumeMeasure I M g)) :
    Integrable (fun x => g.inner x (G x) (G x)) (riemannianVolumeMeasure I M g) :=
  hG.integrable_sq.congr (Eventually.of_forall fun x =>
    Real.sq_sqrt (metric_inner_self_nonneg g x (G x)))

theorem exists_entropy_cutoff (g : SmoothRiemannianMetric I M) (x : M)
    {r : ℝ} (hr : 0 < r) :
    ∃ η : M → ℝ, Continuous η ∧ (∀ y, η y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ riemannianBallOf g x (r / 2), η y = 1) ∧
      Function.support η ⊆ riemannianBallOf g x r ∧
      HasWeakRiemannianGradLp g η (gradFun g η) ∧
      MemLp (fun y => Real.sqrt (g.inner y (gradFun g η y) (gradFun g η y))) 2
        (riemannianVolumeMeasure I M g) ∧
      (∀ y, Real.sqrt (g.inner y (gradFun g η y) (gradFun g η y)) ≤ 3 / r) ∧
      (∀ y ∉ riemannianBallOf g x r, gradFun g η y = 0) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  have hg : RiemannianMetricComplete g := RiemannianMetricComplete.of_compact g
  obtain ⟨η, hηcont, hηrange, hηone, hηsupp, hηweak, hηgrad2, hηgrad⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_lipschitz_cutoff g hg x hr
  refine ⟨η, hηcont, hηrange, hηone, hηsupp, hηweak, hηgrad2, hηgrad, ?_⟩
  intro y hy
  have hz : η y = 0 := by
    by_contra hz
    exact hy (hηsupp hz)
  exact gradFun_eq_zero_of_nonneg_of_eq_zero g (fun z => (hηrange z).1) hz

theorem exists_normalized_cutoff_wform (g : SmoothRiemannianMetric I M) (x : M)
    {r D b : ℝ} (hr : 0 < r) (hD : 1 ≤ D)
    (hdoubling : (riemannianVolumeMeasure I M g (riemannianBallOf g x r)).toReal ≤
      D * (riemannianVolumeMeasure I M g (riemannianBallOf g x (r / 2))).toReal)
    {R : M → ℝ} (hR : Continuous R)
    (hscalar : ∀ y ∈ riemannianBallOf g x r, R y ≤ b * r⁻¹ ^ 2) :
    ∃ w : M → ℝ, ∃ G : ∀ y : M, TangentSpace I y,
      Continuous w ∧ MemLp w 2 (riemannianVolumeMeasure I M g) ∧
      HasWeakRiemannianGradLp g w G ∧
      MemLp (fun y => Real.sqrt (g.inner y (G y) (G y))) 2 (riemannianVolumeMeasure I M g) ∧
      (∀ y, 0 ≤ w y) ∧ (∫ y, w y ^ 2 ∂riemannianVolumeMeasure I M g) = 1 ∧
      (∫ y, 4 * r ^ 2 * g.inner y (G y) (G y) + r ^ 2 * R y * w y ^ 2 -
        w y ^ 2 * Real.log (w y ^ 2) ∂riemannianVolumeMeasure I M g) ≤
        36 * D + b + Real.log (riemannianVolumeMeasure I M g (riemannianBallOf g x r)).toReal := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  let A := riemannianBallOf g x (r / 2)
  let U := riemannianBallOf g x r
  have hA : MeasurableSet A := (ball_isOpen g x (r / 2)).measurableSet
  have hU : MeasurableSet U := (ball_isOpen g x r).measurableSet
  have hApos : 0 < (μ A).toReal := by
    apply ENNReal.toReal_pos
    · apply ne_of_gt
      apply (ball_isOpen g x (r / 2)).measure_pos μ
      refine ⟨x, ?_⟩
      change riemannianEDistOf g x x < ENNReal.ofReal (r / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (half_pos hr)
    · exact measure_ne_top μ A
  have hg : RiemannianMetricComplete g := RiemannianMetricComplete.of_compact g
  obtain ⟨η, hηcont, hηrange, hηone, hηsupp, hηweak, hηgrad2, hηgrad⟩ :=
    DifferentialGeometry.Geometry.Metric.exists_lipschitz_cutoff g hg x hr
  have hηzero (y : M) (hy : y ∉ U) : gradFun g η y = 0 := by
    have hz : η y = 0 := by
      by_contra h
      exact hy (hηsupp h)
    exact gradFun_eq_zero_of_nonneg_of_eq_zero g (fun z => (hηrange z).1) hz
  have hη2 : MemLp η 2 μ := hηcont.memLp_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hηsq := hη2.integrable_sq
  let m : ℝ := ∫ y, η y ^ 2 ∂μ
  have hAm : (μ A).toReal ≤ m := by
    calc
      _ = ∫ y, A.indicator (fun _ => (1 : ℝ)) y ∂μ := by simp [hA, Measure.real]
      _ ≤ ∫ y, η y ^ 2 ∂μ := by
        apply integral_mono ((integrable_const (1 : ℝ)).indicator hA) hηsq
        intro y
        change A.indicator (fun _ => (1 : ℝ)) y ≤ η y ^ 2
        by_cases hy : y ∈ A
        · rw [indicator_of_mem hy, hηone y hy]
          norm_num
        · rw [indicator_of_notMem hy]
          exact sq_nonneg _
  have hmpos : 0 < m := hApos.trans_le hAm
  have hηoutside (y : M) (hy : y ∉ U) : η y = 0 := by
    by_contra h
    exact hy (hηsupp h)
  have hmU : m ≤ (μ U).toReal := by
    calc
      m ≤ ∫ y, U.indicator (fun _ => (1 : ℝ)) y ∂μ := by
        apply integral_mono hηsq ((integrable_const (1 : ℝ)).indicator hU)
        intro y
        change η y ^ 2 ≤ U.indicator (fun _ => (1 : ℝ)) y
        by_cases hy : y ∈ U
        · rw [indicator_of_mem hy]
          nlinarith [(hηrange y).1, (hηrange y).2]
        · rw [indicator_of_notMem hy, hηoutside y hy]
          norm_num
      _ = (μ U).toReal := by simp [hU, Measure.real]
  have hUm : (μ U).toReal ≤ D * m :=
    hdoubling.trans (mul_le_mul_of_nonneg_left hAm (zero_le_one.trans hD))
  have hηenergy := energy_integrable g hηgrad2
  have henergy : (∫ y, g.inner y (gradFun g η y) (gradFun g η y) ∂μ) ≤
      (3 / r) ^ 2 * (μ U).toReal := by
    calc
      _ ≤ ∫ y, U.indicator (fun _ => (3 / r) ^ 2) y ∂μ := by
        apply integral_mono hηenergy ((integrable_const ((3 / r) ^ 2)).indicator hU)
        intro y
        change g.inner y (gradFun g η y) (gradFun g η y) ≤ U.indicator (fun _ => (3 / r) ^ 2) y
        by_cases hy : y ∈ U
        · rw [indicator_of_mem hy]
          have hs := (sq_le_sq₀ (Real.sqrt_nonneg _)
            (by positivity : 0 ≤ 3 / r)).2 (hηgrad y)
          rwa [Real.sq_sqrt (metric_inner_self_nonneg g y (gradFun g η y))] at hs
        · rw [indicator_of_notMem hy, hηzero y hy]
          simp
      _ = (3 / r) ^ 2 * (μ U).toReal := by simp [hU, Measure.real, mul_comm]
  let c : ℝ := (Real.sqrt m)⁻¹
  have hcpos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hmpos)
  have hc2 : c ^ 2 = m⁻¹ := by dsimp only [c]; rw [inv_pow, Real.sq_sqrt hmpos.le]
  have hc2m : c ^ 2 * m = 1 := by rw [hc2]; exact inv_mul_cancel₀ hmpos.ne'
  let w : M → ℝ := fun y => c * η y
  let G : ∀ y : M, TangentSpace I y := fun y => c • gradFun g η y
  have hwcont : Continuous w := continuous_const.mul hηcont
  have hw2 : MemLp w 2 μ := hη2.const_mul c
  have hwpos (y : M) : 0 ≤ w y := mul_nonneg hcpos.le (hηrange y).1
  have hwmass : (∫ y, w y ^ 2 ∂μ) = 1 := by
    simp only [w, mul_pow, integral_const_mul]
    exact hc2m
  have hwgrad2 : MemLp (fun y => Real.sqrt (g.inner y (G y) (G y))) 2 μ := by
    have hpoint (y : M) : Real.sqrt (g.inner y (G y) (G y)) =
        c * Real.sqrt (g.inner y (gradFun g η y) (gradFun g η y)) := by
      dsimp only [G]
      rw [Geometry.Riemannian.sqrt_inner_smul, abs_of_nonneg hcpos.le]
    simpa only [hpoint] using hηgrad2.const_mul c
  have hwweak : HasWeakRiemannianGradLp g w G :=
    hηweak.const_smul (by norm_num : (1 : ℝ≥0∞) ≤ 2) c hη2
  have hGenergy := energy_integrable g hwgrad2
  have hGeq : (∫ y, g.inner y (G y) (G y) ∂μ) =
      c ^ 2 * (∫ y, g.inner y (gradFun g η y) (gradFun g η y) ∂μ) := by
    simp only [G, SmoothRiemannianMetric.metric_inner_smul_self, integral_const_mul]
  have hgradbound : 4 * r ^ 2 * (∫ y, g.inner y (G y) (G y) ∂μ) ≤ 36 * D := by
    rw [hGeq]
    calc
      _ ≤ 4 * r ^ 2 * (c ^ 2 * ((3 / r) ^ 2 * (μ U).toReal)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy (sq_nonneg c))
          (mul_nonneg (by norm_num) (sq_nonneg r))
      _ = 36 * (c ^ 2 * (μ U).toReal) := by field_simp [hr.ne']; ring
      _ ≤ 36 * (c ^ 2 * (D * m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUm (sq_nonneg c)) (by norm_num)
      _ = 36 * D := by rw [mul_left_comm (c ^ 2) D m, hc2m, mul_one]
  have hwsupp : Function.support w ⊆ U := by
    intro y hy
    by_contra hout
    exact hy (by dsimp only [w]; rw [hηoutside y hout, mul_zero])
  have hRs : Integrable (fun y => R y * w y ^ 2) μ :=
    integrable_of_continuous_compactSpace g (hR.mul (hwcont.pow 2))
  have hscalarbound : r ^ 2 * (∫ y, R y * w y ^ 2 ∂μ) ≤ b := by
    have hRint : (∫ y, R y * w y ^ 2 ∂μ) ≤ b * r⁻¹ ^ 2 := by
      calc
        _ ≤ ∫ y, (b * r⁻¹ ^ 2) * w y ^ 2 ∂μ := by
          apply integral_mono hRs (hw2.integrable_sq.const_mul _)
          intro y
          by_cases hy : y ∈ U
          · exact mul_le_mul_of_nonneg_right (hscalar y hy) (sq_nonneg _)
          · have hz : w y = 0 := by by_contra h; exact hy (hwsupp h)
            simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]
        _ = b * r⁻¹ ^ 2 := by rw [integral_const_mul, hwmass, mul_one]
    calc
      _ ≤ r ^ 2 * (b * r⁻¹ ^ 2) := mul_le_mul_of_nonneg_left hRint (sq_nonneg r)
      _ = b := by field_simp [hr.ne']
  have hH : Integrable (fun y => w y ^ 2 * Real.log (w y ^ 2)) μ :=
    integrable_of_continuous_compactSpace g (Real.continuous_mul_log.comp (hwcont.pow 2))
  have hsqSupp : Function.support (fun y => w y ^ 2) ⊆ U := by
    intro y hy
    apply hwsupp
    intro hz
    exact hy (by change w y ^ 2 = 0; rw [hz]; norm_num)
  have hentropy := DifferentialGeometry.Analysis.Integration.entropy_support_le μ
    (hwcont.pow 2).measurable hw2.integrable_sq (fun y => sq_nonneg (w y)) hwmass hH hsqSupp
  change -(∫ y, w y ^ 2 * Real.log (w y ^ 2) ∂μ) ≤ Real.log (μ U).toReal at hentropy
  refine ⟨w, G, hwcont, hw2, hwweak, hwgrad2, hwpos, hwmass, ?_⟩
  have hW : (∫ y, 4 * r ^ 2 * g.inner y (G y) (G y) + r ^ 2 * R y * w y ^ 2 -
      w y ^ 2 * Real.log (w y ^ 2) ∂μ) =
      4 * r ^ 2 * (∫ y, g.inner y (G y) (G y) ∂μ) +
        r ^ 2 * (∫ y, R y * w y ^ 2 ∂μ) - (∫ y, w y ^ 2 * Real.log (w y ^ 2) ∂μ) := by
    simp_rw [mul_assoc (r ^ 2)]
    have hsum : Integrable (fun y => 4 * r ^ 2 * g.inner y (G y) (G y) +
        r ^ 2 * (R y * w y ^ 2)) μ :=
      (hGenergy.const_mul (4 * r ^ 2)).add (hRs.const_mul (r ^ 2))
    rw [integral_sub hsum hH,
      integral_add (hGenergy.const_mul (4 * r ^ 2)) (hRs.const_mul (r ^ 2)),
      integral_const_mul, integral_const_mul]
  rw [hW]
  change 4 * r ^ 2 * (∫ y, g.inner y (G y) (G y) ∂μ) +
    r ^ 2 * (∫ y, R y * w y ^ 2 ∂μ) - (∫ y, w y ^ 2 * Real.log (w y ^ 2) ∂μ) ≤
      36 * D + b + Real.log (μ U).toReal
  linarith only [hgradbound, hscalarbound, hentropy]
end CutoffConstruction

section EntropyFunctional

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

structure EntropyTest (g : SmoothRiemannianMetric I M) where
  value : M → ℝ
  gradient : M → E
  value_memLp : MemLp value 2 (riemannianVolumeMeasure I M g)
  weak_gradient : HasWeakRiemannianGradLp g value gradient
  gradient_memLp : MemLp (fun x => Real.sqrt (g.inner x (gradient x) (gradient x))) 2
    (riemannianVolumeMeasure I M g)
  nonnegative : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ value x
  normalized : (∫ x, value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1

namespace EntropyTest

variable {g : SmoothRiemannianMetric I M}

omit [CompleteSpace E] in
@[simp] theorem value_mk {value : M → ℝ} {gradient : M → E}
    {value_memLp : MemLp value 2 (riemannianVolumeMeasure I M g)}
    {weak_gradient : HasWeakRiemannianGradLp g value gradient}
    {gradient_memLp : MemLp (fun x => Real.sqrt (g.inner x (gradient x) (gradient x))) 2
      (riemannianVolumeMeasure I M g)}
    {nonnegative : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ value x}
    {normalized : (∫ x, value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1} :
    (mk value gradient value_memLp weak_gradient gradient_memLp nonnegative normalized).value =
      value := rfl

omit [CompleteSpace E] in
@[simp] theorem gradient_mk {value : M → ℝ} {gradient : M → E}
    {value_memLp : MemLp value 2 (riemannianVolumeMeasure I M g)}
    {weak_gradient : HasWeakRiemannianGradLp g value gradient}
    {gradient_memLp : MemLp (fun x => Real.sqrt (g.inner x (gradient x) (gradient x))) 2
      (riemannianVolumeMeasure I M g)}
    {nonnegative : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ value x}
    {normalized : (∫ x, value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1} :
    (mk value gradient value_memLp weak_gradient gradient_memLp nonnegative normalized).gradient =
      gradient := rfl

omit [CompleteSpace E] in
@[simp] theorem value_memLp_mk {value : M → ℝ} {gradient : M → E}
    {value_memLp : MemLp value 2 (riemannianVolumeMeasure I M g)}
    {weak_gradient : HasWeakRiemannianGradLp g value gradient}
    {gradient_memLp : MemLp (fun x => Real.sqrt (g.inner x (gradient x) (gradient x))) 2
      (riemannianVolumeMeasure I M g)}
    {nonnegative : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ value x}
    {normalized : (∫ x, value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1} :
    (mk value gradient value_memLp weak_gradient gradient_memLp nonnegative normalized).value_memLp =
      value_memLp := rfl

omit [CompleteSpace E] in
@[simp] theorem weak_gradient_mk {value : M → ℝ} {gradient : M → E}
    {value_memLp : MemLp value 2 (riemannianVolumeMeasure I M g)}
    {weak_gradient : HasWeakRiemannianGradLp g value gradient}
    {gradient_memLp : MemLp (fun x => Real.sqrt (g.inner x (gradient x) (gradient x))) 2
      (riemannianVolumeMeasure I M g)}
    {nonnegative : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ value x}
    {normalized : (∫ x, value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1} :
    (mk value gradient value_memLp weak_gradient gradient_memLp nonnegative normalized).weak_gradient =
      weak_gradient := rfl

omit [CompleteSpace E] in
@[simp] theorem gradient_memLp_mk {value : M → ℝ} {gradient : M → E}
    {value_memLp : MemLp value 2 (riemannianVolumeMeasure I M g)}
    {weak_gradient : HasWeakRiemannianGradLp g value gradient}
    {gradient_memLp : MemLp (fun x => Real.sqrt (g.inner x (gradient x) (gradient x))) 2
      (riemannianVolumeMeasure I M g)}
    {nonnegative : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ value x}
    {normalized : (∫ x, value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1} :
    (mk value gradient value_memLp weak_gradient gradient_memLp nonnegative normalized).gradient_memLp =
      gradient_memLp := rfl

omit [CompleteSpace E] in
@[simp] theorem nonnegative_mk {value : M → ℝ} {gradient : M → E}
    {value_memLp : MemLp value 2 (riemannianVolumeMeasure I M g)}
    {weak_gradient : HasWeakRiemannianGradLp g value gradient}
    {gradient_memLp : MemLp (fun x => Real.sqrt (g.inner x (gradient x) (gradient x))) 2
      (riemannianVolumeMeasure I M g)}
    {nonnegative : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ value x}
    {normalized : (∫ x, value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1} :
    (mk value gradient value_memLp weak_gradient gradient_memLp nonnegative normalized).nonnegative =
      nonnegative := rfl

omit [CompleteSpace E] in
@[simp] theorem normalized_mk {value : M → ℝ} {gradient : M → E}
    {value_memLp : MemLp value 2 (riemannianVolumeMeasure I M g)}
    {weak_gradient : HasWeakRiemannianGradLp g value gradient}
    {gradient_memLp : MemLp (fun x => Real.sqrt (g.inner x (gradient x) (gradient x))) 2
      (riemannianVolumeMeasure I M g)}
    {nonnegative : ∀ᵐ x ∂(riemannianVolumeMeasure I M g), 0 ≤ value x}
    {normalized : (∫ x, value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1} :
    (mk value gradient value_memLp weak_gradient gradient_memLp nonnegative normalized).normalized =
      normalized := rfl

end EntropyTest

def entropyValue (g : SmoothRiemannianMetric I M) (tau : ℝ) (w : EntropyTest g) : ℝ :=
  (∫ x, 4 * tau * g.inner x (w.gradient x) (w.gradient x) +
      tau * metricScalarAt g x * w.value x ^ 2 -
      w.value x ^ 2 * Real.log (w.value x ^ 2)
      ∂(riemannianVolumeMeasure I M g)) -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * tau) - Module.finrank ℝ E

def muSobolev (g : SmoothRiemannianMetric I M) (tau : ℝ) : EReal :=
  ⨅ w : EntropyTest g, (entropyValue g tau w : EReal)

def muSmooth (g : SmoothRiemannianMetric I M) (tau : ℝ) : EReal :=
  ⨅ (w : EntropyTest g) (_ : ContMDiff I 𝓘(ℝ, ℝ) ∞ w.value)
    (_ : ∀ x, 0 < w.value x), (entropyValue g tau w : EReal)

omit [CompleteSpace E] in
lemma hasWeakRiemannianGradLp_gradFun_of_contMDiff [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    HasWeakRiemannianGradLp (I := I) (M := M) g u
      (fun x => DifferentialGeometry.Geometry.Operator.gradFun g u x) := by
  let G₀ : M → E := fun x =>
    ((DifferentialGeometry.Geometry.Operator.gradG (I := I) g ⟨u, hu⟩ :
      Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x : E)
  have hbase : HasWeakRiemannianGradLp (I := I) (M := M) g u G₀ :=
    hasWeakRiemannianGradLp_of_smooth (I := I) (M := M)
      (DifferentialGeometry.Analysis.Sobolev.Intrinsic.hasWeakRiemannianGrad_grad_g_of_contMDiff
        (I := I) (M := M) g hu)
  refine DifferentialGeometry.Analysis.Sobolev.IntrinsicH1Lp.hasWeakRiemannianGradLp_congr_ae
    (I := I) (M := M) (g := g) (u := u) (u' := u) (G := G₀)
    (G' := fun x => DifferentialGeometry.Geometry.Operator.gradFun g u x)
    (Filter.EventuallyEq.refl _ u) ?_ hbase
  filter_upwards with x
  exact DifferentialGeometry.Geometry.Operator.grad_g_apply (I := I) g ⟨u, hu⟩ x

private lemma exists_entropyTest_approx [I.Boundaryless] [Nonempty M]
    (g : SmoothRiemannianMetric I M)
    (hdim : 2 ≤ Module.finrank ℝ E) {tau : ℝ} (htau : 0 < tau)
    (hRc : Continuous (fun x : M => metricScalarAt g x))
    (w : EntropyTest g) {eps : ℝ} (heps : 0 < eps) :
    ∃ W' : EntropyTest g, ContMDiff I 𝓘(ℝ, ℝ) ∞ W'.value ∧
      (∀ x : M, 0 < W'.value x) ∧
      entropyValue g tau W' ≤ entropyValue g tau w + eps := by
  obtain ⟨v, hv, hmass, hbound⟩ :=
    HasWeakRiemannianGradLp.exists_smooth_normalized_wform_le (I := I) (M := M)
      (g := g) hdim w.weak_gradient w.value_memLp w.gradient_memLp w.normalized
      hRc tau (by linarith : 0 < eps / 2)
  have hvgradi : Integrable (fun x => g.inner x
      (DifferentialGeometry.Geometry.Operator.gradientFun (I := I) g v x)
      (DifferentialGeometry.Geometry.Operator.gradientFun (I := I) g v x))
      (riemannianVolumeMeasure I M g) :=
    integrable_metric_energy_of_memLp (I := I) (M := M) g
      (DifferentialGeometry.Analysis.Sobolev.Equivalence.memLp_g_norm_gradFun_smooth
        (I := I) (M := M) g 2 hv)
  obtain ⟨v', hv', hv'pos, hv'mass, hbound'⟩ :=
    DifferentialGeometry.RicciFlow.Entropy.exists_pos_wform (I := I) (M := M) g
      hv hmass hvgradi hRc (C := 0) (tau := tau) (δ := eps / 2) htau.le
      (by linarith : 0 < eps / 2)
  have hv'2 : MemLp v' 2 (riemannianVolumeMeasure I M g) :=
    (MemW1pIntrinsicLp_of_contMDiff (I := I) (M := M) g 2 hv').1
  have hgrad2 : MemLp (fun x => Real.sqrt
      (g.inner x (DifferentialGeometry.Geometry.Operator.gradFun g v' x)
        (DifferentialGeometry.Geometry.Operator.gradFun g v' x))) 2
      (riemannianVolumeMeasure I M g) :=
    DifferentialGeometry.Analysis.Sobolev.Equivalence.memLp_g_norm_gradFun_smooth
      (I := I) (M := M) g 2 hv'
  let W' : EntropyTest g :=
    { value := v'
      gradient := fun x => DifferentialGeometry.Geometry.Operator.gradFun g v' x
      value_memLp := hv'2
      weak_gradient := hasWeakRiemannianGradLp_gradFun_of_contMDiff (I := I) (M := M) hv'
      gradient_memLp := hgrad2
      nonnegative := Filter.Eventually.of_forall fun x => (hv'pos x).le
      normalized := hv'mass }
  refine ⟨W', hv', hv'pos, ?_⟩
  have hF' : entropyValue g tau W' =
      (∫ x, 4 * tau * g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun g v' x)
          (DifferentialGeometry.Geometry.Operator.gradFun g v' x) +
        tau * metricScalarAt g x * v' x ^ 2 - v' x ^ 2 * Real.log (v' x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * tau) -
        Module.finrank ℝ E := rfl
  have hFw : entropyValue g tau w =
      (∫ x, 4 * tau * g.inner x (w.gradient x) (w.gradient x) +
        tau * metricScalarAt g x * w.value x ^ 2 - w.value x ^ 2 * Real.log (w.value x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * tau) -
        Module.finrank ℝ E := rfl
  have hb' : (∫ x, 4 * tau * g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun g v' x)
        (DifferentialGeometry.Geometry.Operator.gradFun g v' x) +
      tau * metricScalarAt g x * v' x ^ 2 - v' x ^ 2 * Real.log (v' x ^ 2)
      ∂(riemannianVolumeMeasure I M g)) ≤
      (∫ x, 4 * tau * g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun g v x)
          (DifferentialGeometry.Geometry.Operator.gradFun g v x) +
        tau * metricScalarAt g x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) + eps / 2 := by
    simpa only [zero_mul, add_zero,
      DifferentialGeometry.Geometry.Connection.gradient_eq_gradFun] using hbound'
  have hb : (∫ x, 4 * tau * g.inner x
        (DifferentialGeometry.Geometry.Operator.gradFun g v x)
        (DifferentialGeometry.Geometry.Operator.gradFun g v x) +
      tau * metricScalarAt g x * v x ^ 2 - v x ^ 2 * Real.log (v x ^ 2)
      ∂(riemannianVolumeMeasure I M g)) ≤
      (∫ x, 4 * tau * g.inner x (w.gradient x) (w.gradient x) +
        tau * metricScalarAt g x * w.value x ^ 2 - w.value x ^ 2 * Real.log (w.value x ^ 2)
        ∂(riemannianVolumeMeasure I M g)) + eps / 2 := hbound
  rw [hF', hFw]
  linarith
theorem mu_sobolev_relaxation [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : 2 ≤ Module.finrank ℝ E)
    {tau : ℝ} (htau : 0 < tau) :
    (∀ w : EntropyTest g, Integrable (fun x => w.value x ^ 2 * Real.log (w.value x ^ 2))
      (riemannianVolumeMeasure I M g)) ∧ muSobolev g tau = muSmooth g tau := by
  refine ⟨?_, ?_⟩
  · intro w
    exact (show MemW1pIntrinsicLp (I := I) (M := M) g 2 w.value from
      ⟨w.value_memLp, w.gradient, w.weak_gradient, w.gradient_memLp⟩)
      |>.integrable_sq_mul_log_sq hdim
  · have hRc : Continuous (fun x : M => metricScalarAt g x) :=
      (metricScalar_smooth (I := I) (M := M) g).continuous
    have hle : muSobolev g tau ≤ muSmooth g tau := by
      unfold muSobolev muSmooth
      refine le_iInf fun w => le_iInf fun h1 => le_iInf fun h2 => ?_
      exact iInf_le (fun w : EntropyTest g => (entropyValue g tau w : EReal)) w
    by_cases hM : Nonempty M
    · have hMne : Nonempty M := hM
      have hge : muSmooth g tau ≤ muSobolev g tau := by
        unfold muSobolev muSmooth
        refine le_iInf fun w : EntropyTest g => ?_
        by_contra hcon
        rw [not_le] at hcon
        obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
        have hwlt : entropyValue g tau w < r := EReal.coe_lt_coe_iff.mp hr1
        obtain ⟨W', hW'smooth, hW'pos, hW'le⟩ :=
          exists_entropyTest_approx (I := I) (M := M) g hdim htau hRc w
            (eps := (r - entropyValue g tau w) / 2) (by linarith)
        have hW'r : entropyValue g tau W' < r := by linarith
        have hchain : (r : EReal) < (entropyValue g tau W' : EReal) :=
          lt_of_lt_of_le hr2 (le_trans (iInf_le _ W')
            (le_trans (iInf_le _ hW'smooth) (iInf_le _ hW'pos)))
        exact absurd hchain (not_lt_of_ge (EReal.coe_le_coe hW'r.le))
      exact le_antisymm hle hge
    · have hMempty : IsEmpty M := not_nonempty_iff.mp hM
      have hempty : IsEmpty (EntropyTest g) := ⟨fun w => by
        have hμ : riemannianVolumeMeasure I M g = 0 :=
          MeasureTheory.Measure.eq_zero_of_isEmpty (riemannianVolumeMeasure I M g)
        have hz : (∫ x, w.value x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 0 := by
          rw [hμ]
          simp
        have hnorm := w.normalized
        rw [hz] at hnorm
        exact zero_ne_one hnorm⟩
      have h1 : muSobolev g tau = ⊤ := by
        unfold muSobolev
        exact iInf_of_empty _
      have h2 : muSmooth g tau = ⊤ := by
        unfold muSmooth
        exact iInf_of_empty _
      rw [h1, h2]

omit [CompleteSpace E] in
theorem exists_entropyTest_of_contMDiff [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {v : M → ℝ} (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v)
    (hpos : ∀ x, 0 < v x)
    (hmass : (∫ x, v x ^ 2 ∂(riemannianVolumeMeasure I M g)) = 1) :
    ∃ w : EntropyTest g, w.value = v := by
  classical
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  obtain ⟨B, hB⟩ := (isCompact_range hv.continuous.norm).bddAbove
  have hvmLp : MemLp v 2 (riemannianVolumeMeasure I M g) :=
    MemLp.of_bound hv.continuous.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => hB ⟨x, rfl⟩)
  exact ⟨{ value := v
           gradient := fun x => DifferentialGeometry.Geometry.Operator.gradFun g v x
           value_memLp := hvmLp
           weak_gradient := hasWeakRiemannianGradLp_gradFun_of_contMDiff (I := I) (M := M) hv
           gradient_memLp :=
             DifferentialGeometry.Analysis.Sobolev.Equivalence.memLp_g_norm_gradFun_smooth
               (I := I) (M := M) g 2 hv
           nonnegative := Filter.Eventually.of_forall fun x => (hpos x).le
           normalized := hmass }, rfl⟩

def cutoffEntropyConstant (n : ℕ) (D b : ℝ) : ℝ :=
  36 * D + b + D / Real.exp 1 - (n : ℝ) / 2 * Real.log (4 * Real.pi) - n

theorem muSobolev_le_log_volume_add_of_doubling [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : 2 ≤ Module.finrank ℝ E)
    (x : M) {r D b : ℝ} (hr : 0 < r) (hD : 1 ≤ D) (hb : 0 ≤ b)
    (hdoubling : (riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x r)).toReal ≤
      D * (riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x (r / 2))).toReal)
    (hscalar : ∀ y ∈ riemannianBallOf (I := I) g x r, metricScalarAt g y ≤ b * r⁻¹ ^ 2) :
    muSobolev g (r ^ 2) ≤
      ((Real.log ((riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x r)).toReal /
        r ^ Module.finrank ℝ E) + cutoffEntropyConstant (Module.finrank ℝ E) D b : ℝ) : EReal) := by
  let _ := hdim
  let _ := hb
  let μ := riemannianVolumeMeasure I M g
  let U : Set M := riemannianBallOf (I := I) g x r
  have hVpos : 0 < (μ U).toReal := by
    simpa only [μ, U, riemannianBallOf] using
      DifferentialGeometry.Geometry.Riemannian.VolumeComparison.edist_vol_pos
        (I := I) (M := M) g x hr
  obtain ⟨w, G, _hwcont, hw2, hwweak, hwgrad2, hwpos, hwmass, hwbound⟩ :=
    exists_normalized_cutoff_wform (I := I) (M := M) g x hr hD hdoubling
      (R := fun y => metricScalarAt (I := I) (M := M) g y)
      (metricScalar_smooth (I := I) (M := M) g).continuous
      (fun y hy => hscalar y hy)
  let W : EntropyTest g :=
    { value := w
      gradient := G
      value_memLp := hw2
      weak_gradient := hwweak
      gradient_memLp := hwgrad2
      nonnegative := Filter.Eventually.of_forall hwpos
      normalized := hwmass }
  refine (iInf_le (fun w : EntropyTest g => (entropyValue g (r ^ 2) w : EReal)) W).trans ?_
  have hbound : (∫ y, 4 * r ^ 2 * g.inner y (G y) (G y) +
        r ^ 2 * metricScalarAt g y * w y ^ 2 -
        w y ^ 2 * Real.log (w y ^ 2) ∂μ) ≤
      36 * D + b + Real.log (μ U).toReal := by
    simpa only [μ, U] using hwbound
  have hlog4 : Real.log (4 * Real.pi * r ^ 2) =
      Real.log (4 * Real.pi) + 2 * Real.log r := by
    rw [Real.log_mul (by positivity) (pow_ne_zero 2 hr.ne'), Real.log_pow]
    norm_num
  have hkey : entropyValue g (r ^ 2) W ≤
      Real.log ((μ U).toReal / r ^ Module.finrank ℝ E) +
        cutoffEntropyConstant (Module.finrank ℝ E) D b := by
    have hE : entropyValue g (r ^ 2) W =
        (∫ y, 4 * r ^ 2 * g.inner y (G y) (G y) +
          r ^ 2 * metricScalarAt g y * w y ^ 2 -
          w y ^ 2 * Real.log (w y ^ 2) ∂μ) -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * r ^ 2) -
          Module.finrank ℝ E := rfl
    have hlogV : Real.log ((μ U).toReal / r ^ Module.finrank ℝ E) =
        Real.log (μ U).toReal - (Module.finrank ℝ E : ℝ) * Real.log r := by
      rw [Real.log_div hVpos.ne' (pow_ne_zero _ hr.ne'), Real.log_pow]
    have hconst : cutoffEntropyConstant (Module.finrank ℝ E) D b =
        36 * D + b + D / Real.exp 1 -
          (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi) -
          Module.finrank ℝ E := rfl
    have hDe : 0 ≤ D / Real.exp 1 :=
      div_nonneg (le_trans zero_le_one hD) (Real.exp_pos 1).le
    rw [hE, hlogV, hlog4, hconst]
    linarith only [hbound, hDe]
  exact EReal.coe_le_coe hkey

section LocalEntropyVolume

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

open _root_.Bundle DifferentialGeometry.Geometry.Riemannian

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_uniform_entropy_volume_upper_bound [I.Boundaryless]
    (hdim : 2 ≤ Module.finrank ℝ E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ C : ℝ, ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ), 0 < r →
      (∀ y ∈ riemannianBallOf (I := I) g x r, ∀ v : TangentSpace I y,
        -a * r⁻¹ ^ 2 * g.inner y v v ≤ metricRicciAt g y (fun _ => v)) →
      (∀ y ∈ riemannianBallOf (I := I) g x r, metricScalarAt g y ≤ b * r⁻¹ ^ 2) →
      muSobolev g (r ^ 2) ≤
        ((Real.log ((riemannianVolumeMeasure I M g (riemannianBallOf (I := I) g x r)).toReal /
          r ^ Module.finrank ℝ E) + C : ℝ) : EReal) := by
  refine ⟨cutoffEntropyConstant (Module.finrank ℝ E)
    (max 1 (DifferentialGeometry.Geometry.Riemannian.VolumeComparison.doublingConstant
      (Module.finrank ℝ E) a)) b, ?_⟩
  intro M _ _ _ _ _ _ g x r hr hRic hscalar
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
    (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : PseudoEMetricSpace M := inferInstance
  let : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  let : CompleteSpace M := (RiemannianMetricComplete.of_compact (I := I) g).complete
  have hEnorm : IsMetricNorm (I := I) (M := M) g :=
    fun y v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g y v
  refine muSobolev_le_log_volume_add_of_doubling (I := I) (M := M) g hdim x hr (le_max_left _ _) hb ?_ hscalar
  have hballR : riemannianBallOf (I := I) g x r =
      {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal r} := by
    unfold riemannianBallOf
    rfl
  have hballS : riemannianBallOf (I := I) g x (r / 2) =
      {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal (r / 2)} := by
    unfold riemannianBallOf
    rfl
  have hRicOn : DifferentialGeometry.Geometry.Riemannian.VolumeComparison.ricciBoundedBelowOn
      (I := I) g {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal r} (-a / r ^ 2) := by
    intro y hy v
    have hyb : y ∈ riemannianBallOf (I := I) g x r := by
      rw [hballR]
      exact hy
    have h := hRic y hyb v
    have hmetric : metricRicciAt (I := I) g y (fun _ : Fin 2 => v) =
        ricciTensor (I := I) g y v v := by
      have hv : (fun _ : Fin 2 => v) = vec2 v v := by
        funext i
        fin_cases i <;> simp [vec2]
      rw [hv]
      exact metricRicciAt_apply_eq_ricciTensor (I := I) g y v v
    have hc : -a * r⁻¹ ^ 2 = -a / r ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    rw [hmetric, hc] at h
    exact h
  rw [hballR, hballS]
  have hmain := DifferentialGeometry.Geometry.Riemannian.VolumeComparison.localDoubling
    (I := I) (M := M) g hEnorm x hdim ha hr hRicOn
  have hmono : (riemannianVolumeMeasure I M g
        {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal (r / 2)}) ≤
      riemannianVolumeMeasure I M g
        {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal r} :=
    measure_mono fun y hy => lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal (by linarith))
  have hdcpos : 0 ≤ DifferentialGeometry.Geometry.Riemannian.VolumeComparison.doublingConstant
      (Module.finrank ℝ E) a :=
    (DifferentialGeometry.Geometry.Riemannian.VolumeComparison.doublingConstant_pos
      (Module.finrank ℝ E) a hdim ha).le
  calc (riemannianVolumeMeasure I M g
        {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal r}).toReal
      ≤ (ENNReal.ofReal
            (DifferentialGeometry.Geometry.Riemannian.VolumeComparison.doublingConstant
              (Module.finrank ℝ E) a) *
          riemannianVolumeMeasure I M g
            {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal (r / 2)}).toReal :=
        ENNReal.toReal_mono' hmain fun hb => by
          rcases ENNReal.mul_eq_top.1 hb with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact top_unique (h2 ▸ hmono)
          · exact absurd h1 ENNReal.ofReal_ne_top
      _ = DifferentialGeometry.Geometry.Riemannian.VolumeComparison.doublingConstant
            (Module.finrank ℝ E) a *
          (riemannianVolumeMeasure I M g
            {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal (r / 2)}).toReal :=
        ENNReal.toReal_ofReal_mul _ _ hdcpos
      _ ≤ max 1 (DifferentialGeometry.Geometry.Riemannian.VolumeComparison.doublingConstant
            (Module.finrank ℝ E) a) *
          (riemannianVolumeMeasure I M g
            {y : M | Manifold.riemannianEDist I x y < ENNReal.ofReal (r / 2)}).toReal :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg

end LocalEntropyVolume

end EntropyFunctional

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
