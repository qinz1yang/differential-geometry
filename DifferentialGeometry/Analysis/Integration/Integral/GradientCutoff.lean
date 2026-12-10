module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Geometry.Comparison.DistanceCutoff
public import DifferentialGeometry.Analysis.Integration.Measure.Gradient

public section

section

noncomputable section

open Filter MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Analysis

open Geometry.Operator DifferentialGeometry.Geometry.Comparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem integrable_inner_grad_distance_cutoff
    {Q : Type*} [MeasurableSpace Q] (μ : Measure Q) (a : ℝ≥0)
    (g : SmoothRiemannianMetric I M) (h : Q → SmoothRiemannianMetric I M)
    (hgh : ∀ᵐ q ∂μ, ∀ x v, g.inner x v v ≤ (h q).inner x v v)
    (o : M) (x : Q → M) (V : ∀ q, TangentSpace I (x q))
    (C : ℝ≥0) {w : Q → ℝ} (hw : Integrable w μ) (hw0 : ∀ᵐ q ∂μ, 0 ≤ w q)
    (hV : ∀ᵐ q ∂μ, Real.sqrt ((h q).inner (x q) (V q) (V q)) ≤
      C * (1 + (riemannianEDistOf g o (x q)).toReal) * w q)
    (hmeas : AEStronglyMeasurable (fun q => (h q).inner (x q) (V q)
      (gradFun (h q) (fun y => Calculus.Cutoff.Profile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf g o y)) (x q))) μ) :
    Integrable (fun q => (h q).inner (x q) (V q)
      (gradFun (h q) (fun y => Calculus.Cutoff.Profile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf g o y)) (x q))) μ := by
  apply (hw.const_mul (Calculus.Cutoff.Profile.derivBound * C * (a + 2))).mono' hmeas
  filter_upwards [hw0, hV, hgh] with q hqw hqV hqg
  rw [Real.norm_eq_abs]
  exact abs_inner_grad_distance_cutoff_le_of_linear_growth g (h q) hqg o a C (x q) (V q) hqw hqV

theorem tendsto_integral_abs_inner_grad_distance_cutoff
    {Q ι : Type*} [MeasurableSpace Q] (μ : Measure Q)
    {l : Filter ι} [l.IsCountablyGenerated] (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0))
    (g : SmoothRiemannianMetric I M) (h : Q → SmoothRiemannianMetric I M)
    (hgh : ∀ᵐ q ∂μ, ∀ x v, g.inner x v v ≤ (h q).inner x v v)
    (o : M) (x : Q → M) (V : ∀ q, TangentSpace I (x q))
    (C : ℝ≥0) {w : Q → ℝ} (hw : Integrable w μ) (hw0 : ∀ᵐ q ∂μ, 0 ≤ w q)
    (hV : ∀ᵐ q ∂μ, Real.sqrt ((h q).inner (x q) (V q) (V q)) ≤
      C * (1 + (riemannianEDistOf g o (x q)).toReal) * w q)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun q => (h q).inner (x q) (V q)
      (gradFun (h q) (fun y => Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf g o y)) (x q))) μ) :
    Tendsto (fun i => ∫ q, |(h q).inner (x q) (V q)
      (gradFun (h q) (fun y => Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf g o y)) (x q))| ∂μ) l (𝓝 0) := by
  have haR : Tendsto (fun i => (a i : ℝ)) l (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ha
  have ha1 : ∀ᶠ i in l, (a i : ℝ) ≤ 1 :=
    (haR.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun i hi => hi.le
  have hb : ∀ᶠ i in l, ∀ᵐ q ∂μ,
      ‖(h q).inner (x q) (V q) (gradFun (h q) (fun y => Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf g o y)) (x q))‖ ≤
          (3 * Calculus.Cutoff.Profile.derivBound * C) * w q := by
    filter_upwards [ha1] with i hi
    filter_upwards [hw0, hV, hgh] with q hqw hqV hqg
    rw [Real.norm_eq_abs]
    refine (abs_inner_grad_distance_cutoff_le_of_linear_growth
      g (h q) hqg o (a i) C (x q) (V q) hqw hqV).trans ?_
    have hc : 0 ≤ Calculus.Cutoff.Profile.derivBound * C :=
      mul_nonneg Calculus.Cutoff.Profile.derivBound_nonneg C.coe_nonneg
    apply mul_le_mul_of_nonneg_right _ hqw
    calc
      _ ≤ Calculus.Cutoff.Profile.derivBound * C * 3 :=
        mul_le_mul_of_nonneg_left (by linarith) hc
      _ = _ := by ring
  have hlim : ∀ᵐ q ∂μ, Tendsto (fun i => (h q).inner (x q) (V q)
      (gradFun (h q) (fun y => Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf g o y)) (x q))) l (𝓝 0) := by
    filter_upwards [hgh] with q hqg
    apply squeeze_zero_norm (a := fun i => Real.sqrt ((h q).inner (x q) (V q) (V q)) *
      (Calculus.Cutoff.Profile.derivBound * (a i : ℝ)))
    · intro i
      rw [Real.norm_eq_abs]
      exact (DifferentialGeometry.Geometry.Metric.Coordinates.abs_inner_le_sqrt_mul_sqrt (h q) (x q) (V q) _).trans
        (mul_le_mul_of_nonneg_left
          (grad_norm_distance_cutoff_le g (h q) hqg o (a i) (x q)) (Real.sqrt_nonneg _))
    · simpa only [mul_zero] using (haR.const_mul Calculus.Cutoff.Profile.derivBound).const_mul
        (Real.sqrt ((h q).inner (x q) (V q) (V q)))
  have hma := hmeas.mono fun i hi => hi.norm
  have hh := tendsto_integral_filter_of_dominated_convergence (f := fun _ : Q => (0 : ℝ))
    (fun q => (3 * Calculus.Cutoff.Profile.derivBound * C) * w q) hma
    (by simpa only [norm_norm] using hb) (hw.const_mul _)
    (hlim.mono fun q hq => by simpa only [norm_zero] using hq.norm)
  simpa only [integral_zero, Real.norm_eq_abs] using hh

end DifferentialGeometry.Analysis
end
end

noncomputable section
open Filter MeasureTheory Bundle
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace DifferentialGeometry.Analysis
open Geometry.Operator DifferentialGeometry.Geometry.Comparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
  {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]

private theorem measurable_mul_grad_distance_cutoff
    (g : SmoothRiemannianMetric I M) (h : P → SmoothRiemannianMetric I M)
    (hh : Continuous (fun z : P × M =>
      (⟨z.2, (h z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))))
    {u : P → M → ℝ} (hu : Continuous u.uncurry)
    {v : P × M → ℝ} (hv : Measurable v) (o : M) (a : ℝ≥0) :
    Measurable (fun z : P × M => (h z.1).inner z.2
      (v z • gradFun (h z.1) (u z.1) z.2)
      (gradFun (h z.1) (fun y => Calculus.Cutoff.Profile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf g o y)) z.2)) := by
  have hc : Continuous (fun z : P × M => Calculus.Cutoff.Profile.evalue
      ((a : ℝ≥0∞) * riemannianEDistOf g o z.2)) :=
    Calculus.Cutoff.Profile.continuous_evalue.comp
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        ((Distance.continuous_riemannianEDist g o).comp continuous_snd))
  have hg := measurable_inner_gradFun_with_param h hh (f := u)
    (h := fun _ y => Calculus.Cutoff.Profile.evalue ((a : ℝ≥0∞) * riemannianEDistOf g o y)) hu hc
  have heq : (fun z : P × M => (h z.1).inner z.2
      (v z • gradFun (h z.1) (u z.1) z.2)
      (gradFun (h z.1) (fun y => Calculus.Cutoff.Profile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf g o y)) z.2)) =
      (fun z : P × M => v z * (h z.1).inner z.2
        (gradFun (h z.1) (u z.1) z.2)
        (gradFun (h z.1) (fun y => Calculus.Cutoff.Profile.evalue
          ((a : ℝ≥0∞) * riemannianEDistOf g o y)) z.2)) := by
    funext z
    simp only [ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
  rw [heq]
  exact hv.mul hg

theorem integrable_mul_inner_grad_distance_cutoff
    (μ : Measure (P × M)) (a : ℝ≥0)
    (g : SmoothRiemannianMetric I M) (h : P → SmoothRiemannianMetric I M)
    (hh : Continuous (fun z : P × M =>
      (⟨z.2, (h z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))))
    (hgh : ∀ᵐ z ∂μ, ∀ x v, g.inner x v v ≤ (h z.1).inner x v v)
    {u : P → M → ℝ} (hu : Continuous u.uncurry) (hu0 : ∀ᵐ z ∂μ, 0 ≤ u z.1 z.2)
    {v : P × M → ℝ} (hv : Measurable v)
    (hw : Integrable (fun z => |v z| * u z.1 z.2) μ)
    (o : M) (C : ℝ≥0)
    (hgrad : ∀ᵐ z ∂μ, Real.sqrt ((h z.1).inner z.2
      (gradFun (h z.1) (u z.1) z.2) (gradFun (h z.1) (u z.1) z.2)) ≤
        C * (1 + (riemannianEDistOf g o z.2).toReal) * u z.1 z.2) :
    Integrable (fun z : P × M => v z * (h z.1).inner z.2
      (gradFun (h z.1) (u z.1) z.2)
      (gradFun (h z.1) (fun y => Calculus.Cutoff.Profile.evalue
        ((a : ℝ≥0∞) * riemannianEDistOf g o y)) z.2)) μ := by
  let V : ∀ z : P × M, TangentSpace I z.2 := fun z => v z • gradFun (h z.1) (u z.1) z.2
  have hV : ∀ᵐ z ∂μ, Real.sqrt ((h z.1).inner z.2 (V z) (V z)) ≤
      C * (1 + (riemannianEDistOf g o z.2).toReal) * (|v z| * u z.1 z.2) := by
    filter_upwards [hgrad] with z hz
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_smul]
    calc
      _ ≤ |v z| * (C * (1 + (riemannianEDistOf g o z.2).toReal) * u z.1 z.2) :=
        mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ = _ := by ring
  have hi := integrable_inner_grad_distance_cutoff μ a g (fun z => h z.1) hgh o Prod.snd V C hw
    (hu0.mono fun z hz => mul_nonneg (abs_nonneg _) hz) hV
    (measurable_mul_grad_distance_cutoff g h hh hu hv o a).aestronglyMeasurable
  simpa only [V, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul] using hi

theorem tendsto_integral_abs_mul_inner_grad_distance_cutoff
    (μ : Measure (P × M)) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (a : ι → ℝ≥0) (ha : Tendsto a l (𝓝 0))
    (g : SmoothRiemannianMetric I M) (h : P → SmoothRiemannianMetric I M)
    (hh : Continuous (fun z : P × M =>
      (⟨z.2, (h z.1).inner z.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))))
    (hgh : ∀ᵐ z ∂μ, ∀ x v, g.inner x v v ≤ (h z.1).inner x v v)
    {u : P → M → ℝ} (hu : Continuous u.uncurry) (hu0 : ∀ᵐ z ∂μ, 0 ≤ u z.1 z.2)
    {v : P × M → ℝ} (hv : Measurable v)
    (hw : Integrable (fun z => |v z| * u z.1 z.2) μ)
    (o : M) (C : ℝ≥0)
    (hgrad : ∀ᵐ z ∂μ, Real.sqrt ((h z.1).inner z.2
      (gradFun (h z.1) (u z.1) z.2) (gradFun (h z.1) (u z.1) z.2)) ≤
        C * (1 + (riemannianEDistOf g o z.2).toReal) * u z.1 z.2) :
    Tendsto (fun i => ∫ z : P × M, |v z * (h z.1).inner z.2
      (gradFun (h z.1) (u z.1) z.2)
      (gradFun (h z.1) (fun y => Calculus.Cutoff.Profile.evalue
        ((a i : ℝ≥0∞) * riemannianEDistOf g o y)) z.2)| ∂μ) l (𝓝 0) := by
  let V : ∀ z : P × M, TangentSpace I z.2 := fun z => v z • gradFun (h z.1) (u z.1) z.2
  have hV : ∀ᵐ z ∂μ, Real.sqrt ((h z.1).inner z.2 (V z) (V z)) ≤
      C * (1 + (riemannianEDistOf g o z.2).toReal) * (|v z| * u z.1 z.2) := by
    filter_upwards [hgrad] with z hz
    rw [DifferentialGeometry.Geometry.Metric.Coordinates.sqrt_inner_smul]
    calc
      _ ≤ |v z| * (C * (1 + (riemannianEDistOf g o z.2).toReal) * u z.1 z.2) :=
        mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ = _ := by ring
  have ht := tendsto_integral_abs_inner_grad_distance_cutoff μ a ha g (fun z => h z.1)
    hgh o Prod.snd V C hw (hu0.mono fun z hz => mul_nonneg (abs_nonneg _) hz) hV
    (Eventually.of_forall fun i =>
      (measurable_mul_grad_distance_cutoff g h hh hu hv o (a i)).aestronglyMeasurable)
  simpa only [V, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul] using ht

end DifferentialGeometry.Analysis
