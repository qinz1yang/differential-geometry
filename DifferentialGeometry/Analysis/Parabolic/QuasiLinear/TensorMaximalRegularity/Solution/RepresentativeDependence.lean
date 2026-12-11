module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.FiniteProduct
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.HeatTraceLift
public import DifferentialGeometry.Analysis.FunctionalAnalysis.ContinuousRepresentative

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open TimeSobolev

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

theorem norm_sub_le_of_continuousOn_duhamel_representatives
    (hT : 0 < T)
    (F G : timeL2 (TensorMaximalRegularity.Existence.HeatTraceLift.HsPi (ι := ι) (g := g) (r := r) (s := s) a) T)
    (W V : ℝ → TensorMaximalRegularity.Existence.HeatTraceLift.HsPi (ι := ι) (g := g) (r := r) (s := s) (a + 1))
    (hW : ContinuousOn W (Icc (0 : ℝ) T))
    (hV : ContinuousOn V (Icc (0 : ℝ) T))
    (hWF : W =ᵐ[timeMeasure T] fun t =>
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith)))
        (maximalRegularityDuhamelVectorField hT 0 F t))
    (hVG : V =ᵐ[timeMeasure T] fun t =>
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith)))
        (maximalRegularityDuhamelVectorField hT 0 G t)) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖W t - V t‖ ≤ Real.sqrt (1 + T) * ‖F - G‖ := by
  let J := ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
    (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith))
  have hsub : maximalRegularityDuhamelVectorField hT 0 F -
      maximalRegularityDuhamelVectorField hT 0 G =
      maximalRegularityDuhamelVectorField hT 0 (F - G) := by
    rw [← maximalRegularityVectorFieldL_eq_duhamel hT F,
      ← maximalRegularityVectorFieldL_eq_duhamel hT G,
      ← maximalRegularityVectorFieldL_eq_duhamel hT (F - G), map_sub]
  have hsubae := Lp.coeFn_sub (maximalRegularityDuhamelVectorField hT 0 F)
    (maximalRegularityDuhamelVectorField hT 0 G)
  rw [hsub] at hsubae
  have hbound := maximalRegularityDuhamelVectorField_Ha1_ae_pointwise_le hT (F - G)
  refine DifferentialGeometry.Analysis.FunctionalAnalysis.norm_sub_le_of_continuousOn_of_ae_eq
    hT hW hV hWF hVG ?_
  filter_upwards [hsubae, hbound] with t hst ht
  simp only [Pi.sub_apply] at hst
  rw [← map_sub, ← hst]
  exact ht

theorem tendstoUniformlyOn_continuousOn_duhamel_representatives
    {P : Type*} {l : Filter P} (hT : 0 < T)
    (F₀ : timeL2 (TensorMaximalRegularity.Existence.HeatTraceLift.HsPi (ι := ι) (g := g) (r := r) (s := s) a) T)
    (F : P → timeL2 (TensorMaximalRegularity.Existence.HeatTraceLift.HsPi (ι := ι) (g := g) (r := r) (s := s) a) T)
    (W₀ : ℝ → TensorMaximalRegularity.Existence.HeatTraceLift.HsPi (ι := ι) (g := g) (r := r) (s := s) (a + 1))
    (W : P → ℝ → TensorMaximalRegularity.Existence.HeatTraceLift.HsPi (ι := ι) (g := g) (r := r) (s := s) (a + 1))
    (hW₀ : ContinuousOn W₀ (Icc (0 : ℝ) T))
    (hW : ∀ p, ContinuousOn (W p) (Icc (0 : ℝ) T))
    (hpin₀ : W₀ =ᵐ[timeMeasure T] fun t =>
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith)))
        (maximalRegularityDuhamelVectorField hT 0 F₀ t))
    (hpin : ∀ p, W p =ᵐ[timeMeasure T] fun t =>
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι => Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion
        (g := g) (r := r) (s := s) (show a + 1 ≤ a + 2 by linarith)))
        (maximalRegularityDuhamelVectorField hT 0 (F p) t))
    (hF : Tendsto F l (𝓝 F₀)) :
    TendstoUniformlyOn W W₀ l (Icc (0 : ℝ) T) := by
  have hnorm : Tendsto (fun p => ‖F p - F₀‖) l (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hF
  have hsmall : Tendsto (fun p => Real.sqrt (1 + T) * ‖F p - F₀‖) l (𝓝 0) := by
    simpa only [mul_zero] using hnorm.const_mul (Real.sqrt (1 + T))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hsmall.eventually (gt_mem_nhds hε)] with p hp
  intro t ht
  have hle := norm_sub_le_of_continuousOn_duhamel_representatives hT
    (F p) F₀ (W p) W₀ (hW p) hW₀ (hpin p) hpin₀ t ht
  rw [dist_comm, dist_eq_norm]
  exact hle.trans_lt hp

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
