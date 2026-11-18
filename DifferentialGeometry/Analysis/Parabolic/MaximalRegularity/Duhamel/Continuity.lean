module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Duhamel.FiniteProduct
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Existence.AddCircleShiftedCoefficients

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

theorem tendsto_maximalRegularityDuhamelVectorField
    {X : Type*} {n : ℕ} {l : Filter X}
    (g₀ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {T : ℝ} (hT : 0 < T) (x₀ : X)
    (gforce : X → timeL2 (CircleHsPi g₀ (Fin n) ((1 : ℕ) : ℝ)) T)
    (hforce : Tendsto gforce l (𝓝 (gforce x₀))) :
    Tendsto (fun x => maximalRegularityDuhamelVectorField hT 0 (gforce x)) l
      (𝓝 (maximalRegularityDuhamelVectorField hT 0 (gforce x₀))) := by
  simpa only [Function.comp_def, maximalRegularityVectorFieldL_eq_duhamel hT] using
    ((maximalRegularityVectorFieldL (ι := Fin n) (g := g₀) (r := 0) (s := 0)
      ((1 : ℕ) : ℝ) hT.le).continuous.tendsto (gforce x₀)).comp hforce

end DifferentialGeometry.Analysis.Parabolic
