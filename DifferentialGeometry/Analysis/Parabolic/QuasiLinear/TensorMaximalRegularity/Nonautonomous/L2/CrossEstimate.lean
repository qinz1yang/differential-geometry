module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Interpolation.TimeL2Limit
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Space
public import DifferentialGeometry.Analysis.Integration.Bochner.AffineOperator

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Spectral

theorem memLp_clm_affine
    {T : ℝ} {X Y Z : Type*}
    [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (u : timeL2 X T) (A : ℝ → Y →L[ℝ] Z)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    {L Z₀ : ℝ} (hL : 0 ≤ L) (hZ₀ : 0 ≤ Z₀)
    (hbound : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ Z₀ + L * ‖u t‖) :
    ∃ hmem : MemLp A 2 (timeMeasure T),
      ‖hmem.toLp A‖ ≤ L * ‖u‖ + Real.sqrt T * Z₀ := by
  obtain ⟨hmem, hboundA⟩ :=
    MeasureTheory.memLp_clm_of_affine_norm_le u A hA hL hZ₀ hbound
  refine ⟨hmem, ?_⟩
  rcases le_or_gt 0 T with hT | hT
  · simpa only [TimeSobolev.timeMeasure_real_univ hT] using hboundA
  · have hTzero : Real.sqrt T = 0 := Real.sqrt_eq_zero'.2 hT.le
    have hμzero : timeMeasure T = 0 := TimeSobolev.timeMeasure_eq_zero_of_nonpos hT.le
    have hμreal : (timeMeasure T).real Set.univ = 0 := by simp [hμzero]
    have htarget : L * ‖u‖ + Real.sqrt T * Z₀ = L * ‖u‖ := by
      rw [hTzero, zero_mul, add_zero]
    have hrhs : L * ‖u‖ + Real.sqrt ((timeMeasure T).real Set.univ) * Z₀ = L * ‖u‖ := by
      rw [hμreal, Real.sqrt_zero, zero_mul, add_zero]
    rw [htarget]
    simpa [hrhs] using hboundA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem duhamel_incl
    {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (hcompact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (u₀ : TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (TensorHs (I := I) (M := M) g r s a) T) :
    timeL2Inclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a + 1 ≤ a + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          a hT u₀ f) =
      maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M)
        a hT u₀ f := by
  refine timeModeCoeff_injective (I := I) (M := M) hcompact (fun i => ?_)
  rw [timeModeCoeff_timeL2Inclusion (I := I) (M := M),
    maximalRegularityDuhamelSolutionField, maximalRegularityDuhamelSolutionFieldHa1,
    timeModeCoeff_add (I := I) (M := M),
    timeModeCoeff_add (I := I) (M := M),
    maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M)
      (a := a) (T := T) hT.le u₀ i,
    maximalRegularityHomogeneousSolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (a := a) (T := T) hT.le u₀ i,
    maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M)
      (h_compact := hcompact) (a := a) hT.le f i,
    maximalRegularitySolutionFieldHa1_timeModeCoeff (I := I) (M := M)
      (h_compact := hcompact) (a := a) hT hT1 f i]

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end
