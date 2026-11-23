module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Interpolation.TimeL2Limit
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.Space

@[expose] public section

section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {X Y Z : Type*} [NormedAddCommGroup X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem memLp_clm_of_affine_norm_le
    (u : Lp X 2 μ) (A : α → Y →L[ℝ] Z) (hA : AEStronglyMeasurable A μ)
    {L Z0 : ℝ} (hL : 0 ≤ L) (hZ0 : 0 ≤ Z0)
    (hbound : ∀ᵐ t ∂μ, ‖A t‖ ≤ Z0 + L * ‖u t‖) :
    ∃ h : MemLp A 2 μ,
      ‖h.toLp A‖ ≤ L * ‖u‖ + Real.sqrt (μ.real Set.univ) * Z0 := by
  let U : α → ℝ := fun t => ‖(u : α → X) t‖
  let C : α → ℝ := fun _ => Z0
  have hU : MemLp U 2 μ := by
    simpa only [U] using (Lp.memLp u).norm
  have hC : MemLp C 2 μ := by
    simpa only [C] using (memLp_const (μ := μ) Z0)
  have hCU : MemLp (C + L • U) 2 μ :=
    hC.add (hU.const_smul L)
  have hmajor : ∀ᵐ t ∂μ, ‖A t‖ ≤ ‖(C + L • U) t‖ := by
    filter_upwards [hbound] with t ht
    have hnonneg : 0 ≤ Z0 + L * ‖u t‖ :=
      add_nonneg hZ0 (mul_nonneg hL (norm_nonneg _))
    simpa only [C, U, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_of_nonneg hnonneg] using ht
  let hmem : MemLp A 2 μ := hCU.mono hA hmajor
  refine ⟨hmem, ?_⟩
  have hdom :
      ∀ᵐ t ∂μ, ‖(hmem.toLp A) t‖ ≤ ‖(hCU.toLp (C + L • U)) t‖ := by
    filter_upwards [hmem.coeFn_toLp, hCU.coeFn_toLp, hmajor] with t hAt hCUt ht
    simpa only [hAt, hCUt] using ht
  have hCnorm : ‖hC.toLp C‖ ≤ Real.sqrt (μ.real Set.univ) * Z0 := by
    change ‖Lp.const 2 μ Z0‖ ≤ Real.sqrt (μ.real Set.univ) * Z0
    rw [Real.sqrt_eq_rpow, mul_comm]
    have h := Lp.norm_const_le (p := 2) (μ := μ) (c := Z0)
    simpa only [Real.norm_eq_abs, abs_of_nonneg hZ0,
      show (1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) by norm_num] using h
  have hUnorm : ‖hU.toLp U‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    simpa only [U] using congrArg ENNReal.toReal
      (eLpNorm_norm (p := (2 : ℝ≥0∞)) (μ := μ)
        (u : α → X) (Lp.aestronglyMeasurable u))
  calc
    ‖hmem.toLp A‖ ≤ ‖hCU.toLp (C + L • U)‖ :=
      Lp.norm_le_norm_of_ae_le hdom
    _ = ‖hC.toLp C + L • hU.toLp U‖ := by
      rw [hC.toLp_add (hU.const_smul L), hU.toLp_const_smul]
    _ ≤ ‖hC.toLp C‖ + L * ‖hU.toLp U‖ := by
      calc
        ‖hC.toLp C + L • hU.toLp U‖ ≤ ‖hC.toLp C‖ + ‖L • hU.toLp U‖ :=
          norm_add_le _ _
        _ = ‖hC.toLp C‖ + L * ‖hU.toLp U‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL]
    _ ≤ Real.sqrt (μ.real Set.univ) * Z0 + L * ‖u‖ := by
      exact add_le_add hCnorm (mul_le_mul_of_nonneg_left (le_of_eq hUnorm) hL)
    _ = L * ‖u‖ + Real.sqrt (μ.real Set.univ) * Z0 := by ring

end MeasureTheory

end

end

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
