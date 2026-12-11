module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.Forcing
public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.SubcriticalSmallTime
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Operator.Basic

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace QuasiLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : Nat}
variable {a T : Real}

def nonautMap (a : Real) {T : Real} (hT : 0 < T)
    (u0 : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (A2 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : Real))
    (A1 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : NNReal) (hC1 : ∀ᵐ t ∂timeMeasure T, ‖A1 t‖ ≤ (C1 : Real)) :
    timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T ->
      timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T :=
  fun force =>
    timeOp A2 hA2 C2 hC2
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
      timeOp A1 hA1 C1 hC1
        (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force)

omit [NeZero (Module.finrank ℝ E)] in
theorem nonautMap_apply (hT : 0 < T)
    (u0 : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (A2 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : Real))
    (A1 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : NNReal) (hC1 : ∀ᵐ t ∂timeMeasure T, ‖A1 t‖ ≤ (C1 : Real))
    (force : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    nonautMap (I := I) (M := M) a hT u0
        A2 hA2 C2 hC2 A1 hA1 C1 hC1 force =
      timeOp A2 hA2 C2 hC2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
        timeOp A1 hA1 C1 hC1
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] in
theorem nonautMap_dist_le
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u0 : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (A2 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : Real))
    (A1 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : NNReal) (hC1 : ∀ᵐ t ∂timeMeasure T, ‖A1 t‖ ≤ (C1 : Real))
    (force force' : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T) :
    dist (nonautMap (I := I) (M := M) a hT u0
        A2 hA2 C2 hC2 A1 hA1 C1 hC1 force)
      (nonautMap (I := I) (M := M) a hT u0
        A2 hA2 C2 hC2 A1 hA1 C1 hC1 force') ≤
      ((C2 : Real) * (1 + T) + (C1 : Real) * (2 * Real.sqrt T)) *
        dist force force' := by
  have hfield2 := maximalRegularityDuhamelSolutionField_dist_le (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT u0 force force'
  have hfield1 := maximalRegularityDuhamelSolutionFieldHa1_dist_le (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 u0 force force'
  have h2 :
      ‖timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) -
          timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force')‖ ≤
        (C2 : Real) * (1 + T) * ‖force - force'‖ := by
    rw [← map_sub]
    calc
      ‖timeOp A2 hA2 C2 hC2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force -
            maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force')‖
          ≤ ‖timeOp A2 hA2 C2 hC2‖ *
              ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force -
                maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force'‖ :=
            (timeOp A2 hA2 C2 hC2).le_opNorm _
      _ ≤ (C2 : Real) *
              ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force -
                maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force'‖ :=
          mul_le_mul_of_nonneg_right (timeOp_norm_le A2 hA2 C2 hC2)
            (norm_nonneg _)
      _ ≤ (C2 : Real) * ((1 + T) * ‖force - force'‖) :=
          mul_le_mul_of_nonneg_left hfield2 C2.coe_nonneg
      _ = (C2 : Real) * (1 + T) * ‖force - force'‖ := by ring
  have h1 :
      ‖timeOp A1 hA1 C1 hC1
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force) -
          timeOp A1 hA1 C1 hC1
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force')‖ ≤
        (C1 : Real) * (2 * Real.sqrt T) * ‖force - force'‖ := by
    rw [← map_sub]
    calc
      ‖timeOp A1 hA1 C1 hC1
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force -
            maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force')‖
          ≤ ‖timeOp A1 hA1 C1 hC1‖ *
              ‖maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force -
                maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force'‖ :=
            (timeOp A1 hA1 C1 hC1).le_opNorm _
      _ ≤ (C1 : Real) *
              ‖maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force -
                maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force'‖ :=
          mul_le_mul_of_nonneg_right (timeOp_norm_le A1 hA1 C1 hC1)
            (norm_nonneg _)
      _ ≤ (C1 : Real) * ((2 * Real.sqrt T) * ‖force - force'‖) :=
          mul_le_mul_of_nonneg_left hfield1 C1.coe_nonneg
      _ = (C1 : Real) * (2 * Real.sqrt T) * ‖force - force'‖ := by ring
  rw [dist_eq_norm, dist_eq_norm]
  unfold nonautMap
  have hsplit :
      (timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
          timeOp A1 hA1 C1 hC1
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force)) -
        (timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force') +
          timeOp A1 hA1 C1 hC1
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force')) =
      (timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) -
          timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force')) +
        (timeOp A1 hA1 C1 hC1
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force) -
          timeOp A1 hA1 C1 hC1
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force')) := by
    abel
  rw [hsplit]
  calc
    ‖(timeOp A2 hA2 C2 hC2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) -
        timeOp A2 hA2 C2 hC2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force')) +
      (timeOp A1 hA1 C1 hC1
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force) -
        timeOp A1 hA1 C1 hC1
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force'))‖
        ≤ ‖timeOp A2 hA2 C2 hC2
            (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) -
            timeOp A2 hA2 C2 hC2
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force')‖ +
          ‖timeOp A1 hA1 C1 hC1
            (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force) -
            timeOp A1 hA1 C1 hC1
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0 force')‖ :=
          norm_add_le _ _
    _ ≤ (C2 : Real) * (1 + T) * ‖force - force'‖ +
          (C1 : Real) * (2 * Real.sqrt T) * ‖force - force'‖ :=
        add_le_add h2 h1
    _ = ((C2 : Real) * (1 + T) + (C1 : Real) * (2 * Real.sqrt T)) *
          ‖force - force'‖ := by ring

omit [NeZero (Module.finrank ℝ E)] in
theorem nonautMap_contract
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u0 : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (A2 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : Real))
    (A1 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : NNReal) (hC1 : ∀ᵐ t ∂timeMeasure T, ‖A1 t‖ ≤ (C1 : Real))
    (hsmall :
      (C2 : Real) * (1 + T) + (C1 : Real) * (2 * Real.sqrt T) < 1) :
    ContractingWith
      (NNReal.mk ((C2 : Real) * (1 + T) + (C1 : Real) * (2 * Real.sqrt T))
        (add_nonneg
          (mul_nonneg C2.coe_nonneg (by linarith [hT.le]))
          (mul_nonneg C1.coe_nonneg (by positivity))))
      (nonautMap (I := I) (M := M) a hT u0
        A2 hA2 C2 hC2 A1 hA1 C1 hC1) := by
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]
    simpa only [NNReal.coe_mk, NNReal.coe_one] using hsmall
  · refine LipschitzWith.of_dist_le_mul (fun force force' => ?_)
    have h := nonautMap_dist_le (I := I) (M := M)
      (h_compact := h_compact) (a := a) hT hT1 u0
      A2 hA2 C2 hC2 A1 hA1 C1 hC1 force force'
    simpa only [NNReal.coe_mk] using h

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_nonautonomous_strong_solution
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u0 : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (A2 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : Real))
    (A1 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : NNReal) (hC1 : ∀ᵐ t ∂timeMeasure T, ‖A1 t‖ ≤ (C1 : Real))
    (hsmall :
      (C2 : Real) * (1 + T) + (C1 : Real) * (2 * Real.sqrt T) < 1) :
    ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) a T)
      (force : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T),
      u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u0 force ∧
        force =
          timeOp A2 hA2 C2 hC2
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
            timeOp A1 hA1 C1 hC1
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0
                force) ∧
        TimeSobolev.timeH1.trace0 _ T u =
            Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show a ≤ a + 2 by linarith) u0 ∧
        TimeSobolev.timeH1.timeDeriv _ T u =
          timeScaleLaplacian (I := I) (M := M) a
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
            (timeOp A2 hA2 C2 hC2
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
              timeOp A1 hA1 C1 hC1
                (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0
                  force)) := by
  have hcontr := nonautMap_contract (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 u0
    A2 hA2 C2 hC2 A1 hA1 C1 hC1 hsmall
  set forceStar := ContractingWith.fixedPoint
    (nonautMap (I := I) (M := M) a hT u0
      A2 hA2 C2 hC2 A1 hA1 C1 hC1) hcontr with hforceStar_def
  have hforceStar_fix :
      nonautMap (I := I) (M := M) a hT u0
          A2 hA2 C2 hC2 A1 hA1 C1 hC1 forceStar = forceStar :=
    ContractingWith.fixedPoint_isFixedPt hcontr
  have hforceStar_eq : forceStar =
      timeOp A2 hA2 C2 hC2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 forceStar) +
        timeOp A1 hA1 C1 hC1
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0
            forceStar) := by
    rw [← nonautMap_apply (I := I) (M := M) (a := a) hT u0
      A2 hA2 C2 hC2 A1 hA1 C1 hC1 forceStar, hforceStar_fix]
  refine ⟨maximalRegularityDuhamelMap (I := I) (M := M) a hT u0 forceStar,
    forceStar, rfl, hforceStar_eq, ?_, ?_⟩
  · exact maximalRegularityDuhamelMap_trace0 (I := I) (M := M) (a := a) (T := T)
      hT u0 forceStar
  · rw [maximalRegularityDuhamelMap_timeDeriv_eq (I := I) (M := M)
      (h_compact := h_compact) (a := a) (T := T) hT u0 forceStar]
    exact congrArg₂ (fun x y => x + y) rfl hforceStar_eq

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_nonautonomous_forced_solution
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u0 : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (A2 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : NNReal) (hC2 : ∀ᵐ t ∂timeMeasure T, ‖A2 t‖ ≤ (C2 : Real))
    (A1 : Real → Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 1) →L[Real]
      Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a)
    (hA1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : NNReal) (hC1 : ∀ᵐ t ∂timeMeasure T, ‖A1 t‖ ≤ (C1 : Real))
    (f0 : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T)
    (hsmall :
      (C2 : Real) * (1 + T) + (C1 : Real) * (2 * Real.sqrt T) < 1) :
    ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) a T)
      (force : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T),
      u = maximalRegularityDuhamelMap (I := I) (M := M) a hT u0 force ∧
        force =
          timeOp A2 hA2 C2 hC2
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
            timeOp A1 hA1 C1 hC1
              (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0
                force) +
            f0 ∧
        TimeSobolev.timeH1.trace0 _ T u =
            Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
              (show a ≤ a + 2 by linarith) u0 ∧
        TimeSobolev.timeH1.timeDeriv _ T u =
          timeScaleLaplacian (I := I) (M := M) a
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
            (timeOp A2 hA2 C2 hC2
                (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 force) +
              timeOp A1 hA1 C1 hC1
                (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0
                  force) +
              f0) := by
  let K : NNReal :=
    ⟨(C2 : Real) * (1 + T) + (C1 : Real) * (2 * Real.sqrt T),
      add_nonneg
        (mul_nonneg C2.coe_nonneg (by linarith [hT.le]))
        (mul_nonneg C1.coe_nonneg (by positivity))⟩
  let F : timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T →
      timeL2 (Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a) T :=
    fun force =>
      nonautMap (I := I) (M := M) a hT u0
          A2 hA2 C2 hC2 A1 hA1 C1 hC1 force + f0
  have hbase := nonautMap_contract (I := I) (M := M)
    (h_compact := h_compact) (a := a) hT hT1 u0
    A2 hA2 C2 hC2 A1 hA1 C1 hC1 hsmall
  have hcontr : ContractingWith K F := by
    refine ⟨hbase.1, ?_⟩
    refine LipschitzWith.of_dist_le_mul (fun force force' => ?_)
    change dist
      (nonautMap (I := I) (M := M) a hT u0
          A2 hA2 C2 hC2 A1 hA1 C1 hC1 force + f0)
      (nonautMap (I := I) (M := M) a hT u0
          A2 hA2 C2 hC2 A1 hA1 C1 hC1 force' + f0) ≤
        (K : Real) * dist force force'
    rw [dist_add_right]
    exact hbase.2.dist_le_mul force force'
  set forceStar := ContractingWith.fixedPoint F hcontr with hforceStar_def
  have hforceStar_fix : F forceStar = forceStar :=
    ContractingWith.fixedPoint_isFixedPt hcontr
  have hforceStar_eq : forceStar =
      timeOp A2 hA2 C2 hC2
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u0 forceStar) +
        timeOp A1 hA1 C1 hC1
          (maximalRegularityDuhamelSolutionFieldHa1 (I := I) (M := M) a hT u0
            forceStar) +
        f0 := by
    simpa only [F, nonautMap] using hforceStar_fix.symm
  refine ⟨maximalRegularityDuhamelMap (I := I) (M := M) a hT u0 forceStar,
    forceStar, rfl, hforceStar_eq, ?_, ?_⟩
  · exact maximalRegularityDuhamelMap_trace0 (I := I) (M := M) (a := a) (T := T)
      hT u0 forceStar
  · rw [maximalRegularityDuhamelMap_timeDeriv_eq (I := I) (M := M)
      (h_compact := h_compact) (a := a) (T := T) hT u0 forceStar]
    exact congrArg₂ (fun x y => x + y) rfl hforceStar_eq

end QuasiLinear
end Parabolic
end Analysis
end DifferentialGeometry

end


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace NNReal

namespace DifferentialGeometry.Analysis.Parabolic.QuasiLinear

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : SmoothRiemannianMetric I M} {r s : ℕ}
variable {a T : ℝ}
abbrev Ha (a : ℝ) := Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s a
noncomputable def massForce
    (B : ℝ → Ha (I := I) (M := M) (g := g) (r := r) (s := s) a →L[ℝ]
      Ha (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (C : ℝ))
    (f : timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T) :
    timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T :=
  f + timeOp B hB C hC
    (timeH1.timeDeriv
      (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T u)

noncomputable def massDuhamel
    (hT : 0 < T)
    (B : ℝ → Ha (I := I) (M := M) (g := g) (r := r) (s := s) a →L[ℝ]
      Ha (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (C : ℝ))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T) :
    MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T :=
  maximalRegularityDuhamelMap (I := I) (M := M) a hT u₀
    (massForce B hB C hC f u)

omit [NeZero (Module.finrank ℝ E)] in
theorem massForce_sub
    (B : ℝ → Ha (I := I) (M := M) (g := g) (r := r) (s := s) a →L[ℝ]
      Ha (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (C : ℝ))
    (f : timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T)
    (u v : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T) :
    massForce B hB C hC f u - massForce B hB C hC f v =
      timeOp B hB C hC
        (timeH1.timeDeriv
          (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T (u - v)) := by
  simp only [massForce, map_sub]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem massForce_bound
    (B : ℝ → Ha (I := I) (M := M) (g := g) (r := r) (s := s) a →L[ℝ]
      Ha (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (C : ℝ))
    (f : timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T)
    (u v : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T) :
    ‖massForce B hB C hC f u - massForce B hB C hC f v‖ ≤
      (C : ℝ) * ‖u - v‖ := by
  rw [massForce_sub]
  calc
    ‖timeOp B hB C hC
        (timeH1.timeDeriv
          (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T (u - v))‖
        ≤ ‖timeOp B hB C hC‖ *
            ‖timeH1.timeDeriv
              (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T (u - v)‖ :=
      (timeOp B hB C hC).le_opNorm _
    _ ≤ (C : ℝ) *
          ‖timeH1.timeDeriv
            (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T (u - v)‖ :=
      mul_le_mul_of_nonneg_right (timeOp_norm_le B hB C hC) (norm_nonneg _)
    _ ≤ (C : ℝ) * ‖u - v‖ :=
      mul_le_mul_of_nonneg_left
        (timeH1.norm_deriv_le (u - v)) C.coe_nonneg

omit [NeZero (Module.finrank ℝ E)] in
theorem massDuhamel_diff
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (B : ℝ → Ha (I := I) (M := M) (g := g) (r := r) (s := s) a →L[ℝ]
      Ha (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (C : ℝ))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T)
    (u v : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T) :
    ‖massDuhamel hT B hB C hC u₀ f u -
        massDuhamel hT B hB C hC u₀ f v‖ ≤
      (2 * (C : ℝ)) * ‖u - v‖ := by
  calc
    ‖massDuhamel hT B hB C hC u₀ f u -
        massDuhamel hT B hB C hC u₀ f v‖
        ≤ 2 * ‖massForce B hB C hC f u - massForce B hB C hC f v‖ :=
      maximalRegularityDuhamelMap_dist_le (I := I) (M := M)
        (h_compact := h_compact) (a := a) hT u₀ _ _
    _ ≤ 2 * ((C : ℝ) * ‖u - v‖) :=
      mul_le_mul_of_nonneg_left (massForce_bound B hB C hC f u v) zero_le_two
    _ = (2 * (C : ℝ)) * ‖u - v‖ := by rw [mul_assoc]

omit [NeZero (Module.finrank ℝ E)] in
theorem massDuhamel_contract
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (B : ℝ → Ha (I := I) (M := M) (g := g) (r := r) (s := s) a →L[ℝ]
      Ha (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (C : ℝ))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T)
    (hsmall : 2 * (C : ℝ) < 1) :
    ContractingWith (2 * C)
      (massDuhamel hT B hB C hC u₀ f) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
  · rw [← NNReal.coe_lt_coe]
    simpa using hsmall
  · intro u v
    simpa only [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat] using
      massDuhamel_diff h_compact hT B hB C hC u₀ f u v

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_unique_massDuhamel_fixedPoint
    (h_compact : IsCompactOperator (tensorResolventL2
      (I := I) (M := M) g r s))
    (hT : 0 < T)
    (B : ℝ → Ha (I := I) (M := M) (g := g) (r := r) (s := s) a →L[ℝ]
      Ha (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (C : ℝ))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T)
    (hsmall : 2 * (C : ℝ) < 1) :
    ∃! u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T,
      massDuhamel hT B hB C hC u₀ f u = u := by
  let Φ := massDuhamel hT B hB C hC u₀ f
  have hcontr : ContractingWith (2 * C) Φ :=
    massDuhamel_contract h_compact hT B hB C hC u₀ f hsmall
  let uStar := ContractingWith.fixedPoint Φ hcontr
  refine ⟨uStar, ContractingWith.fixedPoint_isFixedPt hcontr, ?_⟩
  intro v hv
  exact ContractingWith.fixedPoint_unique hcontr hv

omit [NeZero (Module.finrank ℝ E)] in
theorem massDuhamel_trace
    (hT : 0 < T)
    (B : ℝ → Ha (I := I) (M := M) (g := g) (r := r) (s := s) a →L[ℝ]
      Ha (I := I) (M := M) (g := g) (r := r) (s := s) a)
    (hB : AEStronglyMeasurable B (timeMeasure T))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ (C : ℝ))
    (u₀ : Spectral.Tensor.SobolevScale.TensorHs (I := I) (M := M) g r s (a + 2))
    (f : timeL2 (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g) (r := r) (s := s) a T)
    (hu : massDuhamel hT B hB C hC u₀ f u = u) :
    timeH1.trace0
        (Ha (I := I) (M := M) (g := g) (r := r) (s := s) a) T u =
      Spectral.Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g) (r := r) (s := s)
        (show a ≤ a + 2 by linarith) u₀ := by
  rw [← hu]
  exact maximalRegularityDuhamelMap_trace0 (I := I) (M := M)
    (a := a) hT u₀ (massForce B hB C hC f u)

end DifferentialGeometry.Analysis.Parabolic.QuasiLinear

end
