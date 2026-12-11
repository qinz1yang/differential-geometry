module

public import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.FixedPoint.PartialForcing
public import DifferentialGeometry.Analysis.FunctionalAnalysis.FixedPoint.ProjectionStability
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Projection.TimeL2EigenProjection
public import DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.Invariance
import all Mathlib.Analysis.Normed.Group.Real

@[expose] public section

section EigenProjectionDuhamelBody

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : SmoothRiemannianMetric I M)

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem spatialProj_coeff (σ : ℝ) (N : ℕ)
    (W : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    (spatialEigenProj (I := I) (M := M) g σ N W).coeff i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then W.coeff i else 0 := by
  rw [spatialEigenProj_apply, finiteEigenComboHs_coeff]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem spatialProj_idem (σ : ℝ) (N : ℕ)
    (W : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) :
    spatialEigenProj (I := I) (M := M) g σ N
        (spatialEigenProj (I := I) (M := M) g σ N W) =
      spatialEigenProj (I := I) (M := M) g σ N W := by
  classical
  rw [spatialEigenProj_eq_finsetProjection]
  have h := HilbertBasis.finsetProjection_idempotent
    (Tensor.SobolevScale.Embedding.Inclusion.tensorHsHilbertBasis (I := I) (M := M) (g := g) (r := 0) (s := 2) σ)
    (eigenIdxFinset (I := I) (M := M) g N)
  simpa only [ContinuousLinearMap.comp_apply] using congrArg (fun T => T W) h

omit [BoundarylessManifold I M] in
theorem spatialProj_lip (σ : ℝ) (N : ℕ) :
    LipschitzWith 1 (spatialEigenProj (I := I) (M := M) g σ N) := by
  refine LipschitzWith.of_dist_le_mul (fun W W' => ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub]
  exact norm_spatialEigenProj_apply_le (I := I) (M := M) g σ N (W - W')

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem timeProj_modeCoeff (σ T : ℝ) (N : ℕ)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 σ) T)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    timeModeCoeff (I := I) (M := M)
        (timeL2EigenProj (I := I) (M := M) g σ T N f) i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then
        timeModeCoeff (I := I) (M := M) f i else 0 := by
  classical
  have hL := timeModeCoeff_coeFn (I := I) (M := M)
    (timeL2EigenProj (I := I) (M := M) g σ T N f) i
  have hP : ⇑(timeL2EigenProj (I := I) (M := M) g σ T N f) =ᵐ[timeMeasure T]
      fun t => spatialEigenProj (I := I) (M := M) g σ N (f t) :=
    ContinuousLinearMap.coeFn_compLpL _ f
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hL, hP, timeModeCoeff_coeFn (I := I) (M := M) f i]
      with t h1 h2 h3
    rw [h1, h2, spatialProj_coeff, ite_eq_left hi, h3]
  · rw [ite_eq_right hi]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hL, hP, MeasureTheory.Lp.coeFn_zero ℝ 2 (timeMeasure T)]
      with t h1 h2 h3
    rw [h1, h2, spatialProj_coeff, ite_eq_right hi, h3, Pi.zero_apply]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem proj_solutionModeCoeff {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    solutionModeCoeff (I := I) (M := M) (a := a) hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then
        solutionModeCoeff (I := I) (M := M) (a := a) hT f i else 0 := by
  classical
  rw [solutionModeCoeff, timeProj_modeCoeff]
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi, ite_eq_left hi, solutionModeCoeff]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem proj_derivModeCoeff {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    derivModeCoeff (I := I) (M := M) (a := a) hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then
        derivModeCoeff (I := I) (M := M) (a := a) hT f i else 0 := by
  classical
  rw [derivModeCoeff, timeProj_modeCoeff]
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi, ite_eq_left hi, derivModeCoeff]
  · rw [ite_eq_right hi, ite_eq_right hi, map_zero]

open scoped Classical in
omit [BoundarylessManifold I M] in
theorem proj_homModeCoeff {a T : ℝ} (N : ℕ)
    (u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2) :
    homModeCoeff (I := I) (M := M) (a := a) (T := T)
        (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀) i =
      if i ∈ eigenIdxFinset (I := I) (M := M) g N then
        homModeCoeff (I := I) (M := M) (a := a) (T := T) u₀ i else 0 := by
  classical
  have hL := homModeCoeff_coeFn (I := I) (M := M) (a := a) (T := T)
    (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀) i
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hL, homModeCoeff_coeFn (I := I) (M := M) (a := a) (T := T) u₀ i]
      with t h1 h2
    rw [h1, h2, spatialProj_coeff, ite_eq_left hi]
  · rw [ite_eq_right hi]
    refine MeasureTheory.Lp.ext ?_
    filter_upwards [hL, MeasureTheory.Lp.coeFn_zero ℝ 2 (timeMeasure T)]
      with t h1 h2
    rw [h1, h2, spatialProj_coeff, ite_eq_right hi, mul_zero, Pi.zero_apply]

omit [BoundarylessManifold I M] in
theorem proj_solutionField_comm {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) =
      timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularitySolutionField (I := I) (M := M) a hT f) := by
  classical
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact (timeL2EigenProj (I := I) (M := M) g a T N f) i,
    proj_solutionModeCoeff (I := I) (M := M) g hT N f i,
    timeProj_modeCoeff (I := I) (M := M) g (a + 2) T N
      (maximalRegularitySolutionField (I := I) (M := M) a hT f) i,
    maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact f i]

omit [BoundarylessManifold I M] in
theorem proj_derivField_comm {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    maximalRegularityDerivField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) =
      timeL2EigenProj (I := I) (M := M) g a T N
        (maximalRegularityDerivField (I := I) (M := M) a hT f) := by
  classical
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [maximalRegularityDerivField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact (timeL2EigenProj (I := I) (M := M) g a T N f) i,
    proj_derivModeCoeff (I := I) (M := M) g hT N f i,
    timeProj_modeCoeff (I := I) (M := M) g a T N
      (maximalRegularityDerivField (I := I) (M := M) a hT f) i,
    maximalRegularityDerivField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact f i]

omit [BoundarylessManifold I M] in
theorem proj_homField_comm {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2)) :
    maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T
        (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀) =
      timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) := by
  classical
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a) (T := T)
      hT (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀) i,
    proj_homModeCoeff (I := I) (M := M) g N u₀ i,
    timeProj_modeCoeff (I := I) (M := M) g (a + 2) T N
      (maximalRegularityHomogeneousSolutionField (I := I) (M := M) a T u₀) i,
    maximalRegularityHomogeneousSolutionField_timeModeCoeff (I := I) (M := M) (a := a) (T := T)
      hT u₀ i]

omit [BoundarylessManifold I M] in
theorem proj_duhamel_comm {a T : ℝ} (hT : 0 < T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (u₀ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (spatialEigenProj (I := I) (M := M) g (a + 2) N u₀)
        (timeL2EigenProj (I := I) (M := M) g a T N f) =
      timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT u₀ f) := by
  rw [maximalRegularityDuhamelSolutionField, maximalRegularityDuhamelSolutionField, map_add,
    proj_homField_comm (I := I) (M := M) g hT.le N h_compact u₀,
    proj_solutionField_comm (I := I) (M := M) g hT.le N h_compact f]

omit [BoundarylessManifold I M] in
theorem projDuhamel_zero {a T : ℝ} (hT : 0 < T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2))
        (timeL2EigenProj (I := I) (M := M) g a T N f) =
      timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) a hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2)) f) := by
  have h := proj_duhamel_comm (I := I) (M := M) g hT N h_compact
    (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 (a + 2)) f
  rwa [map_zero] at h

omit [BoundarylessManifold I M] in
theorem proj_maximalRegularityOp_deriv {a T : ℝ} (hT : 0 < T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    timeH1.timeDeriv _ T
        (maximalRegularityOp (I := I) (M := M) a hT
          (timeL2EigenProj (I := I) (M := M) g a T N f)) =
      timeL2EigenProj (I := I) (M := M) g a T N
        (timeH1.timeDeriv _ T
          (maximalRegularityOp (I := I) (M := M) a hT f)) := by
  rw [maximalRegularityOp_timeDeriv, maximalRegularityOp_timeDeriv,
    proj_derivField_comm (I := I) (M := M) g hT.le N h_compact f]

omit [BoundarylessManifold I M] in
theorem projSolution_mode_zero {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T)
    {i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g 0 2}
    (hi : i ∉ eigenIdxFinset (I := I) (M := M) g N) :
    timeModeCoeff (I := I) (M := M)
      (maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f)) i = 0 := by
  rw [maximalRegularitySolutionField_timeModeCoeff (I := I) (M := M) (a := a) hT
      h_compact (timeL2EigenProj (I := I) (M := M) g a T N f) i,
    proj_solutionModeCoeff (I := I) (M := M) g hT N f i, ite_eq_right hi]

omit [BoundarylessManifold I M] in
theorem projSolution_fixed {a T : ℝ} (hT : 0 ≤ T) (N : ℕ)
    (h_compact : IsCompactOperator (tensorResolventL2 (I := I) (M := M) g 0 2))
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 2 a) T) :
    timeL2EigenProj (I := I) (M := M) g (a + 2) T N
        (maximalRegularitySolutionField (I := I) (M := M) a hT
          (timeL2EigenProj (I := I) (M := M) g a T N f)) =
      maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f) := by
  classical
  refine timeModeCoeff_injective (I := I) (M := M) h_compact (fun i => ?_)
  rw [timeProj_modeCoeff (I := I) (M := M) g (a + 2) T N
      (maximalRegularitySolutionField (I := I) (M := M) a hT
        (timeL2EigenProj (I := I) (M := M) g a T N f)) i]
  by_cases hi : i ∈ eigenIdxFinset (I := I) (M := M) g N
  · rw [ite_eq_left hi]
  · rw [ite_eq_right hi,
      projSolution_mode_zero (I := I) (M := M) g hT N h_compact f hi]

end DifferentialGeometry.Analysis.Spectral

end

end EigenProjectionDuhamelBody

noncomputable section

open DifferentialGeometry.Analysis.Spectral
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

def projNfun (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (N : ℕ)
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) :
    lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ) :=
  fun u => spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N (Nfun u)

omit [BoundarylessManifold I M] in
theorem projN_lip (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (N : ℕ)
    {L : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun) :
    LipschitzWith L (projNfun (I := I) (M := M) g₀ a N Nfun) := by
  change LipschitzWith L
    ((spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N) ∘ Nfun)
  simpa only [one_mul] using
    (spatialProj_lip (I := I) (M := M) g₀ (a : ℝ) N).comp hLip

omit [BoundarylessManifold I M] in
theorem projN_zero (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R D : ℝ}
    (hR : 0 ≤ R) (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hzero : ‖Nfun ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ a hR⟩‖ ≤ D) :
    ‖projNfun (I := I) (M := M) g₀ a N Nfun
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ a hR⟩‖ ≤ D :=
  le_trans (norm_spatialEigenProj_apply_le (I := I) (M := M) g₀ (a : ℝ) N _)
    hzero

omit [BoundarylessManifold I M] in
theorem projN_single (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (N : ℕ)
    {C₁ C₂ : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖) :
    ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖projNfun (I := I) (M := M) g₀ a N Nfun u -
          projNfun (I := I) (M := M) g₀ a N Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖ := by
  intro u u'
  calc ‖projNfun (I := I) (M := M) g₀ a N Nfun u -
        projNfun (I := I) (M := M) g₀ a N Nfun u'‖
      = ‖spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N (Nfun u - Nfun u')‖ := by
        simp only [projNfun, map_sub]
    _ ≤ ‖Nfun u - Nfun u'‖ :=
        norm_spatialEigenProj_apply_le (I := I) (M := M) g₀ (a : ℝ) N _
    _ ≤ _ := hsingle u u'

omit [BoundarylessManifold I M] in
theorem exists_projected_partial_solution
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {L : ℝ≥0}
    (Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ))
    (hLip : LipschitzWith L Nfun)
    (C₁ C₂ : ℝ≥0) (D : ℝ) (hD : 0 ≤ D)
    (hzero : ‖Nfun ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ a hR.le⟩‖ ≤ D)
    (hsmall : (C₁ : ℝ) * R ≤ 1 / 8)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖) :
    ∃ T₀ : ℝ,
      T₀ = min 1 (min (1 / (64 * ((C₂ : ℝ) + 1) ^ 2))
        (((R / 4) / (2 * (D + 1))) ^ 2)) ∧
      0 < T₀ ∧ ∀ {T : ℝ} (hT : 0 < T) (_hTT₀ : T ≤ T₀),
      ∃ (u : MaximalRegularitySolutionSpace (I := I) (M := M) (a : ℝ) T)
        (gforce : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T),
        let field := maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce
        u = maximalRegularityDuhamelMap (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce ∧
          (∀ᵐ t ∂(timeMeasure T),
            field t ∈ lowerState (I := I) (M := M) g₀ a R) ∧
          gforce =ᵐ[timeMeasure T]
            (fun t => projNfun (I := I) (M := M) g₀ a N Nfun (aeSetLift
              (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le) field t)) ∧
          timeH1.trace0 _ T u = 0 ∧
          timeH1.timeDeriv _ T u =
            timeScaleLaplacian (I := I) (M := M) (a : ℝ) field + gforce ∧
          ‖gforce‖ ≤ R / 4 :=
  partial_solution_const (I := I) (M := M) g₀ a hR
    (projNfun (I := I) (M := M) g₀ a N Nfun)
    (projN_lip (I := I) (M := M) g₀ a N hLip) C₁ C₂ D hD
    (projN_zero (I := I) (M := M) g₀ a hR.le N hzero) hsmall
    (projN_single (I := I) (M := M) g₀ a N hsingle)

omit [BoundarylessManifold I M] in
theorem projN_nemytskii (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ}
    (hR : 0 ≤ R) (N : ℕ) {L : ℝ≥0} {T : ℝ}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun)
    (f : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) T)
    (hf : ∀ᵐ t ∂(timeMeasure T), f t ∈ lowerState (I := I) (M := M) g₀ a R) :
    nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR)
        (projN_lip (I := I) (M := M) g₀ a N hLip) f hf =
      timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N
        (nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip f hf) := by
  refine MeasureTheory.Lp.ext ?_
  have hL := nemytskiiOn_coeFn (zero_mem_lowerState (I := I) (M := M) g₀ a hR)
    (projN_lip (I := I) (M := M) g₀ a N hLip) f hf
  have hN := nemytskiiOn_coeFn (zero_mem_lowerState (I := I) (M := M) g₀ a hR)
    hLip f hf
  have hP : ⇑(timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N
        (nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip f hf))
      =ᵐ[timeMeasure T] fun t => spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N
        ((nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR)
          hLip f hf) t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [hL, hP, hN] with t h1 h2 h3
  rw [h1, h2, h3, projNfun]

private lemma lamHalf {C₁ C₂ : ℝ≥0} {R T : ℝ} (hR : 0 ≤ R)
    (hsmall : (C₁ : ℝ) * R ≤ 1 / 8) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((C₂ : ℝ) + 1) ^ 2)) :
    (C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T) ≤ 1 / 2 := by
  have harm1 : (C₁ : ℝ) * R * (1 + T) ≤ 1 / 4 := by
    have hCRnn : 0 ≤ (C₁ : ℝ) * R := mul_nonneg C₁.coe_nonneg hR
    calc
      (C₁ : ℝ) * R * (1 + T) ≤ (C₁ : ℝ) * R * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hCRnn
      _ ≤ (1 / 8 : ℝ) * 2 := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = 1 / 4 := by norm_num
  have hsqrtT : Real.sqrt T ≤ 1 / (8 * ((C₂ : ℝ) + 1)) := by
    rw [show (1 : ℝ) / (8 * ((C₂ : ℝ) + 1)) =
      Real.sqrt ((1 / (8 * ((C₂ : ℝ) + 1))) ^ 2) from
        (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (le_trans hTlo ?_)
    rw [div_pow, one_pow, mul_pow]
    norm_num
  have harm2 : (C₂ : ℝ) * (2 * Real.sqrt T) ≤ 1 / 4 := by
    calc
      (C₂ : ℝ) * (2 * Real.sqrt T) = 2 * (C₂ : ℝ) * Real.sqrt T := by ring
      _ ≤ 2 * (C₂ : ℝ) * (1 / (8 * ((C₂ : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsqrtT (by positivity)
      _ = (C₂ : ℝ) / ((C₂ : ℝ) + 1) * (1 / 4) := by field_simp; ring
      _ ≤ 1 / 4 := by
        have hfrac : (C₂ : ℝ) / ((C₂ : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [C₂.coe_nonneg]
        nlinarith only [hfrac,
          div_nonneg C₂.coe_nonneg (by positivity : (0 : ℝ) ≤ (C₂ : ℝ) + 1)]
  linarith

omit [BoundarylessManifold I M] in
theorem forceMap_dist_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {L C₁ C₂ : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (F F' : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hF : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F t ∈
        lowerState (I := I) (M := M) g₀ a R)
    (hF' : ∀ᵐ t ∂(timeMeasure T),
      maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F' t ∈
        lowerState (I := I) (M := M) g₀ a R) :
    ‖nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F) hF -
        nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F') hF'‖ ≤
      ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) * ‖F - F'‖ := by
  have h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  have hfield_dist :
      ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F -
          maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F'‖ ≤
        (1 + T) * ‖F - F'‖ :=
    maximalRegularityDuhamelSolutionField_dist_le (I := I) (M := M) (h_compact := h_compact)
      (a := (a : ℝ)) hT
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F F'
  have hincl_dist :
      ‖timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
          (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
              (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F -
            maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
              (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F')‖ ≤
        2 * Real.sqrt T * ‖F - F'‖ := by
    rw [map_sub,
      timeL2Inclusion_maximalRegularityDuhamelSolutionField (I := I) (M := M) hT
        hT1
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F,
      timeL2Inclusion_maximalRegularityDuhamelSolutionField (I := I) (M := M) hT hT1
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F']
    exact maximalRegularityDuhamelSolutionFieldHa1_dist_le (I := I) (M := M)
      (h_compact := h_compact) (a := (a : ℝ)) hT hT1
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F F'
  calc
    ‖nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F) hF -
        nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F') hF'‖ ≤
        (C₁ : ℝ) * R *
            ‖maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
                (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F -
              maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
                (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F'‖ +
          (C₂ : ℝ) *
            ‖timeL2Inclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith)
              (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
                  (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F -
                maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
                  (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) F')‖ :=
      nemytskiiOn_mixed (I := I) (M := M) g₀ a hR hLip hsingle _ _ hF hF'
    _ ≤ (C₁ : ℝ) * R * ((1 + T) * ‖F - F'‖) +
          (C₂ : ℝ) * (2 * Real.sqrt T * ‖F - F'‖) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hfield_dist
            (mul_nonneg C₁.coe_nonneg hR))
          (mul_le_mul_of_nonneg_left hincl_dist C₂.coe_nonneg)
    _ = ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) * ‖F - F'‖ := by
        ring

omit [BoundarylessManifold I M] in
theorem projFix_dist_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {L C₁ C₂ : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    (hsmall : (C₁ : ℝ) * R ≤ 1 / 8)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((C₂ : ℝ) + 1) ^ 2))
    (fstar fN : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hsB : ‖fstar‖ ≤ R / 4) (hNB : ‖fN‖ ≤ R / 4)
    (hsE : ⇑fstar =ᵐ[timeMeasure T] fun t =>
      Nfun (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) t))
    (hNE : ⇑fN =ᵐ[timeMeasure T] fun t =>
      projNfun (I := I) (M := M) g₀ a N Nfun
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) t)) :
    ‖fN - fstar‖ ≤
      (1 - ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)))⁻¹ *
        ‖timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar‖ := by
  have h2R : 2 * (R / 4) ≤ R := by linarith
  have hSs := field_mem_lower (I := I) (M := M) g₀ a hT hT1 h2R fstar hsB
  have hSN := field_mem_lower (I := I) (M := M) g₀ a hT hT1 h2R fN hNB
  have hstarFix :
      nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le) hLip
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) hSs =
        fstar :=
    MeasureTheory.Lp.ext
      ((nemytskiiOn_coeFn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        hLip _ hSs).trans hsE.symm)
  have hNfix :
      nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (projN_lip (I := I) (M := M) g₀ a N hLip)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) hSN =
        fN :=
    MeasureTheory.Lp.ext
      ((nemytskiiOn_coeFn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        (projN_lip (I := I) (M := M) g₀ a N hLip) _ hSN).trans hNE.symm)
  have hbridge :
      nemytskiiOn (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (projN_lip (I := I) (M := M) g₀ a N hLip)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) hSs =
        timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar := by
    rw [projN_nemytskii (I := I) (M := M) g₀ a hR.le N hLip _ hSs, hstarFix]
  have hcontr := forceMap_dist_le (I := I) (M := M) g₀ a hR.le
    (projN_lip (I := I) (M := M) g₀ a N hLip)
    (projN_single (I := I) (M := M) g₀ a N hsingle) hT hT1 fN fstar hSN hSs
  rw [hNfix, hbridge] at hcontr
  have hΛ := lamHalf (C₁ := C₁) (C₂ := C₂) (R := R) (T := T) hR.le hsmall hT1 hTlo
  have hL1 : (C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T) < 1 := by
    linarith
  have hdist : dist fN (timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar) ≤
      ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) * dist fN fstar := by
    rw [dist_eq_norm, dist_eq_norm]
    exact hcontr
  have hbound := DifferentialGeometry.Analysis.dist_projectedFixedPoint_le
    (L := (C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) hL1 hdist
  simpa [dist_eq_norm] using hbound

omit [BoundarylessManifold I M] in
theorem projFix_le_two
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {L C₁ C₂ : ℝ≥0}
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (hLip : LipschitzWith L Nfun)
    (hsingle : ∀ u u' : lowerState (I := I) (M := M) g₀ a R,
      ‖Nfun u - Nfun u'‖ ≤
        (C₁ : ℝ) *
            max ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u : _)‖
                ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
                    (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) (u' : _)‖ *
              ‖(u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) - (u' : _)‖ +
          (C₂ : ℝ) *
            ‖Tensor.SobolevScale.Embedding.Inclusion.tensorHsInclusion (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
              (show (a : ℝ) + 1 ≤ (a : ℝ) + 2 by linarith) ((u : _) - (u' : _))‖)
    (hsmall : (C₁ : ℝ) * R ≤ 1 / 8)
    {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    (hTlo : T ≤ 1 / (64 * ((C₂ : ℝ) + 1) ^ 2))
    (fstar fN : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hsB : ‖fstar‖ ≤ R / 4) (hNB : ‖fN‖ ≤ R / 4)
    (hsE : ⇑fstar =ᵐ[timeMeasure T] fun t =>
      Nfun (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar) t))
    (hNE : ⇑fN =ᵐ[timeMeasure T] fun t =>
      projNfun (I := I) (M := M) g₀ a N Nfun
        (aeSetLift (zero_mem_lowerState (I := I) (M := M) g₀ a hR.le)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
            (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fN) t)) :
    ‖fN - fstar‖ ≤
      2 * ‖timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N fstar - fstar‖ := by
  refine (projFix_dist_le (I := I) (M := M) g₀ a hR N hLip hsingle hsmall hT hT1
    hTlo fstar fN hsB hNB hsE hNE).trans ?_
  have hΛ := lamHalf (C₁ := C₁) (C₂ := C₂) (R := R) (T := T) hR.le hsmall hT1 hTlo
  have hpos : (0 : ℝ) <
      1 - ((C₁ : ℝ) * R * (1 + T) + (C₂ : ℝ) * (2 * Real.sqrt T)) := by linarith
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [inv_le_comm₀ hpos (by norm_num)]
  linarith

omit [BoundarylessManifold I M] in
theorem projFix_tendsto (g₀ : SmoothRiemannianMetric I M) {σ T K : ℝ}
    (fstar : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 σ) T)
    (f : ℕ → timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 σ) T)
    (hK : ∀ N, ‖f N - fstar‖ ≤
      K * ‖timeL2EigenProj (I := I) (M := M) g₀ σ T N fstar - fstar‖) :
    Tendsto f atTop (𝓝 fstar) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) hK ?_
  have h0 : Tendsto
      (fun N => ‖timeL2EigenProj (I := I) (M := M) g₀ σ T N fstar - fstar‖)
      atTop (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact timeL2EigenProj_tendsto (I := I) (M := M) g₀ σ T fstar
  simpa using h0.const_mul K

omit [BoundarylessManifold I M] in
theorem projField_tendsto (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {T : ℝ}
    (hT : 0 < T)
    (f : ℕ → timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (fstar : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (hf : Tendsto f atTop (𝓝 fstar)) :
    Tendsto (fun N => maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) (f N)) atTop
      (𝓝 (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) fstar)) := by
  have h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  refine squeeze_zero (fun N => norm_nonneg _) (fun N =>
    maximalRegularityDuhamelSolutionField_dist_le (I := I) (M := M) (h_compact := h_compact)
      (a := (a : ℝ)) hT
      (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) (f N) fstar) ?_
  simpa using hf.const_mul (1 + T)

omit [BoundarylessManifold I M] in
theorem projForce_fixed (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R T : ℝ}
    (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (gforce : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ a R)
    (hg : ⇑gforce =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ a N Nfun (u t)) :
    timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N gforce = gforce := by
  refine MeasureTheory.Lp.ext ?_
  have hP : ⇑(timeL2EigenProj (I := I) (M := M) g₀ (a : ℝ) T N gforce)
      =ᵐ[timeMeasure T] fun t =>
        spatialEigenProj (I := I) (M := M) g₀ (a : ℝ) N (gforce t) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  filter_upwards [hP, hg] with t h1 h2
  rw [h1, h2]
  simp only [projNfun]
  exact spatialProj_idem (I := I) (M := M) g₀ (a : ℝ) N _

omit [BoundarylessManifold I M] in
theorem projField_fixed (g₀ : SmoothRiemannianMetric I M) (a : ℕ) {R T : ℝ}
    (hT : 0 < T) (N : ℕ)
    {Nfun : lowerState (I := I) (M := M) g₀ a R →
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)}
    (gforce : timeL2 (Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 (a : ℝ)) T)
    (u : ℝ → lowerState (I := I) (M := M) g₀ a R)
    (hg : ⇑gforce =ᵐ[timeMeasure T]
      fun t => projNfun (I := I) (M := M) g₀ a N Nfun (u t)) :
    timeL2EigenProj (I := I) (M := M) g₀ ((a : ℝ) + 2) T N
        (maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
          (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce) =
      maximalRegularityDuhamelSolutionField (I := I) (M := M) (a : ℝ) hT
        (0 : Tensor.SobolevScale.TensorHs (I := I) (M := M) g₀ 0 2 ((a : ℝ) + 2)) gforce := by
  have h_compact := tensorResolventL2_isCompactOperator (I := I) (M := M) g₀ 0 2
  have hfix := projForce_fixed (I := I) (M := M) g₀ a N gforce u hg
  have h := projDuhamel_zero (I := I) (M := M) g₀ hT N h_compact gforce
  rw [hfix] at h
  exact h.symm

end DifferentialGeometry.Analysis.Spectral

end
