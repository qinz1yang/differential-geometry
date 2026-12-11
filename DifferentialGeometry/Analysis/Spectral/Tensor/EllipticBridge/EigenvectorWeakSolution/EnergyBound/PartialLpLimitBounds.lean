module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightDivergence
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.GradientEnergyBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.ChartAtomLimits
import all DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.L2Approximation
import all DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff.ChartPartialL2Approximation
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Spectral in
lemma eigenvalue_pos
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) :
    0 < i.fst.val :=
  (Spectrum.tensorResolvent_eigenvalue_mem_unit_interval (I := I) (M := M) g r s
    (Spectrum.tensorResolventEigenbasisVec_mem (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s) i)
    (by
      intro h_zero
      have h_norm :
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ = 1 :=
        (Spectrum.tensorResolventEigenbasisVec_orthonormal (I := I) (M := M)
          (g := g) (r := r) (s := s)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s)).norm_eq_one i
      rw [h_zero, norm_zero] at h_norm
      exact one_ne_zero h_norm.symm)).1

open DifferentialGeometry.Analysis.Spectral in
private lemma partialLpLimit_eq_clm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    LowerOrder.partialLpLimit (I := I) (M := M) g r s i α P k =
      ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k
        (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i) := by
  rw [LowerOrder.partialLpLimit, ChartPartial.eigenvectorChartPartialLp,
    smul_smul,
    mul_inv_cancel₀ (eigenvalue_pos (I := I) (M := M) g r s i).ne',
    one_smul]

open DifferentialGeometry.Analysis.Spectral in
private lemma partialLpLimit_norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ‖LowerOrder.partialLpLimit (I := I) (M := M) g r s i α P k‖ ≤
      ‖ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k‖ *
        ‖ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i‖ := by
  rw [partialLpLimit_eq_clm (I := I) (M := M) g r s i α P k]
  exact (ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k).le_opNorm _

open DifferentialGeometry.Analysis.Spectral in
theorem partialLpLimit_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      eLpNorm ((LowerOrder.partialLpLimit (I := I) (M := M)
            g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal
            (C * Real.sqrt (i.fst.val)) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
  classical
  refine ⟨‖ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k‖,
    norm_nonneg (ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k),
    fun i => ?_⟩
  have hLpNorm : ∀ w : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α),
      eLpNorm ((w : EuclN → ℝ)) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)) =
        ENNReal.ofReal ‖w‖ := by
    intro w
    have h_eq : eLpNorm ((w : EuclN → ℝ)) 2
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) =
        eLpNorm ((w : EuclN → ℝ)) 2
          (chartLebesgueMeasure (I := I) (M := M) α) := rfl
    rw [h_eq, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w)]
  rw [hLpNorm]
  have h_bound :
      ‖LowerOrder.partialLpLimit (I := I) (M := M) g r s i α P k‖ ≤
        ‖ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k‖ *
            Real.sqrt (i.fst.val) *
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    calc ‖LowerOrder.partialLpLimit (I := I) (M := M) g r s i α P k‖
        ≤ ‖ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k‖ *
            ‖ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i‖ :=
          partialLpLimit_norm_le (I := I) (M := M) g r s i α P k
      _ ≤ ‖ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k‖ *
            (Real.sqrt (i.fst.val) *
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖) :=
          mul_le_mul_of_nonneg_left
            (eigenvectorResolvent_h1Norm_le (I := I) (M := M)
              g r s i)
            (norm_nonneg (ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M)
              g r s α P k))
      _ = ‖ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k‖ *
            Real.sqrt (i.fst.val) *
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
          ring
  have h_factor_nn :
      0 ≤ ‖ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k‖ *
        Real.sqrt (i.fst.val) :=
    mul_nonneg
      (norm_nonneg (ChartPartial.eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k))
      (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_mul h_factor_nn]
  exact ENNReal.ofReal_le_ofReal h_bound

open DifferentialGeometry.Analysis.Spectral in
private lemma cutoffPartialLpLimit_eq_clm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M) g r s i α P k =
      EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P k
        (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i) := by
  rw [EigenvectorWeakSolution.Cross.cutoffPartialLpLimit,
    EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialLp, smul_smul,
    mul_inv_cancel₀ (eigenvalue_pos (I := I) (M := M) g r s i).ne',
    one_smul]

open DifferentialGeometry.Analysis.Spectral in
private lemma cutoffPartialLpLimit_norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ‖EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M) g r s i α P k‖ ≤
      ‖EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P k‖ *
        ‖ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i‖ := by
  rw [cutoffPartialLpLimit_eq_clm (I := I) (M := M) g r s i α P k]
  exact (EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M)
    g r s α P k).le_opNorm _

open DifferentialGeometry.Analysis.Spectral in
theorem cutoffPartialLpLimit_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      eLpNorm ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
            g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal
            (C * Real.sqrt (i.fst.val)) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
  classical
  refine ⟨‖EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P k‖,
    norm_nonneg (EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M)
      g r s α P k),
    fun i => ?_⟩
  have hLpNorm : ∀ w : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α),
      eLpNorm ((w : EuclN → ℝ)) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α)) =
        ENNReal.ofReal ‖w‖ := by
    intro w
    have h_eq : eLpNorm ((w : EuclN → ℝ)) 2
        ((volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)) =
        eLpNorm ((w : EuclN → ℝ)) 2
          (chartLebesgueMeasure (I := I) (M := M) α) := rfl
    rw [h_eq, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w)]
  rw [hLpNorm]
  have h_bound :
      ‖EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M) g r s i α P k‖ ≤
        ‖EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P k‖ *
            Real.sqrt (i.fst.val) *
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    calc ‖EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M) g r s i α P k‖
        ≤ ‖EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M)
              g r s α P k‖ *
            ‖ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i‖ :=
          cutoffPartialLpLimit_norm_le (I := I) (M := M)
            g r s i α P k
      _ ≤ ‖EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M)
              g r s α P k‖ *
            (Real.sqrt (i.fst.val) *
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖) :=
          mul_le_mul_of_nonneg_left
            (eigenvectorResolvent_h1Norm_le (I := I) (M := M)
              g r s i)
            (norm_nonneg (EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M)
              g r s α P k))
      _ = ‖EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M)
              g r s α P k‖ *
            Real.sqrt (i.fst.val) *
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
          ring
  have h_factor_nn :
      0 ≤ ‖EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M)
          g r s α P k‖ * Real.sqrt (i.fst.val) :=
    mul_nonneg
      (norm_nonneg (EigenvectorWeakSolution.Cutoff.eigenvectorCutoffChartPartialCLM (I := I) (M := M)
        g r s α P k))
      (Real.sqrt_nonneg _)
  rw [← ENNReal.ofReal_mul h_factor_nn]
  exact ENNReal.ofReal_le_ofReal h_bound




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound

end
