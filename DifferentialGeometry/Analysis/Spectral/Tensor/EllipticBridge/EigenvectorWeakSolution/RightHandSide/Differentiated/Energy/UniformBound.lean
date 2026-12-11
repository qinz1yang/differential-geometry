module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.Bounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.CompactResolventSobolevBounds
public import DifferentialGeometry.Analysis.Estimates.AdditiveRecurrence
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Estimates (sum_le_of_le_ofReal_mul)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Energy




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean


private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma rhs_uniform_sum_le_ofReal_mul
    {ι : Type*} (t : Finset ι) {f : ι → ℝ≥0∞} {C : ℝ}
    (hC : 0 ≤ C) (Rhs : ℝ≥0∞)
    (hf : ∀ j ∈ t, f j ≤ ENNReal.ofReal C * Rhs) :
    ∑ j ∈ t, f j ≤ ENNReal.ofReal ((t.card : ℝ) * C) * Rhs := by
  classical
  have h := DifferentialGeometry.Analysis.Estimates.finset_sum_le_of_le_ofReal_mul_pow_inv
    (μ := 1) (by norm_num) le_rfl
    (fun j : {j // j ∈ t} => f j.1) (fun _ => C) (fun _ => 0) Rhs
    (fun _ => hC) (fun j => by simpa using hf j.1 j.2)
  simpa [Finset.sum_attach, Finset.sum_const, nsmul_eq_mul] using h

omit [CompleteSpace E] in
private lemma rhsZeroAggregate_le_energy_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (eigenvectorConstant : ℝ) (eigenvectorConstant_nonneg : 0 ≤ eigenvectorConstant)
    (eigenvector_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal eigenvectorConstant *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (highResolventConstant : ℝ) (highResolventConstant_nonneg : 0 ≤ highResolventConstant)
    (highResolvent_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
          (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
              β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β)
        ≤ ENNReal.ofReal highResolventConstant *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (lowResolventConstant : ℝ) (lowResolventConstant_nonneg : 0 ≤ lowResolventConstant)
    (lowResolvent_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
              β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β)
        ≤ ENNReal.ofReal lowResolventConstant *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (partialConstant : ℝ) (partialConstant_nonneg : 0 ≤ partialConstant)
    (partial_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
              g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal partialConstant *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (componentConstant : ℝ) (componentConstant_nonneg : 0 ≤ componentConstant)
    (component_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (p : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
              g r s i α p :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal componentConstant *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (crossRightConstant : ℝ) (crossRightConstant_nonneg : 0 ≤ crossRightConstant)
    (crossRight_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal crossRightConstant *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (cutoffConstant : ℝ) (cutoffConstant_nonneg : 0 ≤ cutoffConstant)
    (cutoff_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (l : Fin (Module.finrank ℝ E)) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
              g r s i α P l :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal cutoffConstant *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ),
        Sobolev.rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K'
          ≤ ENNReal.ofReal C *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  set TCard : ℕ → ℕ := fun β_ext =>
    (ChartTransition.transportChartCenters (I := I) (M := M) α).card with hTCard_def
  set Cqtot : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * highResolventConstant
    with hCqtot_def
  set Cmid_α : ℝ := (ChartTransition.transportChartCenters (I := I) (M := M) α).sum fun β =>
        Cqtot + ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot
    with hCmid_α_def
  set Clow_α : ℝ :=
    ((ChartTransition.transportChartCenters (I := I) (M := M) α).card : ℝ) *
      ((Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * lowResolventConstant) with hClow_α_def
  set partialConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) *
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * partialConstant) with hCpar'_def
  set componentConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * componentConstant
    with hCcom'_def
  set crossRightConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * crossRightConstant
    with hCcR'_def
  set cutoffConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) *
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * cutoffConstant) with hCcut'_def
  set Cagg : ℝ := eigenvectorConstant + Cmid_α + Clow_α + partialConstant' + componentConstant' + crossRightConstant' + cutoffConstant'
    with hCagg_def
  have hCqtot_nn : 0 ≤ Cqtot := by
    have : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg this highResolventConstant_nonneg
  have hCmid_α_nn : 0 ≤ Cmid_α := by
    refine Finset.sum_nonneg (fun β _ => ?_)
    have h1 : (0 : ℝ) ≤ ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact add_nonneg hCqtot_nn (mul_nonneg h1 hCqtot_nn)
  have hClow_α_nn : 0 ≤ Clow_α := by
    have hT : (0 : ℝ) ≤ ((ChartTransition.transportChartCenters (I := I) (M := M) α).card : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hT (mul_nonneg hQ lowResolventConstant_nonneg)
  have hCpar'_nn : 0 ≤ partialConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have hk : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ (mul_nonneg hk partialConstant_nonneg)
  have hCcom'_nn : 0 ≤ componentConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ componentConstant_nonneg
  have hCcR'_nn : 0 ≤ crossRightConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ crossRightConstant_nonneg
  have hCcut'_nn : 0 ≤ cutoffConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have hk : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ (mul_nonneg hk cutoffConstant_nonneg)
  have hCagg_nn : 0 ≤ Cagg := by
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg ?_ hCmid_α_nn) hClow_α_nn) hCpar'_nn) hCcom'_nn) hCcR'_nn) hCcut'_nn
    exact eigenvectorConstant_nonneg
  refine ⟨Cagg, hCagg_nn, fun i K' => ?_⟩
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  have hS1 :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal eigenvectorConstant * Rhs := eigenvector_bound i K'
  have hS2_inner : ∀ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
      ((∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
              (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                  (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                  β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β))
        + ∑ β' ∈ ChartTransition.transportChartCenters (I := I) (M := M) β,
            ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
                (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                    (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                    β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β'))
        ≤ ENNReal.ofReal
            (Cqtot + ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) *
              Cqtot) * Rhs := by
    intro β _hβ
    have h_inner (β' : M) :
        (∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
              (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                  (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                    (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                  β' Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                  EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β'))
          ≤ ENNReal.ofReal Cqtot * Rhs := by
      exact rhs_uniform_sum_le_ofReal_mul
        (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
        highResolventConstant_nonneg Rhs
        (fun Q _ => highResolvent_bound i β' Q K')
    have h_total := add_le_add (h_inner β)
      (rhs_uniform_sum_le_ofReal_mul
        (ChartTransition.transportChartCenters (I := I) (M := M) β) hCqtot_nn Rhs
        (fun β' _ => h_inner β'))
    refine h_total.trans_eq ?_
    have hN : 0 ≤ ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) :=
      Nat.cast_nonneg _
    rw [ENNReal.ofReal_add hCqtot_nn (mul_nonneg hN hCqtot_nn), add_mul]
  have hS2 :
      (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
        ((∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
                (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                    (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                      (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                    β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                    EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β))
          + ∑ β' ∈ ChartTransition.transportChartCenters (I := I) (M := M) β,
              ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
                iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
                  (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                      (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                        (ChartPartial.eigenvectorResolvent (I := I) (M := M)
                          g r s i))
                      β' Q :
                      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β')) :
                      EuclN → ℝ) y)
                  (chartTargetEuclid (I := I) (M := M) β')))
      ≤ ENNReal.ofReal Cmid_α * Rhs := by
    have h_perβ_nn :
        ∀ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
          0 ≤ Cqtot +
              ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot :=
      fun β _ => add_nonneg hCqtot_nn (mul_nonneg (Nat.cast_nonneg _) hCqtot_nn)
    exact sum_le_of_le_ofReal_mul
      (ChartTransition.transportChartCenters (I := I) (M := M) α) _
      (fun β => Cqtot +
        ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot)
      Rhs h_perβ_nn hS2_inner
  have hS3 :
      (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β))
      ≤ ENNReal.ofReal Clow_α * Rhs := by
    exact rhs_uniform_sum_le_ofReal_mul
      (ChartTransition.transportChartCenters (I := I) (M := M) α)
      (mul_nonneg (Nat.cast_nonneg _) lowResolventConstant_nonneg) Rhs
      (fun β _ => rhs_uniform_sum_le_ofReal_mul
        (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
        lowResolventConstant_nonneg Rhs
        (fun Q _ => lowResolvent_bound i β Q K'))
  have hS4 :
      (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        ∑ k : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
                g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal partialConstant' * Rhs := by
    exact rhs_uniform_sum_le_ofReal_mul
      (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
      (mul_nonneg (Nat.cast_nonneg _) partialConstant_nonneg) Rhs
      (fun P _ => rhs_uniform_sum_le_ofReal_mul
        (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
        partialConstant_nonneg Rhs (fun k _ => partial_bound i P k K'))
  have hS5 :
      (∑ p : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
              g r s i α p :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal componentConstant' * Rhs := by
    exact rhs_uniform_sum_le_ofReal_mul
      (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
      componentConstant_nonneg Rhs (fun p _ => component_bound i p K')
  have hS6 :
      (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
              g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal crossRightConstant' * Rhs := by
    exact rhs_uniform_sum_le_ofReal_mul
      (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
      crossRightConstant_nonneg Rhs (fun P _ => crossRight_bound i P K')
  have hS7 :
      (∑ P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        ∑ l : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
                g r s i α P l :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
              EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α))
      ≤ ENNReal.ofReal cutoffConstant' * Rhs := by
    exact rhs_uniform_sum_le_ofReal_mul
      (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
      (mul_nonneg (Nat.cast_nonneg _) cutoffConstant_nonneg) Rhs
      (fun P _ => rhs_uniform_sum_le_ofReal_mul
        (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
        cutoffConstant_nonneg Rhs (fun l _ => cutoff_bound i P l K'))
  have hp1 : 0 ≤ eigenvectorConstant + Cmid_α := add_nonneg eigenvectorConstant_nonneg hCmid_α_nn
  have hp2 : 0 ≤ eigenvectorConstant + Cmid_α + Clow_α := add_nonneg hp1 hClow_α_nn
  have hp3 : 0 ≤ eigenvectorConstant + Cmid_α + Clow_α + partialConstant' := add_nonneg hp2 hCpar'_nn
  have hp4 : 0 ≤ eigenvectorConstant + Cmid_α + Clow_α + partialConstant' + componentConstant' :=
    add_nonneg hp3 hCcom'_nn
  have hp5 : 0 ≤ eigenvectorConstant + Cmid_α + Clow_α + partialConstant' + componentConstant' + crossRightConstant' :=
    add_nonneg hp4 hCcR'_nn
  have h_expand :
      ENNReal.ofReal Cagg
        = ENNReal.ofReal eigenvectorConstant + ENNReal.ofReal Cmid_α + ENNReal.ofReal Clow_α
          + ENNReal.ofReal partialConstant' + ENNReal.ofReal componentConstant' + ENNReal.ofReal crossRightConstant'
          + ENNReal.ofReal cutoffConstant' := by
    rw [hCagg_def, ENNReal.ofReal_add hp5 hCcut'_nn,
      ENNReal.ofReal_add hp4 hCcR'_nn,
      ENNReal.ofReal_add hp3 hCcom'_nn,
      ENNReal.ofReal_add hp2 hCpar'_nn,
      ENNReal.ofReal_add hp1 hClow_α_nn,
      ENNReal.ofReal_add eigenvectorConstant_nonneg hCmid_α_nn]
  exact (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hS1 hS2) hS3) hS4) hS5) hS6) hS7).trans_eq
      (by rw [h_expand, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul])

omit [CompleteSpace E] in
private lemma diffRHSHead_le_energy_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
    (Citer : ℝ) (hCiter_nn : 0 ≤ Citer)
    (hCiter_bd : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (j : ℕ)
      (idx : Fin j → Fin (Module.finrank ℝ E)) (K' : ℕ),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j idx)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal Citer *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (m K : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E)) :
    Sobolev.diffRHSHead (I := I) (M := M) g r s i α P₀ m K l
      ≤ ENNReal.ofReal
          (((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1) * Citer) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
  classical
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  rw [Sobolev.diffRHSHead]
  have h_each :
      ∀ a ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K) 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal Citer * Rhs := fun a _ha =>
    hCiter_bd i (m + 1) (Fin.cons a (Fin.init l)) K
  have h_first :
      (∑ a : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K) 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal
            ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * Citer) * Rhs := by
    have h_sum := sum_le_of_le_ofReal_mul
      (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      (fun a => iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K) 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α))
      (fun _ => Citer) Rhs (fun _ _ => hCiter_nn) h_each
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h_sum
    exact h_sum
  have h_second :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K) 2
          (eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal Citer * Rhs := hCiter_bd i m (Fin.init l) K
  have h_total :
      (∑ a : Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K) 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α))
        + iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K) 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ m (Fin.init l))
            (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal
          ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * Citer) * Rhs
        + ENNReal.ofReal Citer * Rhs := add_le_add h_first h_second
  refine h_total.trans (le_of_eq ?_)
  have hQ_nn : (0 : ℝ) ≤
      (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * Citer := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg hQ hCiter_nn
  rw [← add_mul, ← ENNReal.ofReal_add hQ_nn hCiter_nn]
  congr 2
  ring

omit [CompleteSpace E] in
theorem diffRHSAggregate_le_energy_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E))
    (h_eig : ∃ eigenvectorConstant : ℝ, 0 ≤ eigenvectorConstant ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal eigenvectorConstant *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (h_resHigh : ∃ highResolventConstant : ℝ, 0 ≤ highResolventConstant ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
            (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β)
          ≤ ENNReal.ofReal highResolventConstant *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (h_resLow : ∃ lowResolventConstant : ℝ, 0 ≤ lowResolventConstant ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
                  (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
                β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β)
          ≤ ENNReal.ofReal lowResolventConstant *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (h_partial : ∃ partialConstant : ℝ, 0 ≤ partialConstant ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) (K' : ℕ),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
                g r s i α P k :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal partialConstant *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (h_component : ∃ componentConstant : ℝ, 0 ≤ componentConstant ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (p : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
                g r s i α p :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal componentConstant *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (h_crossRight : ∃ crossRightConstant : ℝ, 0 ≤ crossRightConstant ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
                g r s i α P :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal crossRightConstant *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (h_cutoff : ∃ cutoffConstant : ℝ, 0 ≤ cutoffConstant ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (l : Fin (Module.finrank ℝ E)) (K' : ℕ),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
                g r s i α P l :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
                EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal cutoffConstant *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (h_iter : ∃ Citer : ℝ, 0 ≤ Citer ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (j : ℕ)
        (idx : Fin j → Fin (Module.finrank ℝ E)) (K' : ℕ),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (2 + K') 2
            (eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ j idx)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal Citer *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        Sobolev.diffRHSAggregate (I := I) (M := M) g r s i α P₀ m K l
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨eigenvectorConstant, eigenvectorConstant_nonneg, eigenvector_bound⟩ := h_eig
  obtain ⟨highResolventConstant, highResolventConstant_nonneg, highResolvent_bound⟩ := h_resHigh
  obtain ⟨lowResolventConstant, lowResolventConstant_nonneg, lowResolvent_bound⟩ := h_resLow
  obtain ⟨partialConstant, partialConstant_nonneg, partial_bound⟩ := h_partial
  obtain ⟨componentConstant, componentConstant_nonneg, component_bound⟩ := h_component
  obtain ⟨crossRightConstant, crossRightConstant_nonneg, crossRight_bound⟩ := h_crossRight
  obtain ⟨cutoffConstant, cutoffConstant_nonneg, cutoff_bound⟩ := h_cutoff
  obtain ⟨Citer, hCiter_nn, hCiter_bd⟩ := h_iter
  obtain ⟨Cbase, hCbase_nn, hCbase_bd⟩ :=
    rhsZeroAggregate_le_energy_uniform (I := I) (M := M)
      g r s α P₀
      eigenvectorConstant eigenvectorConstant_nonneg eigenvector_bound
      highResolventConstant highResolventConstant_nonneg highResolvent_bound
      lowResolventConstant lowResolventConstant_nonneg lowResolvent_bound
      partialConstant partialConstant_nonneg partial_bound
      componentConstant componentConstant_nonneg component_bound
      crossRightConstant crossRightConstant_nonneg crossRight_bound
      cutoffConstant cutoffConstant_nonneg cutoff_bound
  set Chead : ℝ := ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1) * Citer
    with hChead_def
  have hChead_nn : 0 ≤ Chead := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    have : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) + 1 := by
      linarith
    exact mul_nonneg this hCiter_nn
  let d : ℕ → ℝ := fun n => if n = 0 then Cbase else Chead
  let Ctotal : ℝ := ∑ j ∈ Finset.range (m + 1), d j
  have hzero : (fun n : ℕ => Cbase + (n : ℝ) * Chead) 0 ≤ d 0 := by
    simp [d]
  have hsucc : ∀ k : ℕ,
      (fun n : ℕ => Cbase + (n : ℝ) * Chead) (k + 1) ≤
        (fun n : ℕ => Cbase + (n : ℝ) * Chead) k + d (k + 1) := by
    intro k
    simp [d]
    linarith
  have hcoeff : Cbase + (m : ℝ) * Chead ≤ Ctotal := by
    have h := DifferentialGeometry.Analysis.Estimates.le_sum_range_of_succ_le_add
      (e := fun n : ℕ => Cbase + (n : ℝ) * Chead) (d := d) hzero hsucc m
    simpa [Ctotal] using h
  have hCtotal_nn : 0 ≤ Ctotal := by
    refine Finset.sum_nonneg (fun j _ => ?_)
    by_cases hj : j = 0
    · simp [d, hj, hCbase_nn]
    · simp [d, hj, hChead_nn]
  refine ⟨Ctotal, hCtotal_nn, fun i => ?_⟩
  have hμ_pos : 0 < i.fst.val :=
    EnergyBound.eigenvalue_pos (I := I) (M := M) g r s i
  have hμ_le_one : i.fst.val ≤ 1 :=
    EnergyBound.eigenvalue_le_one (I := I) (M := M) g r s i
  have hμ_inv_nn : 0 ≤ (i.fst.val)⁻¹ := le_of_lt (inv_pos.mpr hμ_pos)
  have hμ_inv_ge_one : (1 : ℝ) ≤ (i.fst.val)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hμ_pos]; simpa using hμ_le_one
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  have h_bare : ∀ (m' K' : ℕ) (l' : Fin m' → Fin (Module.finrank ℝ E)),
      Sobolev.diffRHSAggregate (I := I) (M := M) g r s i α P₀ m' K' l'
        ≤ ENNReal.ofReal (Cbase + (m' : ℝ) * Chead) * Rhs := by
    intro m' K' l'
    induction m' generalizing K' with
    | zero =>
        rw [show Sobolev.diffRHSAggregate (I := I) (M := M)
              g r s i α P₀ 0 K' l' =
            Sobolev.rhsZeroAggregate (I := I) (M := M)
              g r s i α P₀ K' from rfl]
        have h_base := hCbase_bd i K'
        have h_simp : (Cbase + ((0 : ℕ) : ℝ) * Chead) = Cbase := by
          simp
        rw [h_simp]
        exact h_base
    | succ m'' ih =>
        rw [show Sobolev.diffRHSAggregate (I := I) (M := M)
              g r s i α P₀ (m'' + 1) K' l' =
            Sobolev.diffRHSHead (I := I) (M := M) g r s i α P₀ m'' K' l' +
              Sobolev.diffRHSAggregate (I := I) (M := M)
                g r s i α P₀ m'' (K' + 1) (Fin.init l') from rfl]
        have h_head := diffRHSHead_le_energy_uniform (I := I) (M := M)
          g r s α P₀ Citer hCiter_nn hCiter_bd i m'' K' l'
        have h_rec := ih (K' + 1) (Fin.init l')
        have h_combine :
            Sobolev.diffRHSHead (I := I) (M := M) g r s i α P₀ m'' K' l'
              + Sobolev.diffRHSAggregate (I := I) (M := M)
                  g r s i α P₀ m'' (K' + 1) (Fin.init l')
            ≤ ENNReal.ofReal Chead * Rhs
                + ENNReal.ofReal (Cbase + (m'' : ℝ) * Chead) * Rhs :=
          add_le_add h_head h_rec
        refine h_combine.trans (le_of_eq ?_)
        have hCprev_nn : 0 ≤ Cbase + (m'' : ℝ) * Chead := by
          have hm'' : (0 : ℝ) ≤ (m'' : ℝ) := by exact_mod_cast Nat.zero_le _
          exact add_nonneg hCbase_nn (mul_nonneg hm'' hChead_nn)
        rw [← add_mul, ← ENNReal.ofReal_add hChead_nn hCprev_nn]
        congr 2
        push_cast
        ring
  have h_at_m := h_bare m K l
  have hCtotal_le_mul : Cbase + (m : ℝ) * Chead ≤ Ctotal * (i.fst.val)⁻¹ := by
    calc
      Cbase + (m : ℝ) * Chead ≤ Ctotal := hcoeff
      _ ≤ Ctotal * (i.fst.val)⁻¹ := by
        nlinarith [hCtotal_nn, hμ_inv_ge_one]
  exact h_at_m.trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hCtotal_le_mul) Rhs)




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Energy

end
