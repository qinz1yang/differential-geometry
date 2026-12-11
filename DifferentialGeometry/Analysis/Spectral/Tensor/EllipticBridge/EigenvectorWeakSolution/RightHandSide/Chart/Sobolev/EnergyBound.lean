module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.Bound
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.PartialLpLimitBounds
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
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

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev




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

section MainResults

lemma sum_le_ofReal_card_mul {ι : Type*}
    (S : Finset ι) (f : ι → ℝ≥0∞) (c : ℝ) (Rhs : ℝ≥0∞)
    (hc : 0 ≤ c) (hf : ∀ x ∈ S, f x ≤ ENNReal.ofReal c * Rhs) :
    (∑ x ∈ S, f x) ≤ ENNReal.ofReal ((S.card : ℝ) * c) * Rhs := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    sum_le_of_le_ofReal_mul S f (fun _ => c) Rhs (fun _ _ => hc) hf

omit [CompleteSpace E] in
theorem eigenvectorChartRHS_wkpNorm_le_energy_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K : ℕ)
    (h_pou : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (h_eig : ∃ eigenvectorConstant : ℝ, 0 ≤ eigenvectorConstant ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I)
                    (M := M) g r s) i) α P₀ :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal eigenvectorConstant *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖)
    (h_resHigh : ∃ highResolventConstant : ℝ, 0 ≤ highResolventConstant ∧
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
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
        (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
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
        (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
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
        (p : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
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
        (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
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
        (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (l : Fin (Module.finrank ℝ E)),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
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
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Crhs, hCrhs_nn, hCrhs_bd⟩ :=
    eigenvectorChartRHS_wkpNorm_le_uniform (I := I) (M := M)
      g r s α P₀ K h_pou
  obtain ⟨eigenvectorConstant, eigenvectorConstant_nonneg, eigenvector_bound⟩ := h_eig
  obtain ⟨highResolventConstant, highResolventConstant_nonneg, highResolvent_bound⟩ := h_resHigh
  obtain ⟨lowResolventConstant, lowResolventConstant_nonneg, lowResolvent_bound⟩ := h_resLow
  obtain ⟨partialConstant, partialConstant_nonneg, partial_bound⟩ := h_partial
  obtain ⟨componentConstant, componentConstant_nonneg, component_bound⟩ := h_component
  obtain ⟨crossRightConstant, crossRightConstant_nonneg, crossRight_bound⟩ := h_crossRight
  obtain ⟨cutoffConstant, cutoffConstant_nonneg, cutoff_bound⟩ := h_cutoff
  set TCard : ℕ := (ChartTransition.transportChartCenters (I := I) (M := M) α).card with hTCard_def
  set Cqtot : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * highResolventConstant
    with hCqtot_def
  set Cmid : ℝ := ((ChartTransition.transportChartCenters (I := I) (M := M) α).sum fun β =>
        Cqtot + ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot)
    with hCmid_def
  set Clow : ℝ := (TCard : ℝ) * ((Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) *
        lowResolventConstant) with hClow_def
  set partialConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) *
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * partialConstant) with hCpar'_def
  set componentConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * componentConstant
    with hCcom'_def
  set crossRightConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * crossRightConstant
    with hCcR'_def
  set cutoffConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) *
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * cutoffConstant) with hCcut'_def
  set Cagg : ℝ := eigenvectorConstant + Cmid + Clow + partialConstant' + componentConstant' + crossRightConstant' + cutoffConstant' with hCagg_def
  have hCqtot_nn : 0 ≤ Cqtot := by
    have : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact mul_nonneg this highResolventConstant_nonneg
  have hCmid_nn : 0 ≤ Cmid := by
    refine Finset.sum_nonneg (fun β _ => ?_)
    have h1 : (0 : ℝ) ≤ ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact add_nonneg hCqtot_nn (mul_nonneg h1 hCqtot_nn)
  have hClow_nn : 0 ≤ Clow := by
    have hT : (0 : ℝ) ≤ (TCard : ℝ) := by exact_mod_cast Nat.zero_le _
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
      (add_nonneg ?_ hCmid_nn) hClow_nn) hCpar'_nn) hCcom'_nn) hCcR'_nn) hCcut'_nn
    exact eigenvectorConstant_nonneg
  refine ⟨Crhs * Cagg, mul_nonneg hCrhs_nn hCagg_nn, fun i => ?_⟩
  have hμ_pos : 0 < i.fst.val :=
    EnergyBound.eigenvalue_pos (I := I) (M := M) g r s i
  have hμ_inv_nn : 0 ≤ (i.fst.val)⁻¹ := le_of_lt (inv_pos.mpr hμ_pos)
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  have hS1 :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I)
                  (M := M) g r s) i) α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal eigenvectorConstant * Rhs := eigenvector_bound i
  have h_high (β : M) :=
    sum_le_ofReal_card_mul (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
      _ highResolventConstant Rhs highResolventConstant_nonneg
      (fun Q _ => highResolvent_bound i β Q)
  have hS2_inner (β : M) :=
    (add_le_add (h_high β)
      (sum_le_ofReal_card_mul (ChartTransition.transportChartCenters (I := I) (M := M) β)
        _ Cqtot Rhs hCqtot_nn (fun β' _ => h_high β'))).trans_eq
      (show ENNReal.ofReal Cqtot * Rhs +
          ENNReal.ofReal
            (((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot) * Rhs
        = ENNReal.ofReal
            (Cqtot + ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot) *
              Rhs by
        rw [ENNReal.ofReal_add hCqtot_nn
          (mul_nonneg (Nat.cast_nonneg _) hCqtot_nn), add_mul])
  have hS2 := sum_le_of_le_ofReal_mul
    (ChartTransition.transportChartCenters (I := I) (M := M) α) _
    (fun β => Cqtot +
      ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot)
    Rhs
    (fun β _ => add_nonneg hCqtot_nn (mul_nonneg (Nat.cast_nonneg _) hCqtot_nn))
    (fun β _ => hS2_inner β)
  have h_low (β : M) :=
    sum_le_ofReal_card_mul (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
      _ lowResolventConstant Rhs lowResolventConstant_nonneg
      (fun Q _ => lowResolvent_bound i β Q)
  have hS3 := sum_le_ofReal_card_mul
    (ChartTransition.transportChartCenters (I := I) (M := M) α) _
    ((Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * lowResolventConstant)
    Rhs (mul_nonneg (Nat.cast_nonneg _) lowResolventConstant_nonneg)
    (fun β _ => h_low β)
  have h_partial (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :=
    sum_le_ofReal_card_mul (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      _ partialConstant Rhs partialConstant_nonneg
      (fun k _ => partial_bound i P k)
  have hS4 := sum_le_ofReal_card_mul
    (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)) _
    ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * partialConstant)
    Rhs (mul_nonneg (Nat.cast_nonneg _) partialConstant_nonneg)
    (fun P _ => h_partial P)
  have hS5 := sum_le_ofReal_card_mul
    (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
    _ componentConstant Rhs componentConstant_nonneg
    (fun p _ => component_bound i p)
  have hS6 := sum_le_ofReal_card_mul
    (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s))
    _ crossRightConstant Rhs crossRightConstant_nonneg
    (fun P _ => crossRight_bound i P)
  have h_cutoff (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :=
    sum_le_ofReal_card_mul (Finset.univ : Finset (Fin (Module.finrank ℝ E)))
      _ cutoffConstant Rhs cutoffConstant_nonneg
      (fun l _ => cutoff_bound i P l)
  have hS7 := sum_le_ofReal_card_mul
    (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)) _
    ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * cutoffConstant)
    Rhs (mul_nonneg (Nat.cast_nonneg _) cutoffConstant_nonneg)
    (fun P _ => h_cutoff P)
  have h_aggr_total :=
    add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hS1 hS2) hS3) hS4) hS5) hS6) hS7
  have hp1 : 0 ≤ eigenvectorConstant + Cmid :=
    add_nonneg eigenvectorConstant_nonneg hCmid_nn
  have hp2 : 0 ≤ eigenvectorConstant + Cmid + Clow := add_nonneg hp1 hClow_nn
  have hp3 : 0 ≤ eigenvectorConstant + Cmid + Clow + partialConstant' :=
    add_nonneg hp2 hCpar'_nn
  have hp4 : 0 ≤ eigenvectorConstant + Cmid + Clow + partialConstant' + componentConstant' :=
    add_nonneg hp3 hCcom'_nn
  have hp5 : 0 ≤ eigenvectorConstant + Cmid + Clow + partialConstant' + componentConstant' +
      crossRightConstant' := add_nonneg hp4 hCcR'_nn
  have h_expand :
      ENNReal.ofReal Cagg
        = ENNReal.ofReal eigenvectorConstant + ENNReal.ofReal Cmid + ENNReal.ofReal Clow
          + ENNReal.ofReal partialConstant' + ENNReal.ofReal componentConstant' +
            ENNReal.ofReal crossRightConstant' + ENNReal.ofReal cutoffConstant' := by
    rw [hCagg_def, ENNReal.ofReal_add hp5 hCcut'_nn,
      ENNReal.ofReal_add hp4 hCcR'_nn,
      ENNReal.ofReal_add hp3 hCcom'_nn,
      ENNReal.ofReal_add hp2 hCpar'_nn,
      ENNReal.ofReal_add hp1 hClow_nn,
      ENNReal.ofReal_add eigenvectorConstant_nonneg hCmid_nn]
  have h_aggr_bound := h_aggr_total.trans_eq
    (show ENNReal.ofReal eigenvectorConstant * Rhs + ENNReal.ofReal Cmid * Rhs +
        ENNReal.ofReal Clow * Rhs + ENNReal.ofReal partialConstant' * Rhs +
        ENNReal.ofReal componentConstant' * Rhs + ENNReal.ofReal crossRightConstant' * Rhs +
        ENNReal.ofReal cutoffConstant' * Rhs = ENNReal.ofReal Cagg * Rhs by
      rw [h_expand, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul])
  refine le_trans (hCrhs_bd i) ?_
  refine le_trans (mul_le_mul' (le_refl _) h_aggr_bound) (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hRhs_def,
    show (i.fst.val)⁻¹ * Crhs * Cagg = Crhs * Cagg * (i.fst.val)⁻¹ by ring]

end MainResults




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev

end
