module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.FiniteOrderBound
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Energy.OrderDependentBound
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.SuccPred.Nat
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Estimates (sum_le_of_le_ofReal_mul)

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.Differentiated
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.Bootstrap

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma rhsZeroAggregate_sum_const_le
    {ι : Type*} (t : Finset ι) (f : ι → ℝ≥0∞) (C : ℝ) (R : ℝ≥0∞)
    (hC : 0 ≤ C) (hf : ∀ a ∈ t, f a ≤ ENNReal.ofReal C * R) :
    (∑ a ∈ t, f a) ≤ ENNReal.ofReal ((t.card : ℝ) * C) * R := by
  classical
  have h := DifferentialGeometry.Analysis.Estimates.finset_sum_le_of_le_ofReal_mul_pow_inv
    (μ := 1) (by norm_num) le_rfl
    (fun a : {a // a ∈ t} => f a.1) (fun _ => C) (fun _ => 0) R
    (fun _ => hC) (fun a => by simpa using hf a.1 a.2)
  simpa [Finset.sum_attach, Finset.sum_const, nsmul_eq_mul] using h

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma rhsZeroAggregate_le_at_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K N target : ℕ)
    (hKN : K + 1 ≤ N)
    (H : EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M) g r s α P₀ N)
    (hEig_le : H.eigenvectorExponent K ≤ target)
    (hResH_le_K : H.highResolventExponent K ≤ target)
    (hResL_le : H.lowResolventExponent K ≤ target)
    (hPar_le : H.partialExponent K ≤ target)
    (hCom_le : H.componentExponent K ≤ target)
    (hCcR_le : H.crossRightExponent K ≤ target)
    (hCcut_le : H.cutoffExponent K ≤ target) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ target) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  have hK_le_N : K ≤ N := by omega
  set Cqtot : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * H.highResolventConstant K
    with hCqtot_def
  set Cmid_α : ℝ := (EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) α).sum fun β =>
        Cqtot + ((EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot
    with hCmid_α_def
  set Clow_α : ℝ :=
    ((EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) α).card : ℝ) *
      ((Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * H.lowResolventConstant K) with hClow_α_def
  set partialConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) *
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * H.partialConstant K) with hCpar'_def
  set componentConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * H.componentConstant K
    with hCcom'_def
  set crossRightConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * H.crossRightConstant K
    with hCcR'_def
  set cutoffConstant' : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) *
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * H.cutoffConstant K) with hCcut'_def
  set Cagg : ℝ := H.eigenvectorConstant K + Cmid_α + Clow_α + partialConstant' + componentConstant' + crossRightConstant' + cutoffConstant'
    with hCagg_def
  have hCqtot_nn : 0 ≤ Cqtot := by
    have h := H.highResolventConstant_nonneg K; positivity
  have hCmid_α_nn : 0 ≤ Cmid_α := by
    refine Finset.sum_nonneg (fun β _ => ?_)
    have h : (0 : ℝ) ≤ ((EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) := by
      exact_mod_cast Nat.zero_le _
    exact add_nonneg hCqtot_nn (mul_nonneg h hCqtot_nn)
  have hClow_α_nn : 0 ≤ Clow_α := by
    have h := H.lowResolventConstant_nonneg K; positivity
  have hCpar'_nn : 0 ≤ partialConstant' := by
    have h := H.partialConstant_nonneg K; positivity
  have hCcom'_nn : 0 ≤ componentConstant' := by
    have h := H.componentConstant_nonneg K; positivity
  have hCcR'_nn : 0 ≤ crossRightConstant' := by
    have h := H.crossRightConstant_nonneg K; positivity
  have hCcut'_nn : 0 ≤ cutoffConstant' := by
    have h := H.cutoffConstant_nonneg K; positivity
  have hCagg_nn : 0 ≤ Cagg := by
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg ?_ hCmid_α_nn) hClow_α_nn) hCpar'_nn) hCcom'_nn) hCcR'_nn) hCcut'_nn
    exact H.eigenvectorConstant_nonneg K
  refine ⟨Cagg, hCagg_nn, fun i => ?_⟩
  have hμ_inv_ge_one : (1 : ℝ) ≤ (i.fst.val)⁻¹ :=
    EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.eigen_inv_one_le (I := I) (M := M) g r s i
  have hpow_dom : ∀ a, a ≤ target → (i.fst.val)⁻¹ ^ a ≤ (i.fst.val)⁻¹ ^ target :=
    fun _a ha => pow_le_pow_right₀ hμ_inv_ge_one ha
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i‖
    with hRhs_def
  set Rhs_effective : ℝ≥0∞ := ENNReal.ofReal ((i.fst.val)⁻¹ ^ target) * Rhs
    with hRhs_effective_def
  have h_bridge : ∀ (w : ℝ≥0∞) (Cval : ℝ) (a : ℕ),
      0 ≤ Cval → a ≤ target →
      w ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ a) * Rhs →
      w ≤ ENNReal.ofReal Cval * Rhs_effective := by
    intro w Cval a hCval_nn ha hw
    have hpow_le : (i.fst.val)⁻¹ ^ a ≤ (i.fst.val)⁻¹ ^ target := hpow_dom a ha
    have hCmul_le : Cval * (i.fst.val)⁻¹ ^ a ≤ Cval * (i.fst.val)⁻¹ ^ target :=
      mul_le_mul_of_nonneg_left hpow_le hCval_nn
    have h_eNN_le : ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ a)
          ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ target) :=
      ENNReal.ofReal_le_ofReal hCmul_le
    have h_step : w ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ target) * Rhs := by
      refine hw.trans ?_
      exact mul_le_mul_of_nonneg_right h_eNN_le (by exact zero_le)
    have h_rw : ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ target) * Rhs
          = ENNReal.ofReal Cval * Rhs_effective := by
      rw [hRhs_effective_def, ENNReal.ofReal_mul hCval_nn, mul_assoc]
    exact h_step.trans_eq h_rw
  have hS1 :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (H.eigenvectorConstant K) * Rhs_effective :=
    h_bridge _ (H.eigenvectorConstant K) (H.eigenvectorExponent K) (H.eigenvectorConstant_nonneg K) hEig_le
      (H.eigenvector_bound i K hK_le_N)
  let resolventNorm (j : ℕ) (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) j 2
      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (EllipticBridge.EigenvectorWeakSolution.ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
          EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β)
  have h_high (β : M) :
      (∑ Q, resolventNorm (K + 1) β Q) ≤ ENNReal.ofReal Cqtot * Rhs_effective := by
    exact (sum_univ_le_ofReal_card_mul (resolventNorm (K + 1) β)
      (H.highResolventConstant K) Rhs_effective (H.highResolventConstant_nonneg K)
      (fun Q => h_bridge _ (H.highResolventConstant K) (H.highResolventExponent K)
        (H.highResolventConstant_nonneg K) hResH_le_K
        (H.highResolvent_bound i β Q K hKN))).trans_eq (by rw [hCqtot_def])
  have h_high_centers (β : M) :
      (∑ β' ∈ EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β,
        ∑ Q, resolventNorm (K + 1) β' Q) ≤
      ENNReal.ofReal (((EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot) *
        Rhs_effective :=
    rhsZeroAggregate_sum_const_le (EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β)
      (fun β' => ∑ Q, resolventNorm (K + 1) β' Q) Cqtot Rhs_effective hCqtot_nn
      (fun β' _ => h_high β')
  have h_high_both (β : M) :
      (∑ Q, resolventNorm (K + 1) β Q) +
        (∑ β' ∈ EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β,
          ∑ Q, resolventNorm (K + 1) β' Q) ≤
      ENNReal.ofReal
        (Cqtot + ((EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot) *
        Rhs_effective := by
    refine (add_le_add (h_high β) (h_high_centers β)).trans_eq ?_
    rw [ENNReal.ofReal_add hCqtot_nn (mul_nonneg (Nat.cast_nonneg _) hCqtot_nn),
      add_mul]
  have hS2 :
      (∑ β ∈ EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) α,
        ((∑ Q, resolventNorm (K + 1) β Q) +
          ∑ β' ∈ EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β,
            ∑ Q, resolventNorm (K + 1) β' Q)) ≤
      ENNReal.ofReal Cmid_α * Rhs_effective := by
    exact (sum_le_of_le_ofReal_mul
      (EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) α)
      (fun β => (∑ Q, resolventNorm (K + 1) β Q) +
        ∑ β' ∈ EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β,
          ∑ Q, resolventNorm (K + 1) β' Q)
      (fun β => Cqtot +
        ((EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot)
      Rhs_effective
      (fun β _ => add_nonneg hCqtot_nn (mul_nonneg (Nat.cast_nonneg _) hCqtot_nn))
      (fun β _ => h_high_both β)).trans_eq (by rw [hCmid_α_def])
  have h_low (β : M) :
      (∑ Q, resolventNorm K β Q) ≤
      ENNReal.ofReal
        ((Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * H.lowResolventConstant K) *
        Rhs_effective :=
    sum_univ_le_ofReal_card_mul (resolventNorm K β)
      (H.lowResolventConstant K) Rhs_effective (H.lowResolventConstant_nonneg K)
      (fun Q => h_bridge _ (H.lowResolventConstant K) (H.lowResolventExponent K)
        (H.lowResolventConstant_nonneg K) hResL_le
        (H.lowResolvent_bound i β Q K hK_le_N))
  have hS3 :
      (∑ β ∈ EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) α,
        ∑ Q, resolventNorm K β Q) ≤ ENNReal.ofReal Clow_α * Rhs_effective := by
    exact (rhsZeroAggregate_sum_const_le (EllipticBridge.ChartTransition.transportChartCenters (I := I) (M := M) α)
      (fun β => ∑ Q, resolventNorm K β Q)
      ((Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * H.lowResolventConstant K)
      Rhs_effective (mul_nonneg (Nat.cast_nonneg _) (H.lowResolventConstant_nonneg K))
      (fun β _ => h_low β)).trans_eq (by rw [hClow_α_def])
  let partialNorm (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) :
      ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((EllipticBridge.EigenvectorWeakSolution.LowerOrder.partialLpLimit (I := I) (M := M) g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
  have h_partial (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
      (∑ k, partialNorm P k) ≤
      ENNReal.ofReal
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * H.partialConstant K) *
        Rhs_effective :=
    sum_univ_le_ofReal_card_mul (partialNorm P)
      (H.partialConstant K) Rhs_effective (H.partialConstant_nonneg K)
      (fun k => h_bridge _ (H.partialConstant K) (H.partialExponent K)
        (H.partialConstant_nonneg K) hPar_le (H.partial_bound i P k K hKN))
  have hS4 : (∑ P, ∑ k, partialNorm P k) ≤
      ENNReal.ofReal partialConstant' * Rhs_effective := by
    exact (sum_univ_le_ofReal_card_mul (fun P => ∑ k, partialNorm P k)
      ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * H.partialConstant K)
      Rhs_effective (mul_nonneg (Nat.cast_nonneg _) (H.partialConstant_nonneg K))
      h_partial).trans_eq (by rw [hCpar'_def])
  let componentNorm (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((EllipticBridge.EigenvectorWeakSolution.LowerOrder.componentLpLimit (I := I) (M := M) g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
  have hS5 : (∑ P, componentNorm P) ≤
      ENNReal.ofReal componentConstant' * Rhs_effective := by
    exact (sum_univ_le_ofReal_card_mul componentNorm
      (H.componentConstant K) Rhs_effective (H.componentConstant_nonneg K)
      (fun P => h_bridge _ (H.componentConstant K) (H.componentExponent K)
        (H.componentConstant_nonneg K) hCom_le
        (H.component_bound i P K hK_le_N))).trans_eq (by rw [hCcom'_def])
  let crossRightNorm (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((EllipticBridge.EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M) g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
  have hS6 : (∑ P, crossRightNorm P) ≤
      ENNReal.ofReal crossRightConstant' * Rhs_effective := by
    exact (sum_univ_le_ofReal_card_mul crossRightNorm
      (H.crossRightConstant K) Rhs_effective (H.crossRightConstant_nonneg K)
      (fun P => h_bridge _ (H.crossRightConstant K) (H.crossRightExponent K)
        (H.crossRightConstant_nonneg K) hCcR_le
        (H.crossRight_bound i P K hK_le_N))).trans_eq (by rw [hCcR'_def])
  let cutoffNorm (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) :
      ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((EllipticBridge.EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M) g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
  have h_cutoff (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
      (∑ k, cutoffNorm P k) ≤
      ENNReal.ofReal
        ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * H.cutoffConstant K) *
        Rhs_effective :=
    sum_univ_le_ofReal_card_mul (cutoffNorm P)
      (H.cutoffConstant K) Rhs_effective (H.cutoffConstant_nonneg K)
      (fun k => h_bridge _ (H.cutoffConstant K) (H.cutoffExponent K)
        (H.cutoffConstant_nonneg K) hCcut_le (H.cutoff_bound i P k K hKN))
  have hS7 : (∑ P, ∑ k, cutoffNorm P k) ≤
      ENNReal.ofReal cutoffConstant' * Rhs_effective := by
    exact (sum_univ_le_ofReal_card_mul (fun P => ∑ k, cutoffNorm P k)
      ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * H.cutoffConstant K)
      Rhs_effective (mul_nonneg (Nat.cast_nonneg _) (H.cutoffConstant_nonneg K))
      h_cutoff).trans_eq (by rw [hCcut'_def])
  have hp1 : 0 ≤ H.eigenvectorConstant K + Cmid_α := add_nonneg (H.eigenvectorConstant_nonneg K) hCmid_α_nn
  have hp2 : 0 ≤ H.eigenvectorConstant K + Cmid_α + Clow_α := add_nonneg hp1 hClow_α_nn
  have hp3 : 0 ≤ H.eigenvectorConstant K + Cmid_α + Clow_α + partialConstant' := add_nonneg hp2 hCpar'_nn
  have hp4 : 0 ≤ H.eigenvectorConstant K + Cmid_α + Clow_α + partialConstant' + componentConstant' :=
    add_nonneg hp3 hCcom'_nn
  have hp5 : 0 ≤ H.eigenvectorConstant K + Cmid_α + Clow_α + partialConstant' + componentConstant' + crossRightConstant' :=
    add_nonneg hp4 hCcR'_nn
  have h_expand :
      ENNReal.ofReal Cagg
        = ENNReal.ofReal (H.eigenvectorConstant K) + ENNReal.ofReal Cmid_α
          + ENNReal.ofReal Clow_α + ENNReal.ofReal partialConstant' + ENNReal.ofReal componentConstant'
          + ENNReal.ofReal crossRightConstant' + ENNReal.ofReal cutoffConstant' := by
    rw [hCagg_def, ENNReal.ofReal_add hp5 hCcut'_nn,
      ENNReal.ofReal_add hp4 hCcR'_nn,
      ENNReal.ofReal_add hp3 hCcom'_nn,
      ENNReal.ofReal_add hp2 hCpar'_nn,
      ENNReal.ofReal_add hp1 hClow_α_nn,
      ENNReal.ofReal_add (H.eigenvectorConstant_nonneg K) hCmid_α_nn]
  have h_sum_bound :
      EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K ≤
        ENNReal.ofReal Cagg * Rhs_effective := by
    rw [EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.rhsZeroAggregate, h_expand, add_mul, add_mul, add_mul, add_mul, add_mul, add_mul]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add hS1 hS2) hS3) hS4) hS5) hS6) hS7
  refine h_sum_bound.trans (le_of_eq ?_)
  rw [hRhs_effective_def, ← mul_assoc, ← ENNReal.ofReal_mul hCagg_nn]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma sharpDiffBdd_level_zero_wkpNorm_at_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K N target : ℕ)
    (hKN : K + 1 ≤ N)
    (H : EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M) g r s α P₀ N)
    (hEig_le : H.eigenvectorExponent K ≤ target)
    (hResH_le_K : H.highResolventExponent K ≤ target)
    (hResL_le : H.lowResolventExponent K ≤ target)
    (hPar_le : H.partialExponent K ≤ target)
    (hCom_le : H.componentExponent K ≤ target)
    (hCcR_le : H.crossRightExponent K ≤ target)
    (hCcut_le : H.cutoffExponent K ≤ target) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (target + 1)) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Cagg, hCagg_nn, hCagg_bd⟩ :=
    rhsZeroAggregate_le_at_target (I := I) (M := M) g r s α P₀ K N
      target hKN H hEig_le hResH_le_K hResL_le hPar_le hCom_le hCcR_le hCcut_le
  have h_pou : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (EllipticBridge.EigenvectorWeakSolution.ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β) := fun i β Q =>
    H.resolventComponentRegularity i (K + 1) β Q hKN
  obtain ⟨Cmu, hCmu_nn, hCmu_bd⟩ :=
    EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.Sobolev.eigenvectorChartRHS_wkpNorm_le_uniform (I := I) (M := M)
      g r s α P₀ K h_pou
  refine ⟨Cmu * Cagg, mul_nonneg hCmu_nn hCagg_nn, fun i => ?_⟩
  have hμ_inv_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ :=
    EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharpDiff_eigen_inv_nn (I := I) (M := M) g r s i
  have hμ_inv_pow_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ target :=
    pow_nonneg hμ_inv_nn _
  have hCmu_aux := hCmu_bd i
  have hCagg_aux := hCagg_bd i
  change iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * Cmu) *
        EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K at hCmu_aux
  refine le_trans hCmu_aux ?_
  refine le_trans (mul_le_mul' (le_refl _) hCagg_aux) ?_
  rw [show ENNReal.ofReal ((i.fst.val)⁻¹ * Cmu) =
      ENNReal.ofReal (i.fst.val)⁻¹ * ENNReal.ofReal Cmu from
    ENNReal.ofReal_mul hμ_inv_nn]
  rw [show ENNReal.ofReal (Cagg * (i.fst.val)⁻¹ ^ target) =
      ENNReal.ofReal Cagg * ENNReal.ofReal ((i.fst.val)⁻¹ ^ target) from
    ENNReal.ofReal_mul hCagg_nn]
  rw [show ENNReal.ofReal (Cmu * Cagg * (i.fst.val)⁻¹ ^ (target + 1)) =
      ENNReal.ofReal Cmu * ENNReal.ofReal Cagg *
        ENNReal.ofReal ((i.fst.val)⁻¹ ^ target) * ENNReal.ofReal (i.fst.val)⁻¹ by
    rw [show Cmu * Cagg * (i.fst.val)⁻¹ ^ (target + 1) =
        Cmu * Cagg * (i.fst.val)⁻¹ ^ target * (i.fst.val)⁻¹ from by ring,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCmu_nn hCagg_nn) hμ_inv_pow_nn),
      ENNReal.ofReal_mul (mul_nonneg hCmu_nn hCagg_nn),
      ENNReal.ofReal_mul hCmu_nn]]
  ring_nf
  exact le_refl _

omit [CompleteSpace E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma sharp_wkpNorm_add_sub_add_add_le
    {K : ℕ} {Ω : Set EuclN} (hΩ : IsOpen Ω)
    {u v w x y : EuclN → ℝ}
    (hu : MemWkp (d := Module.finrank ℝ E) K 2 u Ω)
    (hv : MemWkp (d := Module.finrank ℝ E) K 2 v Ω)
    (hw : MemWkp (d := Module.finrank ℝ E) K 2 w Ω)
    (hx : MemWkp (d := Module.finrank ℝ E) K 2 x Ω)
    (hy : MemWkp (d := Module.finrank ℝ E) K 2 y Ω) :
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (fun z => u z + v z - w z + x z + y z) Ω ≤
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 u Ω +
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 v Ω +
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 w Ω +
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 x Ω +
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 y Ω := by
  have huv := MemWkp.add (d := Module.finrank ℝ E) (by norm_num) hΩ hu hv
  have huvw := MemWkp.sub (d := Module.finrank ℝ E) (by norm_num) hΩ huv hw
  have huvwx := MemWkp.add (d := Module.finrank ℝ E) (by norm_num) hΩ huvw hx
  have h₁ := wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ hu hv
  have h₂ := EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.iteratedWeakSobolevNorm_sub_le (E := E) hΩ huv hw
  have h₃ := wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ huvw hx
  have h₄ := wkpNorm_add_le (d := Module.finrank ℝ E) (by norm_num) hΩ huvwx hy
  exact h₄.trans (add_le_add
    (h₃.trans (add_le_add (h₂.trans (add_le_add h₁ (le_refl _)))
      (le_refl _))) (le_refl _))

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma eigenvectorChartRHSDiffNumerator_wkpNorm_le_chartcpt_at_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K target : ℕ)
    (l : Fin (m + 1) → Fin (Module.finrank ℝ E))
    (fChartEffectivePrev : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s → EuclN → ℝ)
    (CatomA : ℝ) (hCatomA_nn : 0 ≤ CatomA)
    (hAtomA_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (a : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomA * (i.fst.val)⁻¹ ^ target) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomB : ℝ) (hCatomB_nn : 0 ≤ CatomB)
    (hAtomB_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (a b : Fin (Module.finrank ℝ E)),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomB * (i.fst.val)⁻¹ ^ target) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomC : ℝ) (hCatomC_nn : 0 ≤ CatomC)
    (hAtomC_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomC * (i.fst.val)⁻¹ ^ target) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomD : ℝ) (hCatomD_nn : 0 ≤ CatomD)
    (hAtomD_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomD * (i.fst.val)⁻¹ ^ target) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (CatomE : ℝ) (hCatomE_nn : 0 ≤ CatomE)
    (hAtomE_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            (fChartEffectivePrev i)
            (chartTargetEuclid (I := I) (M := M) α))
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CatomE * (i.fst.val)⁻¹ ^ target) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (h_prev_mem_succ : ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α))
    (h_prev_zero : ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      fChartEffectivePrev i =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ))) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (fun y => EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator (I := I) (M := M)
              g r s i α P₀ m l (fChartEffectivePrev i) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ target) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨CA, hCA_nn, hCA⟩ :=
    EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_invGramDerivCoeff_mul_iteratedPartial_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomA target hCatomA_nn hAtomA_bd
  obtain ⟨CB, hCB_nn, hCB⟩ :=
    EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_invGramCoeff_mul_iteratedPartialWeakDeriv_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomB target hCatomB_nn hAtomB_bd
  obtain ⟨CC, hCC_nn, hCC⟩ :=
    EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_densityDeriv_mul_iteratedPartial_wkpNorm_le (I := I) (M := M) g r s α P₀ m K l
      CatomC target hAtomC_bd
  have h_prev_mem_K : ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
      MemWkp (d := Module.finrank ℝ E) K 2 (fChartEffectivePrev i)
        (chartTargetEuclid (I := I) (M := M) α) := fun i =>
    (h_prev_mem_succ i).le_of_le (by omega)
  obtain ⟨CD, hCD_nn, hCD⟩ :=
    EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_densityDeriv_mul_prevChartFun_wkpNorm_le (I := I) (M := M) g r s α m K l
      fChartEffectivePrev h_prev_mem_K h_prev_zero CatomD target hAtomD_bd
  obtain ⟨CE, hCE_nn, hCE⟩ :=
    EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_density_mul_prevChartFunWeakDeriv_wkpNorm_le (I := I) (M := M) g r s α m K l
      fChartEffectivePrev h_prev_mem_succ h_prev_zero CatomE target hAtomE_bd
  have hCA_prod_nn : 0 ≤ CA * CatomA := mul_nonneg hCA_nn hCatomA_nn
  have hCB_prod_nn : 0 ≤ CB * CatomB := mul_nonneg hCB_nn hCatomB_nn
  have hCC_prod_nn : 0 ≤ CC * CatomC := mul_nonneg hCC_nn hCatomC_nn
  have hCD_prod_nn : 0 ≤ CD * CatomD := mul_nonneg hCD_nn hCatomD_nn
  have hCE_prod_nn : 0 ≤ CE * CatomE := mul_nonneg hCE_nn hCatomE_nn
  refine ⟨CA * CatomA + CB * CatomB + CC * CatomC + CD * CatomD + CE * CatomE,
    by positivity, fun i => ?_⟩
  have hΩ_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    chartTargetEuclid_isOpen (I := I) (M := M) α
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i‖
    with hRhs_def
  set layerA : EuclN → ℝ := fun y => ∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      (fderiv ℝ (weightedInvGramDerivOnEuclid (I := I) g α a b
            (l (Fin.last m))) y)
          (EuclideanSpace.single b 1) *
        EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M) g r s i α P₀
          (m + 1) (Fin.cons a (Fin.init l)) y with hlayerA_def
  set layerB : EuclN → ℝ := fun y => ∑ a : Fin (Module.finrank ℝ E),
    ∑ b : Fin (Module.finrank ℝ E),
      weightedInvGramDerivOnEuclid (I := I) g α a b (l (Fin.last m)) y *
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α) y with hlayerB_def
  set layerC : EuclN → ℝ := fun y =>
    densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
      EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M) g r s i α P₀
        m (Fin.init l) y with hlayerC_def
  set layerD : EuclN → ℝ := fun y =>
    densityDerivOnEuclid (I := I) g α (l (Fin.last m)) y *
      fChartEffectivePrev i y with hlayerD_def
  set layerE : EuclN → ℝ := fun y =>
    densityOnEuclid (I := I) g α y *
      DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
        (d := Module.finrank ℝ E) 2 (l (Fin.last m))
        (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α) y
    with hlayerE_def
  have h_num_eq : (fun y => EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator (I := I) (M := M)
      g r s i α P₀ m l (fChartEffectivePrev i) y) =
      fun y => layerA y + layerB y - layerC y + layerD y + layerE y := by
    funext y
    show EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator (I := I) (M := M)
        g r s i α P₀ m l (fChartEffectivePrev i) y =
      layerA y + layerB y - layerC y + layerD y + layerE y
    rw [hlayerA_def, hlayerB_def, hlayerC_def, hlayerD_def, hlayerE_def,
      EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator]
  have hA_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerA
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerA_def]
    refine memWkp_finset_sum (d := Module.finrank ℝ E) hΩ_open
      (Finset.univ : Finset (Fin (Module.finrank ℝ E))) _ (fun a _ => ?_)
    refine memWkp_finset_sum (d := Module.finrank ℝ E) hΩ_open
      (Finset.univ : Finset (Fin (Module.finrank ℝ E))) _ (fun b _ => ?_)
    obtain ⟨_Kc_ab, _hKc_ab_nn, hKc_ab⟩ := EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K
      (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.weightedInvGramDerivOnEuclid_fderiv_contDiffOn (I := I) (M := M) g α m l a b)
    exact (hKc_ab _
      (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀
        (m + 1) K (Fin.cons a (Fin.init l)))
      (EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ (m + 1)
        (Fin.cons a (Fin.init l)))).1
  have hB_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerB
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerB_def]
    refine memWkp_finset_sum (d := Module.finrank ℝ E) hΩ_open
      (Finset.univ : Finset (Fin (Module.finrank ℝ E))) _ (fun a _ => ?_)
    refine memWkp_finset_sum (d := Module.finrank ℝ E) hΩ_open
      (Finset.univ : Finset (Fin (Module.finrank ℝ E))) _ (fun b _ => ?_)
    obtain ⟨_Kc_ab, _hKc_ab_nn, hKc_ab⟩ := EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K
      (weightedInvGramDerivOnEuclid_contDiffOn (I := I) g α a b (l (Fin.last m)))
    have h_chosen_mem : MemWkp (d := Module.finrank ℝ E) K 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 b
          (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
          (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀
        (m + 1) (K + 1) (Fin.cons a (Fin.init l))).chosenWeakPartial_mem b
    have h_chosen_ae_zero :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 b
            (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
            (chartTargetEuclid (I := I) (M := M) α)
          =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
      EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
        (I := I) (M := M) α
        (EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ (m + 1)
          (Fin.cons a (Fin.init l))) b
    exact (hKc_ab _ h_chosen_mem h_chosen_ae_zero).1
  have hC_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerC
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerC_def]
    obtain ⟨_Kc, _hKc_nn, hKc⟩ := EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K
      (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
    exact (hKc _
      (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.eigenvectorChartIteratedPartial_memWkp (I := I) (M := M) g r s i α P₀
        m K (Fin.init l))
      (EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.eigenvectorChartIteratedPartial_ae_zero_off_chartPouKernel
        (I := I) (M := M) g r s i α P₀ m (Fin.init l))).1
  have hD_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerD
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerD_def]
    obtain ⟨_Kc, _hKc_nn, hKc⟩ := EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K
      (densityDerivOnEuclid_contDiffOn (I := I) g α (l (Fin.last m)))
    exact (hKc _ (h_prev_mem_K i) (h_prev_zero i)).1
  have hE_mem : MemWkp (d := Module.finrank ℝ E) K 2 layerE
      (chartTargetEuclid (I := I) (M := M) α) := by
    rw [hlayerE_def]
    obtain ⟨_Kc, _hKc_nn, hKc⟩ := EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_wkpNorm_coef_mul_factor_le_uniform
      (I := I) (M := M) α K (densityOnEuclid_contDiffOn (I := I) g α)
    have h_chosen_mem : MemWkp (d := Module.finrank ℝ E) K 2
        (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
          (d := Module.finrank ℝ E) 2 (l (Fin.last m))
          (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α))
        (chartTargetEuclid (I := I) (M := M) α) :=
      (h_prev_mem_succ i).chosenWeakPartial_mem (l (Fin.last m))
    have h_chosen_ae_zero :
        DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
            (d := Module.finrank ℝ E) 2 (l (Fin.last m))
            (fChartEffectivePrev i) (chartTargetEuclid (I := I) (M := M) α)
          =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
      EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.chosenWeakPartialOrZero_ae_zero_off_chartPouKernel_of_ae_zero
        (I := I) (M := M) α (h_prev_zero i) (l (Fin.last m))
    exact (hKc _ h_chosen_mem h_chosen_ae_zero).1
  have hCA_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerA
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CA * CatomA * (i.fst.val)⁻¹ ^ target) * Rhs := hCA i
  have hCB_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerB
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CB * CatomB * (i.fst.val)⁻¹ ^ target) * Rhs := hCB i
  have hCC_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerC
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CC * CatomC * (i.fst.val)⁻¹ ^ target) * Rhs := hCC i
  have hCD_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerD
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CD * CatomD * (i.fst.val)⁻¹ ^ target) * Rhs := hCD i
  have hCE_e : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 layerE
      (chartTargetEuclid (I := I) (M := M) α) ≤
      ENNReal.ofReal (CE * CatomE * (i.fst.val)⁻¹ ^ target) * Rhs := hCE i
  rw [h_num_eq]
  have h_tri := sharp_wkpNorm_add_sub_add_add_le (E := E)
    hΩ_open hA_mem hB_mem hC_mem hD_mem hE_mem
  refine le_trans h_tri ?_
  let μ : ℝ := (i.fst.val)⁻¹ ^ target
  have hμ_nn : 0 ≤ μ :=
    pow_nonneg (le_trans zero_le_one (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.eigen_inv_one_le (I := I) (M := M) g r s i)) _
  let C5 : Fin 5 → ℝ :=
    ![CA * CatomA, CB * CatomB, CC * CatomC, CD * CatomD, CE * CatomE]
  have hC5_nn : ∀ j, 0 ≤ C5 j := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))))
    · exact hCA_prod_nn
    · exact hCB_prod_nn
    · exact hCC_prod_nn
    · exact hCD_prod_nn
    · exact hCE_prod_nn
  let N : (EuclN → ℝ) → ℝ≥0∞ := fun f =>
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 f
      (chartTargetEuclid (I := I) (M := M) α)
  let x5 : Fin 5 → ℝ≥0∞ := ![N layerA, N layerB, N layerC, N layerD, N layerE]
  have hx5 : ∀ j, x5 j ≤ ENNReal.ofReal (C5 j * μ) * Rhs := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
      (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))))
    · simpa only [x5, C5, μ, Matrix.cons_val_zero, Matrix.cons_val_succ] using hCA_e
    · simpa only [x5, C5, μ, Matrix.cons_val_zero, Matrix.cons_val_succ] using hCB_e
    · simpa only [x5, C5, μ, Matrix.cons_val_zero, Matrix.cons_val_succ] using hCC_e
    · simpa only [x5, C5, μ, Matrix.cons_val_zero, Matrix.cons_val_succ] using hCD_e
    · simpa only [x5, C5, μ, Matrix.cons_val_zero, Matrix.cons_val_succ] using hCE_e
  have hsum := sum_le_of_le_ofReal_mul Finset.univ x5 (fun j => C5 j * μ) Rhs
    (fun j _ => mul_nonneg (hC5_nn j) hμ_nn) (fun j _ => hx5 j)
  rw [← Finset.sum_mul] at hsum
  simpa only [x5, C5, N, μ, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, add_assoc] using hsum

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma sharpDiffBdd_recursion_at_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (N eAtomMax : ℕ)
    (H : EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M) g r s α P₀ N)
    (h_atom_bd : ∀ K', K' ≤ N →
      H.eigenvectorExponent K' ≤ eAtomMax ∧ H.highResolventExponent K' ≤ eAtomMax ∧
        H.lowResolventExponent K' ≤ eAtomMax ∧ H.partialExponent K' ≤ eAtomMax ∧
        H.componentExponent K' ≤ eAtomMax ∧ H.crossRightExponent K' ≤ eAtomMax ∧
        H.cutoffExponent K' ≤ eAtomMax) :
    ∀ (m : ℕ) (K : ℕ) (_ : K + m + 1 ≤ N)
      (l : Fin m → Fin (Module.finrank ℝ E)),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
                g r s i α P₀ m l)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (eAtomMax + 1)) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i‖ := by
  classical
  intro m
  induction m with
  | zero =>
      intro K hKN _l
      have hK1_le_N : K + 1 ≤ N := by simpa using hKN
      have hAt := h_atom_bd K (by omega)
      obtain ⟨C, hC_nn, hC_bd⟩ :=
        sharpDiffBdd_level_zero_wkpNorm_at_target (I := I) (M := M)
          g r s α P₀ K N eAtomMax hK1_le_N H
          hAt.1 hAt.2.1 hAt.2.2.1 hAt.2.2.2.1
          hAt.2.2.2.2.1 hAt.2.2.2.2.2.1 hAt.2.2.2.2.2.2
      refine ⟨C, hC_nn, fun i => ?_⟩
      rw [EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff_zero (I := I) (M := M)
        g r s i α P₀ _l]
      exact hC_bd i
  | succ m ih =>
      intro K hKN l
      have hKN_K : K + m + 1 ≤ N := by omega
      have hKN_K1 : (K + 1) + m + 1 ≤ N := by omega
      obtain ⟨C_K, hC_K_nn, hC_K_bd⟩ := ih K hKN_K (Fin.init l)
      obtain ⟨C_K1, hC_K1_nn, hC_K1_bd⟩ := ih (K + 1) hKN_K1 (Fin.init l)
      have hKN_diff : m + 1 + (K + 1) ≤ N := by omega
      have h_prev_mem_succ : ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          MemWkp (d := Module.finrank ℝ E) (K + 1) 2
            (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ m (Fin.init l))
            (chartTargetEuclid (I := I) (M := M) α) := fun i =>
        EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.eigenvectorChartRHSDiff_memWkp_of_sharpWkpBounds (I := I) (M := M) g r s α P₀ N
          H i m (K + 1) hKN_diff (Fin.init l)
      have h_prev_ae_zero : ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M) g r s i α P₀ m
              (Fin.init l)
            =ᵐ[(volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α \
                EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
        fun i =>
          EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.eigenvectorChartRHSDiff_ae_zero_off_chartPouKernel
            (I := I) (M := M) g r s i α P₀ m (Fin.init l)
      have hKN_KmP1 : K + m + 1 ≤ N := hKN_K
      have hAtomA_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
          (a : Fin (Module.finrank ℝ E)),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (H.eigenvectorConstant (K + m + 1) *
              (i.fst.val)⁻¹ ^ (eAtomMax + 1)) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec
                  (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) g r s) i‖ := by
        intro i a
        have h_chart_compact_mem :
            MemWkp (d := Module.finrank ℝ E) (K + (m + 1)) 2
              (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
                g r s i α P₀)
              (chartTargetEuclid (I := I) (M := M) α) :=
          EllipticBridge.EigenvectorWeakSolution.Regularity.eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
            g r s i (K + (m + 1)) α P₀
        have h_bridge :=
          (EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
            (I := I) (M := M) g r s i α P₀ (m + 1) K
            h_chart_compact_mem
            (Fin.cons a (Fin.init l))).2
        refine le_trans h_bridge ?_
        have h_eig := H.eigenvector_bound i (K + (m + 1)) (by omega)
        have h_arith : K + m + 1 = K + (m + 1) := by ring
        rw [h_arith]
        refine le_trans h_eig ?_
        refine mul_le_mul_of_nonneg_right ?_ (zero_le)
        exact EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.ofReal_const_pow_eigen_inv_le
          (I := I) (M := M) g r s i (H.eigenvectorConstant_nonneg _)
          (le_trans (h_atom_bd (K + (m + 1)) (by omega)).1 (Nat.le_succ _))
      have hAtomB_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
          (a b : Fin (Module.finrank ℝ E)),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) 2 b
                (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                  g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l)))
                (chartTargetEuclid (I := I) (M := M) α))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (H.eigenvectorConstant (K + m + 2) *
              (i.fst.val)⁻¹ ^ (eAtomMax + 1)) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec
                  (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) g r s) i‖ := by
        intro i a b
        have h_chosen := wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := Module.finrank ℝ E)
          (p := 2) (Ω := chartTargetEuclid (I := I) (M := M) α) K
          (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))) b
        refine le_trans h_chosen ?_
        have h_chart_compact_mem :
            MemWkp (d := Module.finrank ℝ E) ((K + 1) + (m + 1)) 2
              (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
                g r s i α P₀)
              (chartTargetEuclid (I := I) (M := M) α) :=
          EllipticBridge.EigenvectorWeakSolution.Regularity.eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
            g r s i ((K + 1) + (m + 1)) α P₀
        have h_bridge :=
          (EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
            (I := I) (M := M) g r s i α P₀ (m + 1) (K + 1)
            h_chart_compact_mem
            (Fin.cons a (Fin.init l))).2
        refine le_trans h_bridge ?_
        have h_eig := H.eigenvector_bound i ((K + 1) + (m + 1)) (by omega)
        have h_arith : K + m + 2 = (K + 1) + (m + 1) := by ring
        rw [h_arith]
        refine le_trans h_eig ?_
        refine mul_le_mul_of_nonneg_right ?_ (zero_le)
        exact EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.ofReal_const_pow_eigen_inv_le
          (I := I) (M := M) g r s i (H.eigenvectorConstant_nonneg _)
          (le_trans (h_atom_bd ((K + 1) + (m + 1)) (by omega)).1 (Nat.le_succ _))
      have hAtomC_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ m (Fin.init l))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (H.eigenvectorConstant (K + m) *
              (i.fst.val)⁻¹ ^ (eAtomMax + 1)) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec
                  (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) g r s) i‖ := by
        intro i
        have h_chart_compact_mem :
            MemWkp (d := Module.finrank ℝ E) (K + m) 2
              (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
                g r s i α P₀)
              (chartTargetEuclid (I := I) (M := M) α) :=
          EllipticBridge.EigenvectorWeakSolution.Regularity.eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
            g r s i (K + m) α P₀
        have h_bridge :=
          (EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
            (I := I) (M := M) g r s i α P₀ m K
            h_chart_compact_mem
            (Fin.init l)).2
        refine le_trans h_bridge ?_
        refine le_trans (H.eigenvector_bound i (K + m) (by omega)) ?_
        refine mul_le_mul_of_nonneg_right ?_ (zero_le)
        exact EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Lp.ofReal_const_pow_eigen_inv_le
          (I := I) (M := M) g r s i (H.eigenvectorConstant_nonneg _)
          (le_trans (h_atom_bd (K + m) (by omega)).1 (Nat.le_succ _))
      have hAtomD_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
                g r s i α P₀ m (Fin.init l))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (C_K * (i.fst.val)⁻¹ ^ (eAtomMax + 1)) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec
                  (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) g r s) i‖ := hC_K_bd
      have hAtomE_bd : ∀ (i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (DifferentialGeometry.Analysis.Sobolev.Euclidean.chosenWeakPartialOrZero
                (d := Module.finrank ℝ E) 2 (l (Fin.last m))
                (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
                  g r s i α P₀ m (Fin.init l))
                (chartTargetEuclid (I := I) (M := M) α))
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (C_K1 * (i.fst.val)⁻¹ ^ (eAtomMax + 1)) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec
                  (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator
                    (I := I) (M := M) g r s) i‖ := by
        intro i
        have h_chosen := wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := Module.finrank ℝ E)
          (p := 2) (Ω := chartTargetEuclid (I := I) (M := M) α) K
          (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m (Fin.init l)) (l (Fin.last m))
        exact le_trans h_chosen (hC_K1_bd i)
      obtain ⟨Cnum, hCnum_nn, hCnum_bd⟩ :=
        eigenvectorChartRHSDiffNumerator_wkpNorm_le_chartcpt_at_target
          (I := I) (M := M) g r s α P₀ m K (eAtomMax + 1) l
          (fun i => EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (H.eigenvectorConstant (K + m + 1)) (H.eigenvectorConstant_nonneg _) hAtomA_bd
          (H.eigenvectorConstant (K + m + 2)) (H.eigenvectorConstant_nonneg _) hAtomB_bd
          (H.eigenvectorConstant (K + m)) (H.eigenvectorConstant_nonneg _) hAtomC_bd
          C_K hC_K_nn hAtomD_bd
          C_K1 hC_K1_nn hAtomE_bd
          h_prev_mem_succ h_prev_ae_zero
      obtain ⟨Cden, hCden_nn, hCden_bd⟩ :=
        EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharp_wkpNorm_coef_mul_factor_le_uniform (I := I) (M := M) α K
          (one_div_densityOnEuclid_contDiffOn
            (I := I) (M := M) g α)
      refine ⟨Cden * Cnum, mul_nonneg hCden_nn hCnum_nn, fun i => ?_⟩
      set numFun : EuclN → ℝ :=
        EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiffNumerator (I := I) (M := M)
          g r s i α P₀ m l
          (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m (Fin.init l)) with hnumFun_def
      set Q : EuclN → ℝ := fun y =>
        (1 / densityOnEuclid (I := I) g α y) * numFun y with hQ_def
      have h_num_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 numFun
          (chartTargetEuclid (I := I) (M := M) α) := by
        rw [hnumFun_def]
        refine EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.eigenvectorChartRHSDiffNumerator_memWkp_of_iter
          (I := I) (M := M) g r s i α P₀ m K l ?_ ?_ ?_
        · intro j idx
          have h_chart_compact_mem :
              MemWkp (d := Module.finrank ℝ E) ((2 + K) + j) 2
                (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
                  g r s i α P₀)
                (chartTargetEuclid (I := I) (M := M) α) :=
            EllipticBridge.EigenvectorWeakSolution.Regularity.eigenvector_chartComponent_memWkp_arbitrary (I := I) (M := M)
              g r s i ((2 + K) + j) α P₀
          exact (EllipticBridge.EigenvectorWeakSolution.IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
            (I := I) (M := M) g r s i α P₀ j (2 + K)
            h_chart_compact_mem idx).1
        · exact h_prev_mem_succ i
        · exact h_prev_ae_zero i
      have h_num_ae_zero :
          numFun =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α)]
            (fun _ : EuclN => (0 : ℝ)) := by
        rw [hnumFun_def]
        exact EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.eigenvectorChartRHSDiffNumerator_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ m l (h_prev_ae_zero i)
      have h_Q_props := hCden_bd numFun h_num_memWkp h_num_ae_zero
      have h_Q_bd : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Q
            (chartTargetEuclid (I := I) (M := M) α) ≤
          ENNReal.ofReal Cden *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 numFun
              (chartTargetEuclid (I := I) (M := M) α) := h_Q_props.2
      have h_Q_ae_zero : Q =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α)]
          (fun _ : EuclN => (0 : ℝ)) := by
        filter_upwards [h_num_ae_zero] with y hy
        rw [hQ_def]
        simp [hy]
      have h_diff_eq : EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
          g r s i α P₀ (m + 1) l =
          Set.indicator (EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α) Q := by
        rw [EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff_succ]
        funext y
        rw [hQ_def, hnumFun_def]
        rcases Classical.em (y ∈ EllipticBridge.EigenvectorWeakSolution.chartPouKernel (I := I) (M := M) α) with
          h_mem | h_mem
        · rw [Set.indicator_of_mem h_mem, Set.indicator_of_mem h_mem,
            one_div, mul_comm, ← div_eq_mul_inv]
        · rw [Set.indicator_of_notMem h_mem, Set.indicator_of_notMem h_mem]
      rw [h_diff_eq]
      have h_strip := EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharpDiff_wkpNorm_indicator_eq (I := I) (M := M) α K
        (Q := Q) h_Q_ae_zero
      rw [h_strip]
      have hCnum_bd_i : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 numFun
            (chartTargetEuclid (I := I) (M := M) α) ≤
          ENNReal.ofReal (Cnum * (i.fst.val)⁻¹ ^ (eAtomMax + 1)) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
        rw [hnumFun_def]
        exact hCnum_bd i
      refine le_trans h_Q_bd ?_
      refine le_trans (mul_le_mul' (le_refl _) hCnum_bd_i) ?_
      have hμ_inv_pow_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ (eAtomMax + 1) := by
        exact pow_nonneg (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.sharpDiff_eigen_inv_nn
          (I := I) (M := M) g r s i) _
      rw [show ENNReal.ofReal (Cnum * (i.fst.val)⁻¹ ^ (eAtomMax + 1)) =
          ENNReal.ofReal Cnum * ENNReal.ofReal ((i.fst.val)⁻¹ ^ (eAtomMax + 1))
          from ENNReal.ofReal_mul hCnum_nn]
      rw [show ENNReal.ofReal (Cden * Cnum * (i.fst.val)⁻¹ ^ (eAtomMax + 1)) =
          ENNReal.ofReal Cden * ENNReal.ofReal Cnum *
            ENNReal.ofReal ((i.fst.val)⁻¹ ^ (eAtomMax + 1)) by
        rw [ENNReal.ofReal_mul (mul_nonneg hCden_nn hCnum_nn),
          ENNReal.ofReal_mul hCden_nn]]
      ring_nf
      exact le_refl _

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiff_wkpNorm_le_chartcpt_sharp_bdd_explicit
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E))
    (H : EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M) g r s α P₀ (K + m + 1))
    (eAtomMax : ℕ)
    (h_eAtomMax_ge : ∀ K', K' ≤ K + m + 1 →
      H.eigenvectorExponent K' ≤ eAtomMax ∧ H.highResolventExponent K' ≤ eAtomMax ∧
        H.lowResolventExponent K' ≤ eAtomMax ∧ H.partialExponent K' ≤ eAtomMax ∧
        H.componentExponent K' ≤ eAtomMax ∧ H.crossRightExponent K' ≤ eAtomMax ∧
        H.cutoffExponent K' ≤ eAtomMax) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ i : EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ m l)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ (eAtomMax + 1)) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ :=
  sharpDiffBdd_recursion_at_target (I := I) (M := M) g r s α P₀
    (K + m + 1) eAtomMax H h_eAtomMax_ge m K (le_refl _) l




end DifferentialGeometry.Analysis.Spectral.Tensor
