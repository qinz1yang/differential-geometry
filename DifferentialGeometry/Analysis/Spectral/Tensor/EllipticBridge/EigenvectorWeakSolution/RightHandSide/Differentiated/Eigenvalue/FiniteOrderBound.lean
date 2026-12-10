module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.SharpDiffIndicator
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Sobolev.Bounds
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue.NumeratorBound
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
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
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
open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]


open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma rhsZeroAggregate_sum_const_bound {ι : Type*}
    (s : Finset ι) (f : ι → ℝ≥0∞) (C : ℝ) (R : ℝ≥0∞)
    (hC : 0 ≤ C) (hf : ∀ j ∈ s, f j ≤ ENNReal.ofReal C * R) :
    ∑ j ∈ s, f j ≤ ENNReal.ofReal ((s.card : ℝ) * C) * R := by
  classical
  have h := DifferentialGeometry.Analysis.Estimates.finset_sum_le_of_le_ofReal_mul_pow_inv
    (μ := 1) (by norm_num) le_rfl
    (fun j : {j // j ∈ s} => f j.1) (fun _ => C) (fun _ => 0) R
    (fun _ => hC) (fun j => by simpa using hf j.1 j.2)
  simpa [Finset.sum_attach, Finset.sum_const, nsmul_eq_mul] using h

private lemma rhsZeroAggregate_sum_fintype_bound {ι : Type*} [Fintype ι]
    (f : ι → ℝ≥0∞) (C : ℝ) (R : ℝ≥0∞)
    (hC : 0 ≤ C) (hf : ∀ j, f j ≤ ENNReal.ofReal C * R) :
    ∑ j, f j ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * C) * R := by
  classical
  have h := DifferentialGeometry.Analysis.Estimates.finset_sum_le_of_le_ofReal_mul_pow_inv
    (μ := 1) (by norm_num) le_rfl f (fun _ => C) (fun _ => 0) R
    (fun _ => hC) (fun j => by simpa using hf j)
  simpa [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using h

section MainResults

open DifferentialGeometry.Analysis.Spectral in
structure EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (N : ℕ) where
  resolventComponentRegularity : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ)
    (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
    K' ≤ N →
    MemWkp (d := Module.finrank ℝ E) K' 2
      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
          EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β)
  eigenvectorConstant : ℕ → ℝ
  eigenvectorExponent : ℕ → ℕ
  eigenvectorConstant_nonneg : ∀ K', 0 ≤ eigenvectorConstant K'
  eigenvector_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ),
    K' ≤ N →
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
        (Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (eigenvectorConstant K' * (i.fst.val)⁻¹ ^ (eigenvectorExponent K')) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
  highResolventConstant : ℕ → ℝ
  highResolventExponent : ℕ → ℕ
  highResolventConstant_nonneg : ∀ K', 0 ≤ highResolventConstant K'
  highResolvent_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
    K' + 1 ≤ N →
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
            EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)
      ≤ ENNReal.ofReal (highResolventConstant K' * (i.fst.val)⁻¹ ^ (highResolventExponent K')) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
  lowResolventConstant : ℕ → ℝ
  lowResolventExponent : ℕ → ℕ
  lowResolventConstant_nonneg : ∀ K', 0 ≤ lowResolventConstant K'
  lowResolvent_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
    K' ≤ N →
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
            EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)
      ≤ ENNReal.ofReal (lowResolventConstant K' * (i.fst.val)⁻¹ ^ (lowResolventExponent K')) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
  partialConstant : ℕ → ℝ
  partialExponent : ℕ → ℕ
  partialConstant_nonneg : ∀ K', 0 ≤ partialConstant K'
  partial_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (k : Fin (Module.finrank ℝ E)) (K' : ℕ),
    K' + 1 ≤ N →
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
        (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
            g r s i α P k :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (partialConstant K' * (i.fst.val)⁻¹ ^ (partialExponent K')) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
  componentConstant : ℕ → ℝ
  componentExponent : ℕ → ℕ
  componentConstant_nonneg : ∀ K', 0 ≤ componentConstant K'
  component_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (p : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
    K' ≤ N →
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
        (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
            g r s i α p :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (componentConstant K' * (i.fst.val)⁻¹ ^ (componentExponent K')) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
  crossRightConstant : ℕ → ℝ
  crossRightExponent : ℕ → ℕ
  crossRightConstant_nonneg : ∀ K', 0 ≤ crossRightConstant K'
  crossRight_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K' : ℕ),
    K' ≤ N →
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
        (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M)
            g r s i α P :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (crossRightConstant K' * (i.fst.val)⁻¹ ^ (crossRightExponent K')) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
  cutoffConstant : ℕ → ℝ
  cutoffExponent : ℕ → ℕ
  cutoffConstant_nonneg : ∀ K', 0 ≤ cutoffConstant K'
  cutoff_bound : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (l : Fin (Module.finrank ℝ E)) (K' : ℕ),
    K' + 1 ≤ N →
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
        (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
            g r s i α P l :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) :
            EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal (cutoffConstant K' * (i.fst.val)⁻¹ ^ (cutoffExponent K')) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma eigenvectorChartRHSDiff_memWkp_of_sharpWkpBounds
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (N : ℕ)
    (H : EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M) g r s α P₀ N)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (m K' : ℕ) (hN : m + 1 + K' ≤ N) (l : Fin m → Fin (Module.finrank ℝ E)) :
    MemWkp (d := Module.finrank ℝ E) K' 2
      (eigenvectorChartRHSDiff (I := I) (M := M) g r s i α P₀ m l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  Sobolev.eigenvectorChartRHSDiff_memWkp (I := I) (M := M) g r s i α P₀
    m K' l (fun β Q => H.resolventComponentRegularity i (m + 1 + K') β Q hN)

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma rhsZeroAggregate_le_energy_perK_bdd
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K N : ℕ)
    (hKN : K + 1 ≤ N)
    (H : EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M) g r s α P₀ N) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        Sobolev.rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  have hK_le_N : K ≤ N := by omega
  set Cqtot : ℝ := (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * H.highResolventConstant K
    with hCqtot_def
  set Cmid_α : ℝ := (ChartTransition.transportChartCenters (I := I) (M := M) α).sum fun β =>
        Cqtot + ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot
    with hCmid_α_def
  set Clow_α : ℝ :=
    ((ChartTransition.transportChartCenters (I := I) (M := M) α).card : ℝ) *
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
  set e_max : ℕ :=
    max (max (max (max (max (max (max
      (H.eigenvectorExponent K) (H.highResolventExponent K)) (H.highResolventExponent (K + 1))) (H.lowResolventExponent K)) (H.partialExponent K))
      (H.componentExponent K)) (H.crossRightExponent K)) (H.cutoffExponent K) with he_max_def
  have hCqtot_nn : 0 ≤ Cqtot := by
    have : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact Nat.cast_nonneg _
    exact mul_nonneg this (H.highResolventConstant_nonneg K)
  have hCmid_α_nn : 0 ≤ Cmid_α := by
    refine Finset.sum_nonneg (fun β _ => ?_)
    have h1 : (0 : ℝ) ≤ ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) := by
      exact Nat.cast_nonneg _
    exact add_nonneg hCqtot_nn (mul_nonneg h1 hCqtot_nn)
  have hClow_α_nn : 0 ≤ Clow_α := by
    have hT : (0 : ℝ) ≤ ((ChartTransition.transportChartCenters (I := I) (M := M) α).card : ℝ) := by
      exact Nat.cast_nonneg _
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact Nat.cast_nonneg _
    exact mul_nonneg hT (mul_nonneg hQ (H.lowResolventConstant_nonneg K))
  have hCpar'_nn : 0 ≤ partialConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact Nat.cast_nonneg _
    have hk : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
      exact Nat.cast_nonneg _
    exact mul_nonneg hQ (mul_nonneg hk (H.partialConstant_nonneg K))
  have hCcom'_nn : 0 ≤ componentConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact Nat.cast_nonneg _
    exact mul_nonneg hQ (H.componentConstant_nonneg K)
  have hCcR'_nn : 0 ≤ crossRightConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact Nat.cast_nonneg _
    exact mul_nonneg hQ (H.crossRightConstant_nonneg K)
  have hCcut'_nn : 0 ≤ cutoffConstant' := by
    have hQ : (0 : ℝ) ≤ (Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) := by
      exact Nat.cast_nonneg _
    have hk : (0 : ℝ) ≤ (Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) := by
      exact Nat.cast_nonneg _
    exact mul_nonneg hQ (mul_nonneg hk (H.cutoffConstant_nonneg K))
  have hCagg_nn : 0 ≤ Cagg := by
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg ?_ hCmid_α_nn) hClow_α_nn) hCpar'_nn) hCcom'_nn) hCcR'_nn) hCcut'_nn
    exact H.eigenvectorConstant_nonneg K
  refine ⟨Cagg, e_max, hCagg_nn, fun i => ?_⟩
  have hvec_norm : ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i‖
      = 1 :=
    (Spectrum.tensorResolventEigenbasisVec_orthonormal (I := I) (M := M)
      (g := g) (r := r) (s := s)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s)).norm_eq_one i
  have hμ_unit : i.fst.val ∈ Set.Ioc (0 : ℝ) 1 :=
    Spectrum.tensorResolvent_eigenvalue_mem_unit_interval (I := I) (M := M) g r s
      (Spectrum.tensorResolventEigenbasisVec_mem (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i)
      (by
        intro h_zero
        rw [h_zero, norm_zero] at hvec_norm
        exact one_ne_zero hvec_norm.symm)
  have hμ_pos : 0 < i.fst.val := hμ_unit.1
  have hμ_le_one : i.fst.val ≤ 1 := hμ_unit.2
  have hμ_inv_ge_one : (1 : ℝ) ≤ (i.fst.val)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hμ_pos]; simpa using hμ_le_one
  have hEig_le : H.eigenvectorExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_left _ _
  have hResH_le : H.highResolventExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hResL_le : H.lowResolventExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hPar_le : H.partialExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); refine le_trans ?_ (le_max_left _ _)
    exact le_max_right _ _
  have hCom_le : H.componentExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hCcR_le : H.crossRightExponent K ≤ e_max := by
    refine le_trans ?_ (le_max_left _ _); exact le_max_right _ _
  have hCcut_le : H.cutoffExponent K ≤ e_max := le_max_right _ _
  have hpow_dom : ∀ a, a ≤ e_max → (i.fst.val)⁻¹ ^ a ≤ (i.fst.val)⁻¹ ^ e_max :=
    fun _a ha => pow_le_pow_right₀ hμ_inv_ge_one ha
  set Rhs : ℝ≥0∞ := ENNReal.ofReal
      ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i‖ with hRhs_def
  set Rhs_effective : ℝ≥0∞ := ENNReal.ofReal ((i.fst.val)⁻¹ ^ e_max) * Rhs
    with hRhs_effective_def
  have h_bridge : ∀ (w : ℝ≥0∞) (Cval : ℝ) (a : ℕ),
      0 ≤ Cval → a ≤ e_max →
      w ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ a) * Rhs →
      w ≤ ENNReal.ofReal Cval * Rhs_effective := by
    intro w Cval a hCval_nn ha hw
    have hpow_le : (i.fst.val)⁻¹ ^ a ≤ (i.fst.val)⁻¹ ^ e_max := hpow_dom a ha
    have hCmul_le : Cval * (i.fst.val)⁻¹ ^ a ≤ Cval * (i.fst.val)⁻¹ ^ e_max :=
      mul_le_mul_of_nonneg_left hpow_le hCval_nn
    have h_eNN_le : ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ a)
          ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_max) :=
      ENNReal.ofReal_le_ofReal hCmul_le
    have h_step : w ≤ ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_max) * Rhs := by
      refine hw.trans ?_
      exact mul_le_mul_of_nonneg_right h_eNN_le (by exact zero_le)
    have h_rw : ENNReal.ofReal (Cval * (i.fst.val)⁻¹ ^ e_max) * Rhs
          = ENNReal.ofReal Cval * Rhs_effective := by
      rw [hRhs_effective_def, ENNReal.ofReal_mul hCval_nn, mul_assoc]
    exact h_step.trans_eq h_rw
  have hS1 :
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
          (Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (H.eigenvectorConstant K) * Rhs_effective :=
    h_bridge _ (H.eigenvectorConstant K) (H.eigenvectorExponent K) (H.eigenvectorConstant_nonneg K) hEig_le
      (H.eigenvector_bound i K hK_le_N)
  let highNorm (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K + 1) 2
      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
          EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β)
  have hhigh : ∀ β, (∑ Q, highNorm β Q) ≤ ENNReal.ofReal Cqtot * Rhs_effective := by
    intro β
    exact rhsZeroAggregate_sum_fintype_bound (highNorm β)
      (H.highResolventConstant K) Rhs_effective (H.highResolventConstant_nonneg K)
      (fun Q => h_bridge _ _ _ (H.highResolventConstant_nonneg K) hResH_le
        (H.highResolvent_bound i β Q K hKN))
  have hS2 :
      (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α,
        ((∑ Q, highNorm β Q) +
          ∑ β' ∈ ChartTransition.transportChartCenters (I := I) (M := M) β,
            ∑ Q, highNorm β' Q))
        ≤ ENNReal.ofReal Cmid_α * Rhs_effective := by
    apply sum_le_of_le_ofReal_mul
      (ChartTransition.transportChartCenters (I := I) (M := M) α)
      (fun β => (∑ Q, highNorm β Q) +
        ∑ β' ∈ ChartTransition.transportChartCenters (I := I) (M := M) β, ∑ Q, highNorm β' Q)
      (fun β => Cqtot + ((ChartTransition.transportChartCenters (I := I) (M := M) β).card : ℝ) * Cqtot)
      Rhs_effective
    · intro β _
      exact add_nonneg hCqtot_nn (mul_nonneg (Nat.cast_nonneg _) hCqtot_nn)
    · intro β _
      have h_nested := rhsZeroAggregate_sum_const_bound
        (ChartTransition.transportChartCenters (I := I) (M := M) β)
        (fun β' => ∑ Q, highNorm β' Q) Cqtot Rhs_effective hCqtot_nn
        (fun β' _ => hhigh β')
      refine (add_le_add (hhigh β) h_nested).trans_eq ?_
      rw [ENNReal.ofReal_add hCqtot_nn (mul_nonneg (Nat.cast_nonneg _) hCqtot_nn),
        add_mul]
  let lowNorm (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
            (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
          β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
          EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) β)
  have hS3 :
      (∑ β ∈ ChartTransition.transportChartCenters (I := I) (M := M) α, ∑ Q, lowNorm β Q)
        ≤ ENNReal.ofReal Clow_α * Rhs_effective := by
    apply rhsZeroAggregate_sum_const_bound
      (ChartTransition.transportChartCenters (I := I) (M := M) α) (fun β => ∑ Q, lowNorm β Q)
      ((Fintype.card (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ) * H.lowResolventConstant K)
      Rhs_effective (mul_nonneg (Nat.cast_nonneg _) (H.lowResolventConstant_nonneg K))
    intro β _
    exact rhsZeroAggregate_sum_fintype_bound (lowNorm β)
      (H.lowResolventConstant K) Rhs_effective (H.lowResolventConstant_nonneg K)
      (fun Q => h_bridge _ _ _ (H.lowResolventConstant_nonneg K) hResL_le
        (H.lowResolvent_bound i β Q K hK_le_N))
  let partialNorm (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
      (k : Fin (Module.finrank ℝ E)) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M) g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
  have hS4 : (∑ P, ∑ k, partialNorm P k) ≤
      ENNReal.ofReal partialConstant' * Rhs_effective := by
    apply rhsZeroAggregate_sum_fintype_bound (fun P => ∑ k, partialNorm P k)
      ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * H.partialConstant K)
      Rhs_effective (mul_nonneg (Nat.cast_nonneg _) (H.partialConstant_nonneg K))
    intro P
    exact rhsZeroAggregate_sum_fintype_bound (partialNorm P)
      (H.partialConstant K) Rhs_effective (H.partialConstant_nonneg K)
      (fun k => h_bridge _ _ _ (H.partialConstant_nonneg K) hPar_le
        (H.partial_bound i P k K hKN))
  let componentNorm (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M) g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
  have hS5 : (∑ P, componentNorm P) ≤
      ENNReal.ofReal componentConstant' * Rhs_effective :=
    rhsZeroAggregate_sum_fintype_bound componentNorm
      (H.componentConstant K) Rhs_effective (H.componentConstant_nonneg K)
      (fun P => h_bridge _ _ _ (H.componentConstant_nonneg K) hCom_le
        (H.component_bound i P K hK_le_N))
  let crossRightNorm (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((EigenvectorWeakSolution.Cross.crossRightLimitComponent (I := I) (M := M) g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
  have hS6 : (∑ P, crossRightNorm P) ≤
      ENNReal.ofReal crossRightConstant' * Rhs_effective :=
    rhsZeroAggregate_sum_fintype_bound crossRightNorm
      (H.crossRightConstant K) Rhs_effective (H.crossRightConstant_nonneg K)
      (fun P => h_bridge _ _ _ (H.crossRightConstant_nonneg K) hCcR_le
        (H.crossRight_bound i P K hK_le_N))
  let cutoffNorm (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
      (l : Fin (Module.finrank ℝ E)) : ℝ≥0∞ :=
    iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
      (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M) g r s i α P l :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      (chartTargetEuclid (I := I) (M := M) α)
  have hS7 : (∑ P, ∑ l, cutoffNorm P l) ≤
      ENNReal.ofReal cutoffConstant' * Rhs_effective := by
    apply rhsZeroAggregate_sum_fintype_bound (fun P => ∑ l, cutoffNorm P l)
      ((Fintype.card (Fin (Module.finrank ℝ E)) : ℝ) * H.cutoffConstant K)
      Rhs_effective (mul_nonneg (Nat.cast_nonneg _) (H.cutoffConstant_nonneg K))
    intro P
    exact rhsZeroAggregate_sum_fintype_bound (cutoffNorm P)
      (H.cutoffConstant K) Rhs_effective (H.cutoffConstant_nonneg K)
      (fun l => h_bridge _ _ _ (H.cutoffConstant_nonneg K) hCcut_le
        (H.cutoff_bound i P l K hKN))
  rw [Sobolev.rhsZeroAggregate]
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
  have h_sum_bound := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hS1 hS2) hS3) hS4) hS5) hS6) hS7
  refine h_sum_bound.trans (le_of_eq ?_)
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul, ← add_mul,
    ← h_expand, hRhs_effective_def, ← mul_assoc, ← ENNReal.ofReal_mul hCagg_nn]

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma sharpDiffBdd_level_zero_wkpNorm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (K N : ℕ)
    (hKN : K + 1 ≤ N)
    (H : EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M) g r s α P₀ N) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  obtain ⟨Cagg, eAgg, hCagg_nn, hCagg_bd⟩ :=
    rhsZeroAggregate_le_energy_perK_bdd (I := I) (M := M)
      g r s α P₀ K N hKN H
  have h_pou : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
      (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemWkp (d := Module.finrank ℝ E) (K + 1) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β) := fun i β Q =>
    H.resolventComponentRegularity i (K + 1) β Q hKN
  obtain ⟨Cmu, hCmu_nn, hCmu_bd⟩ :=
    Chart.Sobolev.eigenvectorChartRHS_wkpNorm_le_uniform (I := I) (M := M)
      g r s α P₀ K h_pou
  refine ⟨Cmu * Cagg, eAgg + 1, mul_nonneg hCmu_nn hCagg_nn, fun i => ?_⟩
  have hμ_inv_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ :=
    sharpDiff_eigen_inv_nn (I := I) (M := M) g r s i
  have hμ_inv_pow_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ eAgg :=
    pow_nonneg hμ_inv_nn _
  have hCmu_aux := hCmu_bd i
  have hCagg_aux := hCagg_bd i
  change iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
        (Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α)
      ≤ ENNReal.ofReal ((i.fst.val)⁻¹ * Cmu) *
        Sobolev.rhsZeroAggregate (I := I) (M := M) g r s i α P₀ K
        at hCmu_aux
  refine le_trans hCmu_aux ?_
  refine le_trans (mul_le_mul' (le_refl _) hCagg_aux) ?_
  rw [show ENNReal.ofReal ((i.fst.val)⁻¹ * Cmu) =
      ENNReal.ofReal (i.fst.val)⁻¹ * ENNReal.ofReal Cmu from
    ENNReal.ofReal_mul hμ_inv_nn]
  rw [show ENNReal.ofReal (Cagg * (i.fst.val)⁻¹ ^ eAgg) =
      ENNReal.ofReal Cagg * ENNReal.ofReal ((i.fst.val)⁻¹ ^ eAgg) from
    ENNReal.ofReal_mul hCagg_nn]
  rw [show ENNReal.ofReal (Cmu * Cagg * (i.fst.val)⁻¹ ^ (eAgg + 1)) =
      ENNReal.ofReal Cmu * ENNReal.ofReal Cagg *
        ENNReal.ofReal ((i.fst.val)⁻¹ ^ eAgg) * ENNReal.ofReal (i.fst.val)⁻¹ by
    rw [show Cmu * Cagg * (i.fst.val)⁻¹ ^ (eAgg + 1) =
        Cmu * Cagg * (i.fst.val)⁻¹ ^ eAgg * (i.fst.val)⁻¹ from by ring,
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCmu_nn hCagg_nn) hμ_inv_pow_nn),
      ENNReal.ofReal_mul (mul_nonneg hCmu_nn hCagg_nn),
      ENNReal.ofReal_mul hCmu_nn]]
  ring_nf
  exact le_refl _

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
private lemma sharpDiffBdd_recursion
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (N : ℕ)
    (H : EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M) g r s α P₀ N) :
    ∀ (m : ℕ) (K : ℕ) (_ : K + m + 1 ≤ N)
      (l : Fin m → Fin (Module.finrank ℝ E)),
      ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
        ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
              (eigenvectorChartRHSDiff (I := I) (M := M)
                g r s i α P₀ m l)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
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
      obtain ⟨C, e, hC_nn, hC_bd⟩ :=
        sharpDiffBdd_level_zero_wkpNorm (I := I) (M := M)
          g r s α P₀ K N hK1_le_N H
      refine ⟨C, e, hC_nn, fun i => ?_⟩
      have h_eq : eigenvectorChartRHSDiff (I := I) (M := M)
          g r s i α P₀ 0 _l =
          Chart.eigenvectorChartRHS (I := I) (M := M) g r s i α P₀ :=
        eigenvectorChartRHSDiff_zero (I := I) (M := M)
          g r s i α P₀ _l
      rw [h_eq]
      exact hC_bd i
  | succ m ih =>
      intro K hKN l
      let R (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (C : ℝ) (e : ℕ) : ℝ≥0∞ :=
        ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s) i‖
      have hKN_K : K + m + 1 ≤ N := by omega
      have hKN_K1 : (K + 1) + m + 1 ≤ N := by omega
      obtain ⟨C_K, e_K, hC_K_nn, hC_K_bd⟩ := ih K hKN_K (Fin.init l)
      obtain ⟨C_K1, e_K1, hC_K1_nn, hC_K1_bd⟩ := ih (K + 1) hKN_K1 (Fin.init l)
      have hKN_diff : m + 1 + (K + 1) ≤ N := by omega
      have h_prev_mem_succ : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          MemWkp (d := Module.finrank ℝ E) (K + 1) 2
            (eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ m (Fin.init l))
            (chartTargetEuclid (I := I) (M := M) α) := fun i =>
        eigenvectorChartRHSDiff_memWkp_of_sharpWkpBounds (I := I) (M := M) g r s α P₀ N H i
          m (K + 1) hKN_diff (Fin.init l)
      have h_prev_ae_zero : ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
          eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ m (Fin.init l)
            =ᵐ[(volume : Measure EuclN).restrict
              (chartTargetEuclid (I := I) (M := M) α \
                chartPouKernel (I := I) (M := M) α)] (fun _ => (0 : ℝ)) :=
        fun i =>
          IteratedRegularity.eigenvectorChartRHSDiff_ae_zero_off_chartPouKernel
            (I := I) (M := M) g r s i α P₀ m (Fin.init l)
      have hKN_KmP1 : K + m + 1 ≤ N := hKN_K
      obtain ⟨Cnum, eNum, hCnum_nn, hCnum_bd⟩ :=
        eigenvectorChartRHSDiffNumerator_wkpNorm_le_chartcpt_sharp
          (I := I) (M := M) g r s α P₀ m K l
          (fun i => eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m (Fin.init l))
          (H.eigenvectorConstant (K + m + 1)) (H.eigenvectorExponent (K + m + 1)) (H.eigenvectorConstant_nonneg _) (by
            intro i a
            have h_chart_compact_mem :
                MemWkp (d := Module.finrank ℝ E) (K + (m + 1)) 2
                  (Chart.eigenvectorChartComponentFun (I := I) (M := M)
                    g r s i α P₀)
                  (chartTargetEuclid (I := I) (M := M) α) :=
              Regularity.eigenvector_chartComponent_memWkp_arbitrary
                (I := I) (M := M) g r s i (K + (m + 1)) α P₀
            have h_bridge :=
              (IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
                (I := I) (M := M) g r s i α P₀ (m + 1) K
                h_chart_compact_mem
                (Fin.cons a (Fin.init l))).2
            refine le_trans h_bridge ?_
            have h_eig := H.eigenvector_bound i (K + (m + 1)) (by omega)
            have h_arith : K + m + 1 = K + (m + 1) := by ring
            rw [h_arith]
            exact h_eig
          )
          (H.eigenvectorConstant (K + m + 2)) (H.eigenvectorExponent (K + m + 2)) (H.eigenvectorConstant_nonneg _) (by
            intro i a b
            have h_chosen := wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := Module.finrank ℝ E)
              (p := 2) (Ω := chartTargetEuclid (I := I) (M := M) α) K
              (eigenvectorChartIteratedPartial (I := I) (M := M)
                g r s i α P₀ (m + 1) (Fin.cons a (Fin.init l))) b
            refine le_trans h_chosen ?_
            have h_chart_compact_mem :
                MemWkp (d := Module.finrank ℝ E) ((K + 1) + (m + 1)) 2
                  (Chart.eigenvectorChartComponentFun (I := I) (M := M)
                    g r s i α P₀)
                  (chartTargetEuclid (I := I) (M := M) α) :=
              Regularity.eigenvector_chartComponent_memWkp_arbitrary
                (I := I) (M := M) g r s i ((K + 1) + (m + 1)) α P₀
            have h_bridge :=
              (IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
                (I := I) (M := M) g r s i α P₀ (m + 1) (K + 1)
                h_chart_compact_mem
                (Fin.cons a (Fin.init l))).2
            refine le_trans h_bridge ?_
            have h_eig := H.eigenvector_bound i ((K + 1) + (m + 1)) (by omega)
            have h_arith : K + m + 2 = (K + 1) + (m + 1) := by ring
            rw [h_arith]
            exact h_eig
          )
          (H.eigenvectorConstant (K + m)) (H.eigenvectorExponent (K + m)) (H.eigenvectorConstant_nonneg _) (by
            intro i
            have h_chart_compact_mem :
                MemWkp (d := Module.finrank ℝ E) (K + m) 2
                  (Chart.eigenvectorChartComponentFun (I := I) (M := M)
                    g r s i α P₀)
                  (chartTargetEuclid (I := I) (M := M) α) :=
              Regularity.eigenvector_chartComponent_memWkp_arbitrary
                (I := I) (M := M) g r s i (K + m) α P₀
            have h_bridge :=
              (IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
                (I := I) (M := M) g r s i α P₀ m K
                h_chart_compact_mem
                (Fin.init l)).2
            refine le_trans h_bridge ?_
            exact H.eigenvector_bound i (K + m) (by omega)
          )
          C_K e_K hC_K_nn hC_K_bd
          C_K1 e_K1 hC_K1_nn (by
            intro i
            have h_chosen := wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := Module.finrank ℝ E)
              (p := 2) (Ω := chartTargetEuclid (I := I) (M := M) α) K
              (eigenvectorChartRHSDiff (I := I) (M := M)
                g r s i α P₀ m (Fin.init l)) (l (Fin.last m))
            exact le_trans h_chosen (hC_K1_bd i)
          )
          h_prev_mem_succ h_prev_ae_zero
      obtain ⟨Cden, hCden_nn, hCden_bd⟩ :=
        sharp_wkpNorm_coef_mul_factor_le_uniform (I := I) (M := M) α K
          (one_div_densityOnEuclid_contDiffOn
            (I := I) (M := M) g α)
      refine ⟨Cden * Cnum, eNum, mul_nonneg hCden_nn hCnum_nn, fun i => ?_⟩
      set numFun : EuclN → ℝ :=
        eigenvectorChartRHSDiffNumerator (I := I) (M := M)
          g r s i α P₀ m l
          (eigenvectorChartRHSDiff (I := I) (M := M)
            g r s i α P₀ m (Fin.init l)) with hnumFun_def
      set Q : EuclN → ℝ := fun y =>
        (1 / densityOnEuclid (I := I) g α y) * numFun y with hQ_def
      have h_num_memWkp : MemWkp (d := Module.finrank ℝ E) K 2 numFun
          (chartTargetEuclid (I := I) (M := M) α) := by
        rw [hnumFun_def]
        refine Sobolev.eigenvectorChartRHSDiffNumerator_memWkp_of_iter
          (I := I) (M := M) g r s i α P₀ m K l ?_ ?_ ?_
        · intro j idx
          have h_chart_compact_mem :
              MemWkp (d := Module.finrank ℝ E) ((2 + K) + j) 2
                (Chart.eigenvectorChartComponentFun (I := I) (M := M)
                  g r s i α P₀)
                (chartTargetEuclid (I := I) (M := M) α) :=
            Regularity.eigenvector_chartComponent_memWkp_arbitrary
              (I := I) (M := M) g r s i ((2 + K) + j) α P₀
          exact (IteratedRegularity.eigenvectorChartIteratedPartial_wkpNorm_le_of_memWkp
            (I := I) (M := M) g r s i α P₀ j (2 + K)
            h_chart_compact_mem idx).1
        · exact h_prev_mem_succ i
        · exact h_prev_ae_zero i
      have h_num_ae_zero :
          numFun =ᵐ[(volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α \
              chartPouKernel (I := I) (M := M) α)]
            (fun _ : EuclN => (0 : ℝ)) := by
        rw [hnumFun_def]
        exact Sobolev.eigenvectorChartRHSDiffNumerator_ae_zero_off_chartPouKernel
          (I := I) (M := M) g r s i α P₀ m l (h_prev_ae_zero i)
      have h_Q_props := hCden_bd numFun h_num_memWkp h_num_ae_zero
      have h_Q_bd : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 Q
            (chartTargetEuclid (I := I) (M := M) α) ≤
          ENNReal.ofReal Cden *
            iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 numFun
              (chartTargetEuclid (I := I) (M := M) α) := h_Q_props.2
      have h_Q_ae_zero : Q =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α \
            chartPouKernel (I := I) (M := M) α)]
          (fun _ : EuclN => (0 : ℝ)) := by
        filter_upwards [h_num_ae_zero] with y hy
        rw [hQ_def]
        simp [hy]
      have h_diff_eq : eigenvectorChartRHSDiff (I := I) (M := M)
          g r s i α P₀ (m + 1) l =
          Set.indicator (chartPouKernel (I := I) (M := M) α) Q := by
        rw [eigenvectorChartRHSDiff_succ]
        funext y
        rw [hQ_def, hnumFun_def]
        rcases Classical.em (y ∈ chartPouKernel (I := I) (M := M) α) with
          h_mem | h_mem
        · rw [Set.indicator_of_mem h_mem, Set.indicator_of_mem h_mem,
            one_div, mul_comm, ← div_eq_mul_inv]
        · rw [Set.indicator_of_notMem h_mem, Set.indicator_of_notMem h_mem]
      rw [h_diff_eq]
      have h_strip := sharpDiff_wkpNorm_indicator_eq (I := I) (M := M) α K
        (Q := Q) h_Q_ae_zero
      rw [h_strip]
      have hCnum_bd_i : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2 numFun
            (chartTargetEuclid (I := I) (M := M) α) ≤
          ENNReal.ofReal (Cnum * (i.fst.val)⁻¹ ^ eNum) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
        rw [hnumFun_def]
        exact hCnum_bd i
      refine le_trans h_Q_bd ?_
      refine le_trans (mul_le_mul' (le_refl _) hCnum_bd_i) ?_
      have hμ_inv_pow_nn : (0 : ℝ) ≤ (i.fst.val)⁻¹ ^ eNum := by
        exact pow_nonneg (sharpDiff_eigen_inv_nn
          (I := I) (M := M) g r s i) _
      rw [show ENNReal.ofReal (Cnum * (i.fst.val)⁻¹ ^ eNum) =
          ENNReal.ofReal Cnum * ENNReal.ofReal ((i.fst.val)⁻¹ ^ eNum) from
        ENNReal.ofReal_mul hCnum_nn]
      rw [show ENNReal.ofReal (Cden * Cnum * (i.fst.val)⁻¹ ^ eNum) =
          ENNReal.ofReal Cden * ENNReal.ofReal Cnum *
            ENNReal.ofReal ((i.fst.val)⁻¹ ^ eNum) by
        rw [ENNReal.ofReal_mul (mul_nonneg hCden_nn hCnum_nn),
          ENNReal.ofReal_mul hCden_nn]]
      ring_nf
      exact le_refl _

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvectorChartRHSDiff_wkpNorm_le_chartcpt_sharp_bdd
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m K : ℕ)
    (l : Fin m → Fin (Module.finrank ℝ E))
    (H : EigenvectorChartRightHandSideDifferentiatedSharpWkpBoundsUpToOrder (I := I) (M := M)
      g r s α P₀ (K + m + 1)) :
    ∃ (C : ℝ) (e : ℕ), 0 ≤ C ∧
      ∀ i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s,
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K 2
            (eigenvectorChartRHSDiff (I := I) (M := M)
              g r s i α P₀ m l)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (C * (i.fst.val)⁻¹ ^ e) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ :=
  sharpDiffBdd_recursion (I := I) (M := M) g r s α P₀ (K + m + 1)
    H m K (le_refl _) l

end MainResults




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Eigenvalue

end
