module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff.WeakPartials
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightLimitSobolevBound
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
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.L2.Hilbert

open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Elliptic

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] in
theorem eigenvector_componentLpLimit_perK_from_uniform_β
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (N : ℕ)
    (CN : ℝ) (hCN_nn : 0 ≤ CN) (eN : ℕ)
    (hCN_bd : ∀ (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
        (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) N 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (resolventComponentRegularity : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ)
        (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      K' ≤ N →
      MemWkp (d := Module.finrank ℝ E) K' 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (α : M) :
    ∀ (K' : ℕ), K' ≤ N →
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
              g r s i α P :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  intro K' hK' i P
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hμ_pos : 0 < i.fst.val :=
    EnergyBound.eigenvalue_pos (I := I) (M := M) g r s i
  have hμ_le_one : i.fst.val ≤ 1 :=
    EnergyBound.eigenvalue_le_one (I := I) (M := M) g r s i
  have h_smul : (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
        g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => i.fst.val •
        ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) := by
    rw [LowerOrder.componentLpLimit]
    exact Lp.coeFn_smul i.fst.val _
  have h_ae : (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M)
        g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(volume : Measure EuclN).restrict Ω]
      (fun y => i.fst.val *
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P y) := by
    filter_upwards [h_smul] with y hy
    rw [hy, smul_eq_mul]
    rfl
  have h_eig_mem : MemWkp (d := Module.finrank ℝ E) K' 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P) Ω :=
    EigenvectorWeakSolution.Cross.eigenvector_chartComponent_memWkp_of_resolvent_memWkp (I := I) (M := M) g r s i K'
      (fun β Q => resolventComponentRegularity i K' β Q hK') α P
  have h_norm_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
      (fun y => ((LowerOrder.componentLpLimit (I := I) (M := M) g r s i α P :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω
      = iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
        (fun y => i.fst.val *
          RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P y) Ω :=
    wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae
  have h_smul_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
      (fun y => i.fst.val *
        RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P y) Ω
      = ‖i.fst.val‖ₑ *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P) Ω :=
    wkpNorm_const_smul (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_eig_mem i.fst.val
  have h_eig_bd : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P) Ω
      ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ :=
    EnergyBound.eigenvector_chartComponent_perK_from_uniform_β
      (I := I) (M := M) g r s N CN eN hCN_bd α P K' hK' i
  rw [h_norm_eq, h_smul_eq]
  have h_norm_eq_val : ‖i.fst.val‖ₑ = ENNReal.ofReal i.fst.val := by
    rw [Real.eNorm_eq_ofReal hμ_pos.le]
  rw [h_norm_eq_val]
  have h_step1 :
      ENNReal.ofReal i.fst.val *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P) Ω
      ≤ ENNReal.ofReal i.fst.val *
          (ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖) :=
    mul_le_mul_of_nonneg_left h_eig_bd (zero_le)
  have h_mul_assoc :
      ENNReal.ofReal i.fst.val *
        (ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) =
      ENNReal.ofReal (i.fst.val * (CN * (i.fst.val)⁻¹ ^ eN)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hμ_pos.le]
  have h_step2 :
      ENNReal.ofReal (i.fst.val * (CN * (i.fst.val)⁻¹ ^ eN)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
      ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (zero_le)
    refine ENNReal.ofReal_le_ofReal ?_
    have h_reorder : i.fst.val * (CN * (i.fst.val)⁻¹ ^ eN)
        = CN * (i.fst.val * (i.fst.val)⁻¹ ^ eN) := by ring
    rw [h_reorder]
    exact mul_le_mul_of_nonneg_left
      (EnergyBound.mul_inv_pow_le_inv_pow_of_pos_of_le_one hμ_pos hμ_le_one eN) hCN_nn
  calc
    ENNReal.ofReal i.fst.val *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P) Ω
        ≤ ENNReal.ofReal i.fst.val *
            (ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i‖) :=
      h_step1
    _ = ENNReal.ofReal (i.fst.val * (CN * (i.fst.val)⁻¹ ^ eN)) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ :=
      h_mul_assoc
    _ ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ :=
      h_step2

omit [CompleteSpace E] in
theorem eigenvector_partialLpLimit_perK_from_uniform_β
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (N : ℕ)
    (CN : ℝ) (hCN_nn : 0 ≤ CN) (eN : ℕ)
    (hCN_bd : ∀ (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
        (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) N 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (resolventComponentRegularity : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ)
        (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      K' ≤ N →
      MemWkp (d := Module.finrank ℝ E) K' 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (α : M) :
    ∀ (K' : ℕ), K' + 1 ≤ N →
      ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
        (P : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
        (k : Fin (Module.finrank ℝ E)),
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
            (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
              g r s i α P k :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro K' hK' i P k
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have hμ_pos : 0 < i.fst.val :=
    EnergyBound.eigenvalue_pos (I := I) (M := M) g r s i
  have hμ_le_one : i.fst.val ≤ 1 :=
    EnergyBound.eigenvalue_le_one (I := I) (M := M) g r s i
  have h_comp_succ : MemWkp (d := Module.finrank ℝ E) (K' + 1) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P) Ω :=
    EigenvectorWeakSolution.Cross.eigenvector_chartComponent_memWkp_of_resolvent_memWkp (I := I) (M := M) g r s i (K' + 1)
      (fun β Q => resolventComponentRegularity i (K' + 1) β Q hK') α P
  have h_comp_w1p : DeGiorgi.MemW1p (d := Module.finrank ℝ E) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P) Ω := h_comp_succ.memW1p
  have h_weak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k
      (ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
        g r s i α P k)
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P) Ω :=
    ChartPartial.eigenvectorChartWeakPartial_hasWeakPartialDeriv (I := I) (M := M)
      g r s i α P k
  have h_chosen_weak : DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P) Ω)
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P) Ω :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem h_comp_w1p k
  have h_weak_memLp : MemLp
      (ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
        g r s i α P k) 2
      ((volume : Measure EuclN).restrict Ω) := by
    rw [ChartPartial.eigenvectorChartWeakPartial]
    exact Lp.memLp _
  have h_chosen_memWkp : MemWkp (d := Module.finrank ℝ E) K' 2
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P) Ω) Ω :=
    h_comp_succ.chosenWeakPartial_mem k
  have h_weak_local : LocallyIntegrable
      (ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
        g r s i α P k)
      ((volume : Measure EuclN).restrict Ω) :=
    h_weak_memLp.locallyIntegrable (by norm_num)
  have h_chosen_local : LocallyIntegrable
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P) Ω)
      ((volume : Measure EuclN).restrict Ω) :=
    h_chosen_memWkp.memLp.locallyIntegrable (by norm_num)
  have h_ae_weak_eq_chosen :
      ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P k
        =ᵐ[(volume : Measure EuclN).restrict Ω]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P) Ω :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ_open h_weak h_chosen_weak
      h_weak_local h_chosen_local
  have h_smul : (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => i.fst.val •
        ChartPartial.eigenvectorChartWeakPartial (I := I) (M := M)
          g r s i α P k y) := by
    rw [LowerOrder.partialLpLimit, ChartPartial.eigenvectorChartWeakPartial]
    exact Lp.coeFn_smul i.fst.val _
  have h_ae_atom : (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(volume : Measure EuclN).restrict Ω]
      (fun y => i.fst.val *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P) Ω y) := by
    filter_upwards [h_smul, h_ae_weak_eq_chosen] with y hy hy_eq
    rw [hy, smul_eq_mul, hy_eq]
  have h_norm_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
      (fun y => ((LowerOrder.partialLpLimit (I := I) (M := M)
        g r s i α P k :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω
      = iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
        (fun y => i.fst.val *
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P) Ω y) Ω :=
    wkpNorm_congr_ae (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_atom
  have h_smul_eq : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
      (fun y => i.fst.val *
        chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P) Ω y) Ω
      = ‖i.fst.val‖ₑ *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P) Ω) Ω :=
    wkpNorm_const_smul (d := Module.finrank ℝ E)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_chosen_memWkp i.fst.val
  have h_chosen_le : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
      (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P) Ω) Ω
      ≤ iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
          g r s i α P) Ω :=
    wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := Module.finrank ℝ E) K'
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P) k
  have h_eig_bd : iteratedWeakSobolevNorm (d := Module.finrank ℝ E) (K' + 1) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
        g r s i α P) Ω
      ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ :=
    EnergyBound.eigenvector_chartComponent_perK_from_uniform_β
      (I := I) (M := M) g r s N CN eN hCN_bd α P (K' + 1) hK' i
  rw [h_norm_eq, h_smul_eq]
  have h_norm_eq_val : ‖i.fst.val‖ₑ = ENNReal.ofReal i.fst.val := by
    rw [Real.eNorm_eq_ofReal hμ_pos.le]
  rw [h_norm_eq_val]
  have h_step_chain :
      ENNReal.ofReal i.fst.val *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P) Ω) Ω
      ≤ ENNReal.ofReal i.fst.val *
          (ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖) :=
    mul_le_mul_of_nonneg_left (h_chosen_le.trans h_eig_bd) (zero_le)
  have h_mul_assoc :
      ENNReal.ofReal i.fst.val *
        (ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖) =
      ENNReal.ofReal (i.fst.val * (CN * (i.fst.val)⁻¹ ^ eN)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hμ_pos.le]
  have h_step_absorb :
      ENNReal.ofReal (i.fst.val * (CN * (i.fst.val)⁻¹ ^ eN)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
      ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (zero_le)
    refine ENNReal.ofReal_le_ofReal ?_
    have h_reorder : i.fst.val * (CN * (i.fst.val)⁻¹ ^ eN)
        = CN * (i.fst.val * (i.fst.val)⁻¹ ^ eN) := by ring
    rw [h_reorder]
    exact mul_le_mul_of_nonneg_left
      (EnergyBound.mul_inv_pow_le_inv_pow_of_pos_of_le_one hμ_pos hμ_le_one eN) hCN_nn
  calc
    ENNReal.ofReal i.fst.val *
        iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
          (chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 k
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P) Ω) Ω
        ≤ ENNReal.ofReal i.fst.val *
            (ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i‖) :=
      h_step_chain
    _ = ENNReal.ofReal (i.fst.val * (CN * (i.fst.val)⁻¹ ^ eN)) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ :=
      h_mul_assoc
    _ ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ :=
      h_step_absorb

omit [CompleteSpace E] in
theorem eigenvector_cutoffPartialLpLimit_perK_from_uniform_β
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (N : ℕ)
    (CN : ℝ) (hCN_nn : 0 ≤ CN) (eN : ℕ)
    (hCN_bd : ∀ (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
        (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
      iteratedWeakSobolevNorm (d := Module.finrank ℝ E) N 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
            g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖)
    (resolventComponentRegularity : ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s) (K' : ℕ)
        (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      K' ≤ N →
      MemWkp (d := Module.finrank ℝ E) K' 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Variational.H1Compl.TensorH1ComplToTensorL2 (I := I) (M := M) g r s
              (ChartPartial.eigenvectorResolvent (I := I) (M := M) g r s i))
            β Q : Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β))
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∃ (CN' : ℕ → ℝ), (∀ K', 0 ≤ CN' K') ∧
      ∀ (K' : ℕ), K' + 1 ≤ N →
        ∀ (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
          (l : Fin (Module.finrank ℝ E)),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) K' 2
              (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
                g r s i α P₀ l :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) α)
            ≤ ENNReal.ofReal (CN' K' * (i.fst.val)⁻¹ ^ eN) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i‖ := by
  classical
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set d : ℕ := Module.finrank ℝ E with hd_def
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  set S : Finset M := ChartTransition.transportChartCenters (I := I) (M := M) α with hS_def
  set Cu : ℕ → ℝ := fun k =>
    (wkpNorm_tensorL2ChartComponentCutoff_le_of_pou_uniform
      (I := I) (M := M) g r s α P₀ k).choose with hCu_def
  have hCu_nn : ∀ k, 0 ≤ Cu k := fun k =>
    (wkpNorm_tensorL2ChartComponentCutoff_le_of_pou_uniform
      (I := I) (M := M) g r s α P₀ k).choose_spec.1
  have hCu_bd : ∀ k (u : TensorL2 r s g),
      (∀ (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
        MemWkp (d := d) k 2
          (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s u β Q :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β)) →
      iteratedWeakSobolevNorm (d := d) k 2
          (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M)
            g r s u α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) α)
        ≤ ENNReal.ofReal (Cu k) *
          (∑ β ∈ S,
            ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
              iteratedWeakSobolevNorm (d := d) k 2
                (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                    u β Q :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) :
                  EuclN → ℝ) y)
                (chartTargetEuclid (I := I) (M := M) β)) := fun k u h_pou_u =>
    (wkpNorm_tensorL2ChartComponentCutoff_le_of_pou_uniform
      (I := I) (M := M) g r s α P₀ k).choose_spec.2 u h_pou_u
  set CT : ℕ := S.card * (Finset.univ : Finset (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)).card
    with hCT_def
  set CN' : ℕ → ℝ := fun K' => Cu (K' + 1) * (CT : ℝ) * CN
    with hCN'_def
  have hCN'_nn : ∀ K', 0 ≤ CN' K' := fun K' => by
    rw [hCN'_def]
    have hCT_nn : (0 : ℝ) ≤ (CT : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ Cu (K' + 1) * (CT : ℝ) :=
      mul_nonneg (hCu_nn _) hCT_nn
    exact mul_nonneg h1 hCN_nn
  refine ⟨CN', hCN'_nn, ?_⟩
  intro K' hK' i l
  have hμ_pos : 0 < i.fst.val :=
    EnergyBound.eigenvalue_pos (I := I) (M := M) g r s i
  have hμ_le_one : i.fst.val ≤ 1 :=
    EnergyBound.eigenvalue_le_one (I := I) (M := M) g r s i
  have h_pou_eigen : ∀ (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      MemWkp (d := d) (K' + 1) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β Q :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β) :=
    fun β Q => EigenvectorWeakSolution.Cross.eigenvector_chartComponent_memWkp_of_resolvent_memWkp
      (I := I) (M := M) g r s i (K' + 1)
      (fun β' Q' => resolventComponentRegularity i (K' + 1) β' Q' hK') β Q
  have h_cutoff_succ : MemWkp (d := d) (K' + 1) 2
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω :=
    PouComponentBound.tensorL2ChartComponentCutoff_memWkp_of_pou (I := I) (M := M) g r s
      (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M)
          g r s) i) α P₀ (K' + 1)
      h_pou_eigen
  have h_cutoff_w1p : DeGiorgi.MemW1p (d := d) 2
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω :=
    h_cutoff_succ.memW1p
  have h_weak : DeGiorgi.HasWeakPartialDeriv (d := d) l
      ((eigenvectorCutoffChartPartialLp (I := I) (M := M)
          g r s i α P₀ l :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω :=
    eigenvectorCutoffChartPartialLp_hasWeakPartialDeriv (I := I) (M := M)
      g r s i α P₀ l
  have h_chosen_weak : DeGiorgi.HasWeakPartialDeriv (d := d) l
      (chosenWeakPartialOrZero (d := d) 2 l
        (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω)
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω :=
    chosenWeakPartialOrZero_isWeakPartial_of_mem h_cutoff_w1p l
  have h_weak_memLp : MemLp
      ((eigenvectorCutoffChartPartialLp (I := I) (M := M)
          g r s i α P₀ l :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
      ((volume : Measure EuclN).restrict Ω) := Lp.memLp _
  have h_chosen_memWkp : MemWkp (d := d) K' 2
      (chosenWeakPartialOrZero (d := d) 2 l
        (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω) Ω :=
    h_cutoff_succ.chosenWeakPartial_mem l
  have h_weak_local : LocallyIntegrable
      ((eigenvectorCutoffChartPartialLp (I := I) (M := M)
          g r s i α P₀ l :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
      ((volume : Measure EuclN).restrict Ω) :=
    h_weak_memLp.locallyIntegrable (by norm_num)
  have h_chosen_local : LocallyIntegrable
      (chosenWeakPartialOrZero (d := d) 2 l
        (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω)
      ((volume : Measure EuclN).restrict Ω) :=
    h_chosen_memWkp.memLp.locallyIntegrable (by norm_num)
  have h_ae_weak_eq_chosen :
      ((eigenvectorCutoffChartPartialLp (I := I) (M := M)
          g r s i α P₀ l :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ)
        =ᵐ[(volume : Measure EuclN).restrict Ω]
      chosenWeakPartialOrZero (d := d) 2 l
        (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ_open h_weak h_chosen_weak
      h_weak_local h_chosen_local
  have h_smul : (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
        g r s i α P₀ l :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[chartLebesgueMeasure (I := I) (M := M) α]
      (fun y => i.fst.val •
        ((eigenvectorCutoffChartPartialLp (I := I) (M := M)
          g r s i α P₀ l :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) := by
    rw [EigenvectorWeakSolution.Cross.cutoffPartialLpLimit]
    exact Lp.coeFn_smul i.fst.val _
  have h_ae_atom : (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
        g r s i α P₀ l :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y)
      =ᵐ[(volume : Measure EuclN).restrict Ω]
      (fun y => i.fst.val *
        chosenWeakPartialOrZero (d := d) 2 l
          (fun y' => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) α P₀ :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y') Ω y) := by
    filter_upwards [h_smul, h_ae_weak_eq_chosen] with y hy hy_eq
    rw [hy, smul_eq_mul, hy_eq]
  have h_norm_eq : iteratedWeakSobolevNorm (d := d) K' 2
      (fun y => ((EigenvectorWeakSolution.Cross.cutoffPartialLpLimit (I := I) (M := M)
        g r s i α P₀ l :
        Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω
      = iteratedWeakSobolevNorm (d := d) K' 2
        (fun y => i.fst.val *
          chosenWeakPartialOrZero (d := d) 2 l
            (fun y' => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i) α P₀ :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y') Ω y) Ω :=
    wkpNorm_congr_ae (d := d)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_ae_atom
  have h_smul_eq : iteratedWeakSobolevNorm (d := d) K' 2
      (fun y => i.fst.val *
        chosenWeakPartialOrZero (d := d) 2 l
          (fun y' => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) α P₀ :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y') Ω y) Ω
      = ‖i.fst.val‖ₑ *
        iteratedWeakSobolevNorm (d := d) K' 2
          (chosenWeakPartialOrZero (d := d) 2 l
            (fun y' => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i) α P₀ :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y') Ω) Ω :=
    wkpNorm_const_smul (d := d)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ_open h_chosen_memWkp i.fst.val
  have h_chosen_le : iteratedWeakSobolevNorm (d := d) K' 2
      (chosenWeakPartialOrZero (d := d) 2 l
        (fun y' => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y') Ω) Ω
      ≤ iteratedWeakSobolevNorm (d := d) (K' + 1) 2
        (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) α P₀ :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω :=
    wkpNorm_chosenWeakPartial_le_wkpNorm_succ (d := d) K'
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) l
  have h_cutoff_le : iteratedWeakSobolevNorm (d := d) (K' + 1) 2
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω
      ≤ ENNReal.ofReal (Cu (K' + 1)) *
        (∑ β ∈ S, ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          iteratedWeakSobolevNorm (d := d) (K' + 1) 2
            (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i) β Q :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
            (chartTargetEuclid (I := I) (M := M) β)) :=
    hCu_bd (K' + 1) (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s) i)
      h_pou_eigen
  have h_each_compact_le : ∀ (β : M) (Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s),
      iteratedWeakSobolevNorm (d := d) (K' + 1) 2
        (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
            (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i) β Q :
            Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
        (chartTargetEuclid (I := I) (M := M) β)
      ≤ ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    intro β Q
    exact EnergyBound.eigenvector_chartComponent_perK_from_uniform_β
      (I := I) (M := M) g r s N CN eN hCN_bd β Q (K' + 1) hK' i
  set RHS_each : ℝ≥0∞ := ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
    ENNReal.ofReal ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M)
        g r s) i‖
    with hRHS_each_def
  have h_double_sum_le :
      (∑ β ∈ S, ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
        iteratedWeakSobolevNorm (d := d) (K' + 1) 2
          (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
              (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i) β Q :
              Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
          (chartTargetEuclid (I := I) (M := M) β))
      ≤ (CT : ℝ≥0∞) * RHS_each := by
    calc (∑ β ∈ S, ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            iteratedWeakSobolevNorm (d := d) (K' + 1) 2
              (fun y => ((Integration.L2.Tensor.tensorL2ChartComponent (I := I) (M := M) g r s
                  (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator (I := I) (M := M)
                      g r s) i) β Q :
                  Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) β)) : EuclN → ℝ) y)
              (chartTargetEuclid (I := I) (M := M) β))
        ≤ ∑ _β ∈ S, ∑ _Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s, RHS_each :=
          Finset.sum_le_sum (fun β _hβ =>
            Finset.sum_le_sum (fun Q _hQ => h_each_compact_le β Q))
      _ = (CT : ℝ≥0∞) * RHS_each := by
          simp only [Finset.sum_const, hCT_def, nsmul_eq_mul, Nat.cast_mul]
          exact (mul_assoc _ _ _).symm
  have h_cutoff_le_final : iteratedWeakSobolevNorm (d := d) (K' + 1) 2
      (fun y => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
          (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i) α P₀ :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y) Ω
      ≤ ENNReal.ofReal (Cu (K' + 1)) * ((CT : ℝ≥0∞) * RHS_each) := by
    refine h_cutoff_le.trans ?_
    exact mul_le_mul_of_nonneg_left h_double_sum_le (zero_le)
  rw [h_norm_eq, h_smul_eq]
  have h_norm_eq_val : ‖i.fst.val‖ₑ = ENNReal.ofReal i.fst.val := by
    rw [Real.eNorm_eq_ofReal hμ_pos.le]
  rw [h_norm_eq_val]
  have h_step_chain :
      ENNReal.ofReal i.fst.val *
        iteratedWeakSobolevNorm (d := d) K' 2
          (chosenWeakPartialOrZero (d := d) 2 l
            (fun y' => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i) α P₀ :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y') Ω) Ω
      ≤ ENNReal.ofReal i.fst.val *
          (ENNReal.ofReal (Cu (K' + 1)) * ((CT : ℝ≥0∞) * RHS_each)) :=
    mul_le_mul_of_nonneg_left (h_chosen_le.trans h_cutoff_le_final) (zero_le)
  have hCu_nn_K1 : 0 ≤ Cu (K' + 1) := hCu_nn _
  have hCT_real_nn : (0 : ℝ) ≤ (CT : ℝ) := Nat.cast_nonneg _
  have hRHS_each_eq :
      RHS_each = ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := rfl
  have h_packCT : (CT : ℝ≥0∞) = ENNReal.ofReal (CT : ℝ) := by
    simp [hCT_def, ENNReal.ofReal_natCast]
  have h_pack_left :
      ENNReal.ofReal i.fst.val *
        (ENNReal.ofReal (Cu (K' + 1)) *
          ((CT : ℝ≥0∞) *
            (ENNReal.ofReal (CN * (i.fst.val)⁻¹ ^ eN) *
              ENNReal.ofReal
                ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i‖))) =
      ENNReal.ofReal (i.fst.val * Cu (K' + 1) * (CT : ℝ) *
          (CN * (i.fst.val)⁻¹ ^ eN)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    rw [h_packCT, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul hμ_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg hμ_pos.le hCu_nn_K1),
      ← ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg hμ_pos.le hCu_nn_K1) hCT_real_nn)]
  have h_scalar_le :
      i.fst.val * Cu (K' + 1) * (CT : ℝ) * (CN * (i.fst.val)⁻¹ ^ eN) ≤
        CN' K' * (i.fst.val)⁻¹ ^ eN := by
    rw [hCN'_def]
    have h_reorder :
        i.fst.val * Cu (K' + 1) * (CT : ℝ) * (CN * (i.fst.val)⁻¹ ^ eN) =
          (Cu (K' + 1) * (CT : ℝ) * CN) * (i.fst.val * (i.fst.val)⁻¹ ^ eN) := by
      ac_rfl
    rw [h_reorder]
    have hCC_nn : 0 ≤ Cu (K' + 1) * (CT : ℝ) * CN := by
      have h1 : 0 ≤ Cu (K' + 1) * (CT : ℝ) := mul_nonneg hCu_nn_K1 hCT_real_nn
      exact mul_nonneg h1 hCN_nn
    exact mul_le_mul_of_nonneg_left
      (EnergyBound.mul_inv_pow_le_inv_pow_of_pos_of_le_one hμ_pos hμ_le_one eN) hCC_nn
  have h_packed_le :
      ENNReal.ofReal (i.fst.val * Cu (K' + 1) * (CT : ℝ) *
          (CN * (i.fst.val)⁻¹ ^ eN)) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖
      ≤ ENNReal.ofReal (CN' K' * (i.fst.val)⁻¹ ^ eN) *
        ENNReal.ofReal
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
            (tensorResolventL2_isCompactOperator (I := I) (M := M)
              g r s) i‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (zero_le)
    exact ENNReal.ofReal_le_ofReal h_scalar_le
  calc
    ENNReal.ofReal i.fst.val *
        iteratedWeakSobolevNorm (d := d) K' 2
          (chosenWeakPartialOrZero (d := d) 2 l
            (fun y' => ((tensorL2ChartComponentCutoff (I := I) (M := M) g r s
                (Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                  (tensorResolventL2_isCompactOperator (I := I) (M := M)
                    g r s) i) α P₀ :
                Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y') Ω) Ω
        ≤ ENNReal.ofReal i.fst.val *
            (ENNReal.ofReal (Cu (K' + 1)) * ((CT : ℝ≥0∞) * RHS_each)) := h_step_chain
    _ = ENNReal.ofReal (i.fst.val * Cu (K' + 1) * (CT : ℝ) *
            (CN * (i.fst.val)⁻¹ ^ eN)) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := h_pack_left
    _ ≤ ENNReal.ofReal (CN' K' * (i.fst.val)⁻¹ ^ eN) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := h_packed_le




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cutoff

end
