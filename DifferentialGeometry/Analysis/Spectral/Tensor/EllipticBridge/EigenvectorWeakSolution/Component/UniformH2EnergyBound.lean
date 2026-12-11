module

public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.H2EnergyBound
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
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
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open DifferentialGeometry.Analysis.Spectral

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma chartTargetEuclid_eq (α : M) :
    (chartTargetEuclid (I := I) (M := M) α : Set EuclN) =
      DifferentialGeometry.Analysis.Elliptic.chartTargetEuclid
        (I := I) (M := M) α := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
private lemma chartPouKernel_eq_empty_of_pou_zero {α : M}
    (h_zero : ∀ x : M,
      ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x = 0) :
    chartPouKernel (I := I) (M := M) α = (∅ : Set EuclN) := by
  classical
  have h_support_empty :
      Function.support (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
    ext x
    simp [Function.mem_support, h_zero x]
  have h_tsupp_empty :
      tsupport (fun x : M =>
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) = ∅ := by
    unfold tsupport
    rw [h_support_empty]
    exact closure_empty
  unfold chartPouKernel
  rw [h_tsupp_empty]
  rw [Set.image_empty, Set.image_empty]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPouKernel_eq_empty_of_notMem_activeFinset
    {α : M} (hα : α ∉ NormEstimates.TensorComponent.chartAtlasPOUActiveFinset I M) :
    chartPouKernel (I := I) (M := M) α = (∅ : Set EuclN) :=
  chartPouKernel_eq_empty_of_pou_zero
    (NormEstimates.TensorComponent.chartAtlasPOU_eq_zero_of_notMem_activeFinset (I := I) (M := M) hα)

omit [CompleteSpace E] in
private lemma eigenvectorChartComponentFun_ae_zero_of_notMem_activeFinset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    {α : M} (hα : α ∉ NormEstimates.TensorComponent.chartAtlasPOUActiveFinset I M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)] (fun _ : EuclN => (0 : ℝ)) := by
  classical
  have h_kernel_empty :
      chartPouKernel (I := I) (M := M) α = (∅ : Set EuclN) :=
    chartPouKernel_eq_empty_of_notMem_activeFinset (I := I) (M := M) hα
  have h_ae := IteratedRegularity.eigenvectorChartComponentFun_ae_zero_off_chartPouKernel
    (I := I) (M := M) g r s i α P₀
  have h_target_eq := chartTargetEuclid_eq (I := I) (M := M) α
  have h_set_eq :
      DifferentialGeometry.Analysis.Elliptic.chartTargetEuclid
            (I := I) (M := M) α \
          chartPouKernel (I := I) (M := M) α =
        chartTargetEuclid (I := I) (M := M) α := by
    rw [h_kernel_empty, Set.sdiff_empty, ← h_target_eq]
  rw [h_set_eq] at h_ae
  exact h_ae

omit [CompleteSpace E] in
private lemma wkpNorm_two_eigenvectorChartComponentFun_eq_zero_of_notMem_activeFinset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    {α : M} (hα : α ∉ NormEstimates.TensorComponent.chartAtlasPOUActiveFinset I M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
        (d := Module.finrank ℝ E) 2 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) = 0 := by
  classical
  have h_chart_open : IsOpen (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have h_ae_zero :=
    eigenvectorChartComponentFun_ae_zero_of_notMem_activeFinset
      (I := I) (M := M) g r s i hα P₀
  have h_swap :
      DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α) =
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
          (d := Module.finrank ℝ E) 2 2
          (fun _ : EuclN => (0 : ℝ))
          (chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_congr_ae
      (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_chart_open
      h_ae_zero
  rw [h_swap]
  exact DifferentialGeometry.Analysis.Sobolev.Euclidean.wkpNorm_zero_fun_zero
    (d := Module.finrank ℝ E) (by norm_num : (1 : ℝ≥0∞) ≤ 2) h_chart_open

open DifferentialGeometry.Analysis.Spectral in
private noncomputable def perAlphaPCConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) : ℝ :=
  Classical.choose
    (eigenvector_chartComponent_wkpNorm_two_energy_le
      (I := I) (M := M) g r s α P₀)

private noncomputable def totalActivePCConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ℝ :=
  ∑ α ∈ NormEstimates.TensorComponent.chartAtlasPOUActiveFinset I M,
    ∑ P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
      perAlphaPCConstant (I := I) (M := M) g r s α P₀

omit [CompleteSpace E] in
private lemma perAlphaPCConstant_le_totalActivePCConstant
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {α : M} (hα : α ∈ NormEstimates.TensorComponent.chartAtlasPOUActiveFinset I M)
    (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    perAlphaPCConstant (I := I) (M := M) g r s α P₀ ≤
      totalActivePCConstant (I := I) (M := M) g r s := by
  classical
  unfold totalActivePCConstant
  have h_inner_le :
      perAlphaPCConstant (I := I) (M := M) g r s α P₀ ≤
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          perAlphaPCConstant (I := I) (M := M) g r s α Q :=
    Finset.single_le_sum
      (f := fun Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s =>
        perAlphaPCConstant (I := I) (M := M) g r s α Q)
      (fun Q _ =>
        (Classical.choose_spec
      (eigenvector_chartComponent_wkpNorm_two_energy_le
        (I := I) (M := M) g r s α Q)).1)
      (Finset.mem_univ P₀)
  have h_outer_le :
      (∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          perAlphaPCConstant (I := I) (M := M) g r s α Q) ≤
        ∑ β ∈ NormEstimates.TensorComponent.chartAtlasPOUActiveFinset I M,
          ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
            perAlphaPCConstant (I := I) (M := M) g r s β Q :=
    Finset.single_le_sum
      (f := fun β : M =>
        ∑ Q : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s,
          perAlphaPCConstant (I := I) (M := M) g r s β Q)
      (fun β _ => Finset.sum_nonneg fun Q _ =>
        (Classical.choose_spec
      (eigenvector_chartComponent_wkpNorm_two_energy_le
        (I := I) (M := M) g r s β Q)).1) hα
  exact h_inner_le.trans h_outer_le

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
theorem eigenvector_chartComponent_wkpNorm_two_energy_le_uniform_β
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s)
        (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.iteratedWeakSobolevNorm
            (d := Module.finrank ℝ E) 2 2
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M)
              g r s i α P₀)
            (chartTargetEuclid (I := I) (M := M) α)
          ≤ ENNReal.ofReal
              (C * (i.fst.val)⁻¹) *
            ENNReal.ofReal
              ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
                (tensorResolventL2_isCompactOperator (I := I) (M := M)
                  g r s) i‖ := by
  classical
  refine ⟨totalActivePCConstant (I := I) (M := M) g r s,
    (by
      unfold totalActivePCConstant
      exact Finset.sum_nonneg fun α _ =>
        Finset.sum_nonneg fun P₀ _ =>
          (Classical.choose_spec
            (eigenvector_chartComponent_wkpNorm_two_energy_le
              (I := I) (M := M) g r s α P₀)).1), ?_⟩
  intro α P₀ i
  by_cases hα : α ∈ NormEstimates.TensorComponent.chartAtlasPOUActiveFinset I M
  · have h_per :=
      (Classical.choose_spec
        (eigenvector_chartComponent_wkpNorm_two_energy_le
          (I := I) (M := M) g r s α P₀)).2 i
    have h_C_le :
        perAlphaPCConstant (I := I) (M := M) g r s α P₀ ≤
          totalActivePCConstant (I := I) (M := M) g r s :=
      perAlphaPCConstant_le_totalActivePCConstant
        (I := I) (M := M) g r s hα P₀
    have hμ_pos : 0 < i.fst.val := by
      have h_norm := Spectrum.tensorResolventEigenbasisVec_orthonormal
        (I := I) (M := M) (g := g) (r := r) (s := s)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g r s)
      have h_one :
          ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ = 1 :=
        h_norm.norm_eq_one i
      have h_nonzero :
          Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i ≠ 0 := by
        intro h_zero
        rw [h_zero, norm_zero] at h_one
        exact one_ne_zero h_one.symm
      exact (Spectrum.tensorResolvent_eigenvalue_mem_unit_interval (I := I) (M := M)
        g r s
        (Spectrum.tensorResolventEigenbasisVec_mem (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i)
        h_nonzero).1
    have hμinv_nn : 0 ≤ (i.fst.val)⁻¹ := (inv_pos.mpr hμ_pos).le
    have h_per_const_nn :
        0 ≤ perAlphaPCConstant (I := I) (M := M) g r s α P₀ :=
      (Classical.choose_spec
      (eigenvector_chartComponent_wkpNorm_two_energy_le
        (I := I) (M := M) g r s α P₀)).1
    have h_real_le :
        perAlphaPCConstant (I := I) (M := M) g r s α P₀ *
            (i.fst.val)⁻¹ ≤
          totalActivePCConstant (I := I) (M := M) g r s *
            (i.fst.val)⁻¹ :=
      mul_le_mul_of_nonneg_right h_C_le hμinv_nn
    have h_const_le :
        ENNReal.ofReal
            (perAlphaPCConstant (I := I) (M := M) g r s α P₀ *
              (i.fst.val)⁻¹) ≤
          ENNReal.ofReal
            (totalActivePCConstant (I := I) (M := M) g r s *
              (i.fst.val)⁻¹) :=
      ENNReal.ofReal_le_ofReal h_real_le
    have h_envelope :
        ENNReal.ofReal
            (perAlphaPCConstant (I := I) (M := M) g r s α P₀ *
              (i.fst.val)⁻¹) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ ≤
        ENNReal.ofReal
            (totalActivePCConstant (I := I) (M := M) g r s *
              (i.fst.val)⁻¹) *
          ENNReal.ofReal
            ‖Spectrum.tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ :=
      mul_le_mul_of_nonneg_right h_const_le (zero_le)
    exact h_per.trans h_envelope
  · have h_zero :=
      wkpNorm_two_eigenvectorChartComponentFun_eq_zero_of_notMem_activeFinset
        (I := I) (M := M) g r s i hα P₀
    rw [h_zero]
    exact zero_le




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component

end
