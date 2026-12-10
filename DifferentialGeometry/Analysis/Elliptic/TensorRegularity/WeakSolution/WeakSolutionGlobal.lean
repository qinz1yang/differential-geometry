module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.ChartWeakIdentity
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution.Defs
public import DifferentialGeometry.Analysis.Elliptic.Operator.ChartLocalLaplacian
public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.RotatedTestSection
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Integrability
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Data.Fintype.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section
section SourcePairingBody

open DifferentialGeometry.Geometry.Metric.PointwiseInner (tensorInnerPointwise tensorInnerPointwise_add_right
  tensorInnerPointwise_zero_right)

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution




open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Elliptic.Operator


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

local instance instMeasurableSpaceSourcePairing : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

noncomputable def sourcePairingCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) : EuclN → ℝ :=
  fun y =>
    ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            tensorComponentEuclid (I := I) (M := M) g r s F α P y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma sourcePairingCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) (y : EuclN) :
    sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y =
      ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
          ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
            CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
              tensorComponentEuclid (I := I) (M := M) g r s F α P y := rfl

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem sourcePairingCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞ (sourcePairingCoeff (I := I) (M := M) g r s F α P₀)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ContDiffOn.sum (fun Q _ => ?_)
  refine ContDiffOn.mul ?_ ?_
  · exact DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀
  · refine ContDiffOn.sum (fun P _ => ?_)
    refine ContDiffOn.mul ?_ ?_
    · exact CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q
    · exact tensorComponentEuclid_contDiffOn (I := I) (M := M) g r s F α P

private noncomputable def rotatedSummandBump
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s) (χ : M → ℝ) : M → ℝ :=
  fun b => DirichletForm.gramInvWeight (I := I) (M := M) g r s α P₀ Q b * χ b

private noncomputable def rotatedSummand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s) : SmoothCcTensor g r s :=
  DirichletForm.chartBasisTensorSection (I := I) (M := M) g r s α
    (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ)
    (DirichletForm.gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q hχs)
    (DirichletForm.gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q hχt)
    Q

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedTestSection_eq_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt =
      ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma smoothCcTensor_finsetSum_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {ι : Type*} (t : Finset ι) (S : ι → SmoothCcTensor g r s) (x : M) :
    (∑ i ∈ t, S i).toFun x = ∑ i ∈ t, (S i).toFun x := by
  classical
  induction t using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, SmoothCcTensor.toFun_zero,
        Pi.zero_apply]
  | insert i A hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        SmoothCcTensor.toFun_add, Pi.add_apply, ih]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedTestSection_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) (x : M) :
    (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun x =
      ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun x := by
  rw [rotatedTestSection_eq_sum (I := I) (M := M) g r s α P₀ hχs hχt]
  exact smoothCcTensor_finsetSum_toFun_apply (I := I) (M := M) g r s
    Finset.univ _ x

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedSummand_toFun_apply
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s) (x : M) :
    (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun x =
      TensorRSSpace.toModel
        (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ x •
          DirichletForm.chartBasisFiberSection (I := I) (M := M) r s α Q x) := by
  unfold rotatedSummand rotatedSummandBump
  rw [SmoothCcTensor.toFun_apply,
    DirichletForm.chartBasisTensorSection_toSection_apply (I := I) (M := M) g r s α
      (DirichletForm.gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q hχs)
      (DirichletForm.gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q hχt) Q x]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedSummand_toFun_eq_zero_of_bump_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s) {x : M} (hx : χ x = 0) :
    (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun x = 0 := by
  rw [rotatedSummand_toFun_apply (I := I) (M := M) g r s α P₀ hχs hχt Q x]
  have hbump : rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ x = 0 := by
    unfold rotatedSummandBump
    rw [hx, mul_zero]
  rw [hbump, zero_smul, TensorRSSpace.toModel_zero]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma rotatedTestSection_toFun_eq_zero_of_bump_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {x : M} (hx : χ x = 0) :
    (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun x = 0 := by
  classical
  rw [rotatedTestSection_toFun_apply (I := I) (M := M) g r s α P₀ hχs hχt x]
  refine Finset.sum_eq_zero (fun Q _ => ?_)
  exact rotatedSummand_toFun_eq_zero_of_bump_eq_zero (I := I) (M := M)
    g r s α P₀ hχs hχt Q hx

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sourcePairingIntegrand_eq_zero_of_bump_eq_zero
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {x : M} (hx : χ x = 0) :
    tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
        ((DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun x) =
      0 := by
  rw [rotatedTestSection_toFun_eq_zero_of_bump_eq_zero (I := I) (M := M)
    g r s α P₀ hχs hχt hx]
  exact tensorInnerPointwise_zero_right (I := I) (M := M) g r s x (F.toFun x)

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sourcePairingIntegrand_tsupport_subset
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    tsupport
        (fun x : M =>
          tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
            ((DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
              x)) ⊆
      (chartAt H α).source := by
  refine (closure_minimal ?_ (isClosed_tsupport χ)).trans hχt
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hx_notsupp
  exact hx (sourcePairingIntegrand_eq_zero_of_bump_eq_zero (I := I) (M := M)
    g r s F α P₀ hχs hχt
    (image_eq_zero_of_notMem_tsupport hx_notsupp))

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma sourcePairingIntegrand_continuous
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    Continuous
      (fun x : M =>
        tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
          ((DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
            x)) :=
  DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.continuous_inner_cross
    (I := I) (M := M)
    F (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma wrappedComponentProj_section_eq_tensorChartComponentRaw
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M) (b : M)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    CovDeriv.wrappedComponentProj (I := I) (M := M) r s α b Idx Jdx (F.toSection b) =
      tensorChartComponentRaw (I := I) (M := M) g r s F α Idx Jdx b := by
  rw [CovDeriv.wrappedComponentProj_apply, DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartComponentRaw_def]
  rfl

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma wrappedComponentProj_rotatedSummand_section
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    CovDeriv.wrappedComponentProj (I := I) (M := M) r s α
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) Idx Jdx
        ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      chartPushedRaw I α (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ)
          y *
        (if (Idx, Jdx) = Q then (1 : ℝ) else 0) := by
  rw [CovDeriv.wrappedComponentProj_apply]
  rw [show tensorChartComponentProjection (E := E) r s Idx Jdx
        ((trivializationAt (TensorRSModel r s ℝ E)
            (fun z : M => TensorRSSpace r s I z) α).continuousLinearMapAt ℝ
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) =
      tensorChartComponentRaw (I := I) (M := M) g r s
          (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q) α Idx Jdx
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) from rfl]
  exact DirichletForm.chartBasisTensorSection_chartComp (I := I) (M := M) g r s α
    (DirichletForm.gramInvWeight_mul_bump_contMDiffOn (I := I) (M := M) g r s α P₀ Q hχs)
    (DirichletForm.gramInvWeight_mul_bump_tsupport (I := I) (M := M) g r s α P₀ Q hχt)
    Q Idx Jdx hy

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma chartPushedRaw_rotatedSummandBump_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s) {χ : M → ℝ}
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    chartPushedRaw I α (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ) y =
      DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
        chartPushedRaw I α χ y := by
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hy]
  unfold rotatedSummandBump
  have hb_eq : (toEuclidean (E := E))
      ((extChartAt I α)
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) = y := by
    have hy' : y ∈ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target := by
      rw [← chartTargetEuclid_eq_preimage_symm (I := I) (M := M)]; exact hy
    rw [(extChartAt I α).right_inv hy', ContinuousLinearEquiv.apply_symm_apply]
  rw [show DirichletForm.gramInvWeight (I := I) (M := M) g r s α P₀ Q
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ from by
    unfold DirichletForm.gramInvWeight; rw [hb_eq]]
  rw [chartPushedRaw_apply_of_mem (I := I) (M := M) α χ hy]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorInnerPointwise_F_rotatedSummand_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    tensorInnerPointwise (I := I) (M := M) g r s
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (F.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
        chartPushedRaw I α χ y *
        ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            tensorComponentEuclid (I := I) (M := M) g r s F α P y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  have hb_chart : b ∈ (chartAt H α).source :=
    symm_toEuclidean_symm_mem_chartAtSource (I := I) (M := M) α hy
  rw [show F.toFun b = TensorRSSpace.toModel (F.toSection b) from rfl]
  rw [show (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun b =
      TensorRSSpace.toModel
        ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection b)
      from rfl]
  rw [CovDeriv.tensorInnerPointwise_toModel_eq_component_sum (I := I) (M := M)
    g r s α hb_chart (F.toSection b)
    ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection b)]
  have hterm : ∀ P Q' : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
            (tensorChartBasisElement (E := E) r s P.1 P.2)
            (tensorChartBasisElement (E := E) r s Q'.1 Q'.2) *
          (CovDeriv.wrappedComponentProj (I := I) (M := M) r s α b P.1 P.2
              (F.toSection b) *
            CovDeriv.wrappedComponentProj (I := I) (M := M) r s α b Q'.1 Q'.2
              ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toSection
                b)) =
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q' y *
          (tensorComponentEuclid (I := I) (M := M) g r s F α P y *
            (chartPushedRaw I α
                (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ) y *
              (if (Q'.1, Q'.2) = Q then (1 : ℝ) else 0))) := by
    intro P Q'
    rw [show Spectral.Tensor.ChartTensor.Inner.chartTensorInnerPointwiseRsModel (I := I) (M := M) g r s α b
          (tensorChartBasisElement (E := E) r s P.1 P.2)
          (tensorChartBasisElement (E := E) r s Q'.1 Q'.2) =
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q' y from by
      rw [CovDeriv.covChartMetricGram_def, ← hb_def]]
    rw [wrappedComponentProj_section_eq_tensorChartComponentRaw
      (I := I) (M := M) g r s F α b P.1 P.2]
    rw [show tensorChartComponentRaw (I := I) (M := M) g r s F α P.1 P.2 b =
        tensorComponentEuclid (I := I) (M := M) g r s F α P y from by
      rw [tensorComponentEuclid_apply_of_mem (I := I) (M := M) g r s F α P hy,
        hb_def]]
    rw [wrappedComponentProj_rotatedSummand_section (I := I) (M := M)
      g r s α P₀ hχs hχt Q Q'.1 Q'.2 hy]
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl
    (fun Q' _ => hterm P Q'))]
  have hcollapse : ∀ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      (∑ Q' : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q' y *
            (tensorComponentEuclid (I := I) (M := M) g r s F α P y *
              (chartPushedRaw I α
                  (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ) y *
                (if (Q'.1, Q'.2) = Q then (1 : ℝ) else 0)))) =
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          (tensorComponentEuclid (I := I) (M := M) g r s F α P y *
            chartPushedRaw I α
              (rotatedSummandBump (I := I) (M := M) g r s α P₀ Q χ) y) := by
    intro P
    rw [Finset.sum_eq_single Q]
    · rw [show ((Q.1, Q.2) : DirichletForm.CovChartMetricGramInv.CompIdx E r s) = Q from Prod.ext rfl rfl,
        ite_eq_left rfl, mul_one]
    · intro Q' _ hne
      rw [ite_eq_right (fun h => hne (Prod.ext (congrArg Prod.fst h)
        (congrArg Prod.snd h))), mul_zero, mul_zero, mul_zero]
    · intro hQ
      exact absurd (Finset.mem_univ Q) hQ
  rw [Finset.sum_congr rfl (fun P _ => hcollapse P)]
  rw [chartPushedRaw_rotatedSummandBump_eq (I := I) (M := M) g r s α P₀ Q
    (χ := χ) hy]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  ring

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorInnerPointwise_F_rotatedTestSection_chart
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    tensorInnerPointwise (I := I) (M := M) g r s
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))
        (F.toFun ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        ((DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) =
      chartPushedRaw I α χ y * sourcePairingCoeff (I := I) (M := M) g r s F α P₀
        y := by
  classical
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  rw [rotatedTestSection_toFun_apply (I := I) (M := M) g r s α P₀ hχs hχt b]
  have hadd :
      tensorInnerPointwise (I := I) (M := M) g r s b (F.toFun b)
          (∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
            (rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun b) =
        ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          tensorInnerPointwise (I := I) (M := M) g r s b (F.toFun b)
            ((rotatedSummand (I := I) (M := M) g r s α P₀ hχs hχt Q).toFun b) := by
    induction (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s)) using Finset.induction with
    | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact tensorInnerPointwise_zero_right (I := I) (M := M) g r s b
          (F.toFun b)
    | insert Q A hQ ih =>
        rw [Finset.sum_insert hQ, Finset.sum_insert hQ,
          tensorInnerPointwise_add_right, ih]
  rw [hadd]
  rw [Finset.sum_congr rfl (fun Q _ =>
    tensorInnerPointwise_F_rotatedSummand_chart (I := I) (M := M) g r s F α P₀
      hχs hχt Q hy)]
  rw [sourcePairingCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  ring

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorL2Inner_rotatedTestSection_chart_pull
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source) :
    Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun
        (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun =
      ∫ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        densityOnEuclid (I := I) g α y * chartPushedRaw I α χ y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y
        ∂(MeasureTheory.Measure.map (toEuclidean : E → EuclN)
            (modelHaar (E := E))) := by
  classical
  rw [show Integration.L2.Pairing.tensorL2Inner (I := I) (M := M) g r s F.toFun
        (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun =
      ∫ x, tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
          ((DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun x)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) from rfl]
  have hcont : Continuous
      (fun x : M =>
        tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
          ((DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
            x)) :=
    sourcePairingIntegrand_continuous (I := I) (M := M) g r s F α P₀ hχs hχt
  have hsupp : tsupport
      (fun x : M =>
        tensorInnerPointwise (I := I) (M := M) g r s x (F.toFun x)
          ((DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt).toFun
            x)) ⊆
      (chartAt H α).source :=
    sourcePairingIntegrand_tsupport_subset (I := I) (M := M) g r s F α P₀ hχs
      hχt
  rw [integral_riemannianVolumeMeasure_eq_euclidean_chartTarget
    (I := I) (M := M) g α hcont hsupp]
  have hctE_meas : MeasurableSet (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).measurableSet
  refine setIntegral_congr_fun hctE_meas (fun y hy => ?_)
  rw [tensorInnerPointwise_F_rotatedTestSection_chart (I := I) (M := M)
    g r s F α P₀ hχs hχt hy]
  ring




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution
end
end SourcePairingBody


noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution




open DifferentialGeometry.Analysis.Integration.Measure.Chart
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Elliptic.Operator


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

noncomputable def lowerOrderRotationCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) (Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    EuclN → ℝ :=
  fun y =>
    ∑ p : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      CovDeriv.covDerivLowerOrderCoeff (I := I) (M := M) g r s α l Q.1 p.1 Q.2 p.2 y *
        DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y p P₀

noncomputable def covLowerOrderRotationGradCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y =>
    ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
              DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covLowerOrderRotationGradCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) (y : EuclN) :
    covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y =
      ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ := rfl

noncomputable def covLowerOrderRotationValueCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) : EuclN → ℝ :=
  fun y =>
    ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α P.1 P.2)) y *
                    lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y
                  + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α k P.1 P.2 y *
                      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                        (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y
                  + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                        g r s T α k P.1 P.2 y *
                      lowerOrderRotationCoeff (I := I) (M := M)
                        g r s α P₀ l Q y)

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covLowerOrderRotationValueCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) (y : EuclN) :
    covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y =
      ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M)
                            g r s T α P.1 P.2)) y *
                      lowerOrderRotationCoeff (I := I) (M := M)
                        g r s α P₀ l Q y
                    + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α k P.1 P.2 y *
                        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                          (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y
                    + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                          g r s T α k P.1 P.2 y *
                        lowerOrderRotationCoeff (I := I) (M := M)
                          g r s α P₀ l Q y) := rfl

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma covDerivLowerOrderTerm_rotatedTestSection_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    (l : Fin (Module.finrank ℝ E)) (Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
        (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
        α l Q.1 Q.2 y =
      lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y *
        chartPushedRaw I α χ y := by
  classical
  rw [CovDeriv.covDerivLowerOrderTerm_def, lowerOrderRotationCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [DirichletForm.rotatedTestSection_chartComp (I := I) (M := M) g r s α P₀ hχs hχt p hy]
  ring

omit [CompleteSpace E] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderIntegrand_rotated_collapse
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (hχs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ (chartAt H α).source)
    (hχt : tsupport χ ⊆ (chartAt H α).source)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    covLowerOrderIntegrand (I := I) (M := M) g r s T
        (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt) α y =
      covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y *
          chartPushedRaw I α χ y +
        ∑ l : Fin (Module.finrank ℝ E),
          covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
  classical
  rw [covLowerOrderIntegrand_def, covLowerOrderRotationValueCoeff_def]
  unfold covLowerOrderRotationGradCoeff
  have hleibniz : ∀ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∀ l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
          (chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
              α Q.1 Q.2)) y =
        DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
          chartPushedRaw I α χ y +
        DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y := fun Q l =>
    DirichletForm.euclidPartial_chartPushedRaw_rotatedTestSection_eqOn (I := I) (M := M)
      g r s α P₀ hχs hχt Q l hy
  have hsummand : ∀ P Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∀ k l : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s T α P.1 P.2)) y *
              CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
                (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
                α l Q.1 Q.2 y
            + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M) g r s
                      (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
                      α Q.1 Q.2)) y
            + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s
                  (DirichletForm.rotatedTestSection (I := I) (M := M) g r s α P₀ χ hχs hχt)
                  α l Q.1 Q.2 y) =
        DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
            (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s T α P.1 P.2)) y *
                lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y
              + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                    (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y
              + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  lowerOrderRotationCoeff (I := I) (M := M)
                    g r s α P₀ l Q y) * chartPushedRaw I α χ y +
          DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
              DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
    intro P Q k l
    rw [covDerivLowerOrderTerm_rotatedTestSection_eq (I := I) (M := M)
      g r s α P₀ hχs hχt l Q hy, hleibniz Q l]
    ring
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun Q _ => by
    rw [Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
      (fun l _ => hsummand P Q k l))]))]
  have hsplit : ∀ P Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α P.1 P.2)) y *
                  lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y
                + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                      (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y
                + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    lowerOrderRotationCoeff (I := I) (M := M)
                      g r s α P₀ l Q y) * chartPushedRaw I α χ y +
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀ *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y)) =
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α P.1 P.2)) y *
                  lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q y
                + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                      (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y
                + CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    lowerOrderRotationCoeff (I := I) (M := M)
                      g r s α P₀ l Q y)) * chartPushedRaw I α χ y +
          ∑ l : Fin (Module.finrank ℝ E),
            (∑ k : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2 y *
                DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
    intro P Q
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun Q _ => by
    rw [hsplit P Q, mul_add]))]
  simp only [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun Q _ => ?_)
    rw [mul_assoc]
  · have hLHS :
        (∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ l : Fin (Module.finrank ℝ E),
              (∑ k : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y) =
          ∑ l : Fin (Module.finrank ℝ E), ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
            ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ k : Fin (Module.finrank ℝ E),
              CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
                (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
      have h1 : ∀ P Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ∑ l : Fin (Module.finrank ℝ E),
                (∑ k : Fin (Module.finrank ℝ E),
                  DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                    CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                      g r s T α k P.1 P.2 y *
                    DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y =
            ∑ l : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
              CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
                (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
        intro P Q
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl
        (fun Q _ => h1 P Q))]
      rw [Finset.sum_congr rfl (fun P (_ : P ∈ (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s))) =>
        Finset.sum_comm (s := (Finset.univ : Finset (DirichletForm.CovChartMetricGramInv.CompIdx E r s)))
          (t := (Finset.univ : Finset (Fin (Module.finrank ℝ E)))))]
      rw [Finset.sum_comm]
    have hRHS :
        (∑ l : Fin (Module.finrank ℝ E),
          (∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
            CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
              ∑ k : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y) =
          ∑ l : Fin (Module.finrank ℝ E), ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
            ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s, ∑ k : Fin (Module.finrank ℝ E),
              CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
                (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
                    g r s T α k P.1 P.2 y *
                  DirichletForm.CovChartMetricGramInv.covChartMetricGramInv (I := I) (M := M) g r s α y Q P₀) *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l (chartPushedRaw I α χ) y := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun Q _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hLHS, hRHS]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
    [SigmaCompactSpace M] in
lemma euclidPartial_contDiffOn_target
    (α : M) (l : Fin (Module.finrank ℝ E))
    {u : EuclN → ℝ}
    (hu : ContDiffOn ℝ ∞ u (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :
    ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l u)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  have hopen : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  have hfderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have hsucc : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) u
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
      rw [show (∞ : WithTop ℕ∞) + 1 = ∞ from rfl]; exact hu
    have hfw : ContDiffOn ℝ ∞ (fderivWithin ℝ u
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      ((contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn).mp hsucc).2.2
    refine hfw.congr (fun z hz => ?_)
    exact (fderivWithin_of_isOpen (f := u) (𝕜 := ℝ) hopen hz).symm
  have hcomp : ContDiffOn ℝ ∞
      ((fun L : EuclN →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) ∘
        (fun z => fderiv ℝ u z))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfderiv
  refine hcomp.congr (fun z _ => ?_)
  rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma lowerOrderRotationCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) (Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞ (lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  refine ContDiffOn.sum (fun p _ => ?_)
  exact (CovDeriv.covDerivLowerOrderCoeff_contDiffOn (I := I) (M := M)
      g r s α l Q.1 p.1 Q.2 p.2).mul
    (DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α p P₀)

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma covDerivLowerOrderTerm_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (k : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E))
    (Jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k Idx Jdx)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
  CovDeriv.covDerivComponent_lowerOrder_contDiffOn (I := I) (M := M) g r s T α k Idx Jdx
    (fun Idx' Jdx' => chartPushedRaw_tensorChartComponentRaw_contDiffOn
      (I := I) (M := M) g r s T α Idx' Jdx')

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderRotationGradCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold covLowerOrderRotationGradCoeff
  refine ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => ?_))
  refine (CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul ?_
  refine ContDiffOn.sum (fun k _ => ?_)
  exact ((DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) g α k l).mul
      (covDerivLowerOrderTerm_contDiffOn (I := I) (M := M) g r s T α k P.1 P.2)).mul
    (DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀)

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covLowerOrderRotationValueCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞
      (covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold covLowerOrderRotationValueCoeff
  refine ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => ?_))
  refine (CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul ?_
  refine ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => ?_))
  refine (DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) g α k l).mul ?_
  have hloT : ContDiffOn ℝ ∞
      (CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k P.1 P.2)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    covDerivLowerOrderTerm_contDiffOn (I := I) (M := M) g r s T α k P.1 P.2
  have hloVc : ContDiffOn ℝ ∞
      (lowerOrderRotationCoeff (I := I) (M := M) g r s α P₀ l Q)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    lowerOrderRotationCoeff_contDiffOn (I := I) (M := M) g r s α P₀ l Q
  have hdkT : ContDiffOn ℝ ∞
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
        (chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T α P.1 P.2)))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M) g r s T α k P.1 P.2
  have hdlGinv : ContDiffOn ℝ ∞
      (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
        (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀))
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    euclidPartial_contDiffOn_target (I := I) (M := M) α l
      (DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀)
  exact ((hdkT.mul hloVc).add (hloT.mul hdlGinv)).add (hloT.mul hloVc)

noncomputable def covPrincipalRotationCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) : EuclN → ℝ :=
  fun y =>
    ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
      ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
          ∑ k : Fin (Module.finrank ℝ E),
            ∑ l : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                    (chartPushedRaw I α
                      (tensorChartComponentRaw (I := I) (M := M)
                        g r s T α P.1 P.2)) y *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                  (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covPrincipalRotationCoeff_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) (y : EuclN) :
    covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y =
      ∑ P : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
        ∑ Q : DirichletForm.CovChartMetricGramInv.CompIdx E r s,
          CovDeriv.ChartForm.covChartMetricGram (I := I) (M := M) g r s α P Q y *
            ∑ k : Fin (Module.finrank ℝ E),
              ∑ l : Fin (Module.finrank ℝ E),
                DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                      (chartPushedRaw I α
                        (tensorChartComponentRaw (I := I) (M := M)
                          g r s T α P.1 P.2)) y *
                  DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                    (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y := rfl

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma covPrincipalRotationRemainder_eq_coeff_mul
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {χ : M → ℝ} (y : EuclN) :
    DirichletForm.covPrincipalRotationRemainder (I := I) (M := M) g r s T α P₀ χ y =
      covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y *
        chartPushedRaw I α χ y := by
  classical
  rw [DirichletForm.covPrincipalRotationRemainder_def, covPrincipalRotationCoeff_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun Q _ => ?_)
  have hinner :
      (∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                (chartPushedRaw I α
                  (tensorChartComponentRaw (I := I) (M := M)
                    g r s T α P.1 P.2)) y *
            (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y *
              chartPushedRaw I α χ y)) =
        (∑ k : Fin (Module.finrank ℝ E),
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid (I := I) g α k l y *
                DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
                  (chartPushedRaw I α
                    (tensorChartComponentRaw (I := I) (M := M)
                      g r s T α P.1 P.2)) y *
              DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
                (DirichletForm.gramInvEntry (I := I) (M := M) g r s α Q P₀) y) * chartPushedRaw I α χ y := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  rw [hinner, ← mul_assoc]

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem covPrincipalRotationCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) :
    ContDiffOn ℝ ∞ (covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  classical
  unfold covPrincipalRotationCoeff
  refine ContDiffOn.sum (fun P _ => ContDiffOn.sum (fun Q _ => ?_))
  refine (CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q).mul ?_
  refine ContDiffOn.sum (fun k _ => ContDiffOn.sum (fun l _ => ?_))
  refine ((DifferentialGeometry.Geometry.Coordinates.chartInvGramEuclid_contDiffOn (I := I) g α k l).mul ?_).mul ?_
  · exact euclidPartial_chartPushedRaw_contDiffOn (I := I) (M := M)
      g r s T α k P.1 P.2
  · exact euclidPartial_contDiffOn_target (I := I) (M := M) α l
      (DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀)

noncomputable def weightedGradCoeff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) : EuclN → ℝ :=
  fun y => densityOnEuclid (I := I) g α y *
    covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma weightedGradCoeff_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) :
    weightedGradCoeff (I := I) (M := M) g r s T α P₀ l =
      (fun y => densityOnEuclid (I := I) g α y *
        covLowerOrderRotationGradCoeff (I := I) (M := M) g r s T α P₀ l y) :=
  rfl

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem weightedGradCoeff_contDiffOn
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
  rw [weightedGradCoeff_eq]
  exact (densityOnEuclid_contDiffOn (I := I) g α).mul
    (covLowerOrderRotationGradCoeff_contDiffOn (I := I) (M := M) g r s T α P₀ l)

noncomputable def tensorComponentWeakRHS
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s) : EuclN → ℝ := by
  classical
  exact fun y =>
    if y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α then
      densityOnEuclid (I := I) g α y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y -
        densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y -
        densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y +
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y
    else 0

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentWeakRHS_apply_of_mem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {y : EuclN} (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y =
      densityOnEuclid (I := I) g α y *
          sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y -
        densityOnEuclid (I := I) g α y *
          covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y -
        densityOnEuclid (I := I) g α y *
          covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y +
        ∑ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y := by
  unfold tensorComponentWeakRHS
  rw [ite_eq_left hy]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma tensorComponentWeakRHS_apply_of_notMem
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {y : EuclN} (hy : y ∉ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y = 0 := by
  unfold tensorComponentWeakRHS
  rw [ite_eq_right hy]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_eq_zero_off_closed
    {u : EuclN → ℝ} {C : Set EuclN} (hC : IsClosed C)
    (hu : ∀ z, z ∉ C → u z = 0)
    (l : Fin (Module.finrank ℝ E)) {y : EuclN} (hy : y ∉ C) :
    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l u y = 0 := by
  classical
  have hy_nhds : Cᶜ ∈ 𝓝 y := hC.isOpen_compl.mem_nhds hy
  have hu_evt : u =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    Filter.eventually_of_mem hy_nhds (fun z hz => hu z hz)
  rw [DifferentialGeometry.Geometry.Coordinates.euclidPartial_def, Filter.EventuallyEq.fderiv_eq hu_evt,
    fderiv_const_apply, zero_apply]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
private lemma euclidPartial_eq_zero_of_open_zero
    {u : EuclN → ℝ} {U : Set EuclN} (hU : IsOpen U) {y : EuclN} (hy : y ∈ U)
    (hu : ∀ z ∈ U, u z = 0) (l : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l u y = 0 := by
  classical
  have hu_evt : u =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    Filter.eventually_of_mem (hU.mem_nhds hy) (fun z hz => hu z hz)
  rw [DifferentialGeometry.Geometry.Coordinates.euclidPartial_def, Filter.EventuallyEq.fderiv_eq hu_evt,
    fderiv_const_apply, zero_apply]

omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tensorComponentEuclid_eq_zero_off_image
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (P : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    {y : EuclN}
    (hy : y ∉ toEuclidean '' ((extChartAt I α) '' tsupport S.toFun)) :
    tensorComponentEuclid (I := I) (M := M) g r s S α P y = 0 := by
  classical
  by_cases hyT : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
  · rw [tensorComponentEuclid_def]
    refine chartPushedRaw_eq_zero_off_image_tsupport (I := I) (M := M)
      (u := tensorChartComponentRaw (I := I) (M := M) g r s S α P.1 P.2)
      α hyT (fun hmem => hy ?_)
    have hsub := tensorChartComponentRaw_tsupport_subset (I := I) (M := M)
      g r s S α P.1 P.2
    exact (Set.image_mono (Set.image_mono hsub)) hmem
  · exact tensorComponentEuclid_apply_of_notMem (I := I) (M := M) g r s S α P hyT

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma image_tsupport_isCompact
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (hS_support : tsupport S.toFun ⊆ (chartAt H α).source) :
    IsCompact (toEuclidean '' ((extChartAt I α) '' tsupport S.toFun)) := by
  have hcontOn : ContinuousOn (extChartAt I α) (tsupport S.toFun) := by
    refine (continuousOn_extChartAt (I := I) α).mono ?_
    intro x hx
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact hS_support hx
  have hTcompact : IsCompact (tsupport S.toFun) := S.hasCompactSupport
  have himg1 : IsCompact ((extChartAt I α) '' tsupport S.toFun) :=
    hTcompact.image_of_continuousOn hcontOn
  exact himg1.image (toEuclidean (E := E)).continuous

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private lemma image_tsupport_subset_target
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) (α : M)
    (hS_support : tsupport S.toFun ⊆ (chartAt H α).source) :
    toEuclidean '' ((extChartAt I α) '' tsupport S.toFun) ⊆
      Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α := by
  rintro y ⟨w, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨(extChartAt I α) x, ?_, rfl⟩
  have hx_source : x ∈ (extChartAt I α).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact hS_support hx
  exact (extChartAt I α).map_source hx_source

omit [CompleteSpace E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem tensorComponentWeakRHS_contDiff
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T F : SmoothCcTensor g r s) (α : M)
    (P₀ : DirichletForm.CovChartMetricGramInv.CompIdx E r s)
    (hT_support : tsupport T.toFun ⊆ (chartAt H α).source)
    (hF_support : tsupport F.toFun ⊆ (chartAt H α).source) :
    ContDiff ℝ ∞
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀) := by
  classical
  have hopen : IsOpen (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α
  set CT : Set EuclN := toEuclidean '' ((extChartAt I α) '' tsupport T.toFun)
    with hCT_def
  set CF : Set EuclN := toEuclidean '' ((extChartAt I α) '' tsupport F.toFun)
    with hCF_def
  have hCT_compact : IsCompact CT :=
    image_tsupport_isCompact (I := I) (M := M) g r s T α hT_support
  have hCF_compact : IsCompact CF :=
    image_tsupport_isCompact (I := I) (M := M) g r s F α hF_support
  have hCT_target : CT ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    image_tsupport_subset_target (I := I) (M := M) g r s T α hT_support
  have hCF_target : CF ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    image_tsupport_subset_target (I := I) (M := M) g r s F α hF_support
  have hK'_compact : IsCompact (CT ∪ CF) := hCT_compact.union hCF_compact
  have hK'_target : CT ∪ CF ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    Set.union_subset hCT_target hCF_target
  have hdensity : ContDiffOn ℝ ∞ (densityOnEuclid (I := I) g α)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    densityOnEuclid_contDiffOn (I := I) g α
  have hsp : ContDiffOn ℝ ∞
      (sourcePairingCoeff (I := I) (M := M) g r s F α P₀)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    classical
    refine ContDiffOn.sum (fun Q _ => ?_)
    refine ContDiffOn.mul ?_ ?_
    · exact DirichletForm.covChartMetricGramInv_entry_contDiffOn (I := I) (M := M) g r s α Q P₀
    · refine ContDiffOn.sum (fun P _ => ?_)
      refine ContDiffOn.mul ?_ ?_
      · exact CovDeriv.covChartMetricGram_contDiffOn (I := I) (M := M) g r s α P Q
      · exact tensorComponentEuclid_contDiffOn (I := I) (M := M) g r s F α P
  have hbody : ContDiffOn ℝ ∞
      (fun y : EuclN =>
        densityOnEuclid (I := I) g α y *
            sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y -
          densityOnEuclid (I := I) g α y *
            covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y -
          densityOnEuclid (I := I) g α y *
            covLowerOrderRotationValueCoeff (I := I) (M := M) g r s T α P₀ y +
          ∑ l : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
              (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have hgrad : ∀ l : Fin (Module.finrank ℝ E),
        ContDiffOn ℝ ∞
          (DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
      intro l
      refine euclidPartial_contDiffOn_target (I := I) (M := M) α l ?_
      exact hdensity.mul (covLowerOrderRotationGradCoeff_contDiffOn
        (I := I) (M := M) g r s T α P₀ l)
    refine (((hdensity.mul hsp).sub
      (hdensity.mul (covPrincipalRotationCoeff_contDiffOn
        (I := I) (M := M) g r s T α P₀))).sub
      (hdensity.mul (covLowerOrderRotationValueCoeff_contDiffOn
        (I := I) (M := M) g r s T α P₀))).add ?_
    exact ContDiffOn.sum (fun l _ => hgrad l)
  have hcontDiffOn : ContDiffOn ℝ ∞
      (tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    refine hbody.congr (fun y hy => ?_)
    exact (tensorComponentWeakRHS_apply_of_mem (I := I) (M := M)
      g r s T F α P₀ hy)
  have hzero : ∀ y, y ∉ CT ∪ CF →
      tensorComponentWeakRHS (I := I) (M := M) g r s T F α P₀ y = 0 := by
    intro y hy
    have hyCT : y ∉ CT := fun h => hy (Or.inl h)
    have hyCF : y ∉ CF := fun h => hy (Or.inr h)
    by_cases hyT : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
    · rw [tensorComponentWeakRHS_apply_of_mem (I := I) (M := M)
        g r s T F α P₀ hyT]
      have hS0 : sourcePairingCoeff (I := I) (M := M) g r s F α P₀ y = 0 := by
        unfold sourcePairingCoeff
        refine Finset.sum_eq_zero (fun Q _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun P _ => ?_))
        rw [tensorComponentEuclid_eq_zero_off_image (I := I) (M := M)
          g r s F α P (by rw [← hCF_def]; exact hyCF), mul_zero]
      have hpush_zero : ∀ (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          ∀ z, z ∉ CT →
            chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx) z = 0 := by
        intro Idx Jdx z hz
        by_cases hzT : z ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
        · refine chartPushedRaw_eq_zero_off_image_tsupport (I := I) (M := M)
            (u := tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx)
            α hzT (fun hmem => hz ?_)
          have hsub := tensorChartComponentRaw_tsupport_subset (I := I) (M := M)
            g r s T α Idx Jdx
          rw [hCT_def]
          exact (Set.image_mono (Set.image_mono hsub)) hmem
        · exact chartPushedRaw_apply_of_notMem (I := I) (M := M) α _ hzT
      have hClosedCT : IsClosed CT := hCT_compact.isClosed
      have hdkT_zero : ∀ (k : Fin (Module.finrank ℝ E))
          (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) k
            (chartPushedRaw I α
              (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx)) y = 0 :=
        fun k Idx Jdx => euclidPartial_eq_zero_off_closed (E := E) hClosedCT
          (hpush_zero Idx Jdx) k hyCT
      have hloT_zero : ∀ (k : Fin (Module.finrank ℝ E))
          (Idx : Fin r → Fin (Module.finrank ℝ E))
          (Jdx : Fin s → Fin (Module.finrank ℝ E)),
          CovDeriv.covDerivLowerOrderTerm (I := I) (M := M) g r s T α k Idx Jdx y = 0 := by
        intro k Idx Jdx
        rw [CovDeriv.covDerivLowerOrderTerm_def]
        refine Finset.sum_eq_zero (fun p _ => ?_)
        have hraw0 : tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) = 0 := by
          have := hpush_zero p.1 p.2 y hyCT
          by_cases hyT' : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
          · rwa [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hyT'] at this
          · exact absurd hyT hyT'
        rw [hraw0, mul_zero]
      have hP0 : covPrincipalRotationCoeff (I := I) (M := M) g r s T α P₀ y = 0 := by
        rw [covPrincipalRotationCoeff_def]
        refine Finset.sum_eq_zero (fun P _ => ?_)
        refine Finset.sum_eq_zero (fun Q _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun k _ => ?_))
        refine Finset.sum_eq_zero (fun l _ => ?_)
        rw [hdkT_zero k P.1 P.2]; ring
      have hV0 : covLowerOrderRotationValueCoeff (I := I) (M := M)
          g r s T α P₀ y = 0 := by
        rw [covLowerOrderRotationValueCoeff_def]
        refine Finset.sum_eq_zero (fun P _ => ?_)
        refine Finset.sum_eq_zero (fun Q _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun k _ => ?_))
        refine Finset.sum_eq_zero (fun l _ => ?_)
        rw [hdkT_zero k P.1 P.2, hloT_zero k P.1 P.2]; ring
      have hGrad0 : ∀ l : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Coordinates.euclidPartial (E := E) l
            (weightedGradCoeff (I := I) (M := M) g r s T α P₀ l) y = 0 := by
        intro l
        have hUopen : IsOpen
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \ CT) :=
          hopen.sdiff hClosedCT
        have hyU : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α \ CT :=
          ⟨hyT, hyCT⟩
        refine euclidPartial_eq_zero_of_open_zero (E := E) hUopen hyU
          (fun z hz => ?_) l
        unfold weightedGradCoeff
        refine mul_eq_zero_of_right _ ?_
        rw [covLowerOrderRotationGradCoeff_def]
        refine Finset.sum_eq_zero (fun P _ => ?_)
        refine Finset.sum_eq_zero (fun Q _ => ?_)
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun k _ => ?_))
        have hloT_z : CovDeriv.covDerivLowerOrderTerm (I := I) (M := M)
            g r s T α k P.1 P.2 z = 0 := by
          rw [CovDeriv.covDerivLowerOrderTerm_def]
          refine Finset.sum_eq_zero (fun p _ => ?_)
          have hraw0 : tensorChartComponentRaw (I := I) (M := M) g r s T α p.1 p.2
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm z)) = 0 := by
            have hpz := hpush_zero p.1 p.2 z hz.2
            rwa [chartPushedRaw_apply_of_mem (I := I) (M := M) α _ hz.1] at hpz
          rw [hraw0, mul_zero]
        rw [hloT_z]; ring
      rw [hS0, hP0, hV0]
      simp only [mul_zero, sub_zero, zero_add]
      exact Finset.sum_eq_zero (fun l _ => hGrad0 l)
    · exact tensorComponentWeakRHS_apply_of_notMem (I := I) (M := M)
        g r s T F α P₀ hyT
  refine ContDiffOn.contDiff_of_tsupport_subset hcontDiffOn hopen ?_
  refine (closure_minimal ?_ hK'_compact.isClosed).trans hK'_target
  intro z hz
  rw [Function.mem_support] at hz
  by_contra hzK
  exact hz (hzero z hzK)




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution
