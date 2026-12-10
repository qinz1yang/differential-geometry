module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.RiemannFixedFrameBicontraction
public import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.MetricTraceFrame
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import all DifferentialGeometry.Geometry.TensorField.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Finite.Prod
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.NhdsWithin

@[expose] public section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Perturbation
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem correctionField_metricPerturbationPath_chartRiemannTensor_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (i j k l : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => chartRiemannTensor (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α i j k l (extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' α
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartRiemannTensor_joint_contDiffAt (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ') α hG i j k l hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartRiemannTensor (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) α i j k l r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  exact (hentryM.comp_contMDiffWithinAt p hmoveAt).congr
    (fun q _ => rfl) rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem correctionField_metricPerturbationPath_chartChristoffel_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (i j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ChartBridge.Christoffel.chartChristoffel (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α i j k (extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' α
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartChristoffel_joint_contDiffAt (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ') α hG i j k hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => ChartBridge.Christoffel.chartChristoffel (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) α i j k r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  exact (hentryM.comp_contMDiffWithinAt p hmoveAt).congr
    (fun q _ => rfl) rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma chartGramMatrix_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (i j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 i j)
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hG := metricPerturbationPath_chartGramFamilyJointSmoothOn (I := I) g₀ T T' hδ hδ' α
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := hG i j hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) α i j r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  refine (hentryM.comp_contMDiffWithinAt p hmoveAt).congr ?_ ?_
  · intro q hq
    have hqx : q.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hq.1
    rw [Function.comp_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, (extChartAt I α).left_inv hqx]
  · rw [Function.comp_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, (extChartAt I α).left_inv hxsrc]

omit [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma chartInvGramMatrix_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (α : M) (i j : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => chartInvGramMatrix (I := I) g₀ α p.1 i j)
      ((chartAt H α).source ×ˢ S) := by
  classical
  have hG := DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartGramFamilyJointSmoothOn_const (I := I) g₀ α S
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst (fun p hp => hp.1)
  intro p hp
  obtain ⟨hx, hs⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.chartInvGramOnE_joint_contDiffAt (I := I) (fun _ : ℝ => g₀) α hG i j hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartInvGramOnE (I := I) g₀ α i j r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  refine (hentryM.comp_contMDiffWithinAt p hmoveAt).congr ?_ ?_
  · intro q hq
    have hqx : q.1 ∈ (extChartAt I α).source := by rw [extChartAt_source (I := I)]; exact hq.1
    rw [Function.comp_apply, chartInvGramOnE_def, (extChartAt I α).left_inv hqx]
  · rw [Function.comp_apply, chartInvGramOnE_def, (extChartAt I α).left_inv hxsrc]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma omAppChartBasisVec_jointContMDiffOn
    (om : Cₛ^∞⟮I; DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E, fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I
      x⟯)
    (α : M) (p : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun q : M × ℝ => (om q.1) (fun _ : Fin 1 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p q.1))
      ((chartAt H α).source ×ˢ S) := by
  classical
  intro p₀ hp₀
  have hOmon : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I z) q.1 (om q.1))
      ((chartAt H α).source ×ˢ S) :=
    (om.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
  have hOmAt := hOmon p₀ hp₀
  have hvbasis : ∀ i : Fin 1, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) q.1
        (![fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p b] i q.1))
      ((chartAt H α).source ×ˢ S) p₀ := by
    intro i
    fin_cases i
    exact (DifferentialGeometry.Geometry.Metric.Family.InverseMetric.chartBasisVec_jointContMDiffOn (I := I) α p p₀
      ⟨hp₀.1, Set.mem_univ _⟩).mono (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have happly := Multilinear.Bundle.contMDiffWithinAt_section_apply_prod (I := I) 1
    (s := (chartAt H α).source ×ˢ S) (p₀ := p₀)
    (fun b : M => om b) hOmAt
    (![fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p b]) hvbasis
  have hcoe : ∀ q : M × ℝ,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (om q.1)
          (fun i : Fin 1 => ![fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p b] i q.1) =
        (om q.1) (fun _ : Fin 1 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p q.1) := by
    intro q
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel]
    rw [tensor0SSpace_continuousLinearEquiv_apply]
    refine congrArg (fun w : Fin 1 → TangentSpace I q.1 => (om q.1) w) ?_
    funext i
    fin_cases i
    rfl
  refine happly.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q _
    exact (hcoe q).symm
  · exact (hcoe p₀).symm

private noncomputable def correctionField_outerPairBilinChartα (g : SmoothRiemannianMetric I M) (α : M)
    {x : M} (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        (chartInvGramMatrix (I := I) g α x k l * K X (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x)) •
          (ContinuousLinearMap.flip Dd (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x))
      map_add' := fun X X' => by
        ext Y'
        simp only [add_apply, FunLike.coe_sum,
          FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.flip_apply, map_add, smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring
      map_smul' := fun c X => by
        ext Y'
        simp only [smul_apply, FunLike.coe_sum,
          FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        ring }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma correctionField_outerPairBilinChartα_apply (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (X X' : TangentSpace I x) :
    correctionField_outerPairBilinChartα (I := I) g α K Dd X X' =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x k l *
          (K X (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) *
            Dd X' (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x)) := by
  rw [correctionField_outerPairBilinChartα, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  simp only [sum_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma correctionField_double_frame_bilin_trace_chartα
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (K Dd : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    ∑ a, ∑ b, K (B a) (B b) * Dd (B a) (B b) =
      ∑ m, ∑ n, chartInvGramMatrix (I := I) g α x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g α x k l *
          (K (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) *
            Dd (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x))) := by
  classical
  have hinner : ∀ a, ∑ b, K (B a) (B b) * Dd (B a) (B b) =
      correctionField_outerPairBilinChartα (I := I) g α K Dd (B a) (B a) := by
    intro a
    rw [correctionField_outerPairBilinChartα_apply]
    have h := orthonormal_basis_bilin_trace_chartα (I := I) g α hxbase
      (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.innerPairBilin (I := I) x K Dd (B a)) B hB
    simp only [Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.innerPairBilin_apply, smul_eq_mul] at h
    rw [h]
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  have hout := orthonormal_basis_bilin_trace_chartα (I := I) g α hxbase
    (correctionField_outerPairBilinChartα (I := I) g α K Dd) B hB
  simp only [smul_eq_mul] at hout
  rw [hout]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [correctionField_outerPairBilinChartα_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma correctionField_riemannBiContrFib_toModel_chartα
    (g : SmoothRiemannianMetric I M) (α : M) {x : M}
    (hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (D : Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) g x D) v =
      2 * ∑ m, ∑ n, chartInvGramMatrix (I := I) g α x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g α x k l *
          (g.inner x (riemannOp (leviCivitaConnection (I := I) g) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x))
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
            Tensor0SSpace.eval D
              ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n x,
                DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x])) := by
  classical
  set Bf : Fin (Module.finrank ℝ E) → TangentSpace I x :=
    fun a => smoothOrthoFrame (I := I) g x a x with hBf
  have hBf_on : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (Bf i) (Bf j) = if i = j then (1 : ℝ) else 0 := fun i j =>
    smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  change Tensor0SSpace.eval (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) g x D)
      (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)) = _
  rw [Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib, Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFibFixedFrame_eval]
  refine congrArg (fun t => (2 : ℝ) * t) ?_
  let Dt : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ :=
    tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x D
  have hDt (p q : TangentSpace I x) :
      (DifferentialGeometry.Analysis.Multilinear.Curry.biForm₂ToModel (TangentSpace I x)).symm Dt p q =
        Tensor0SSpace.eval D ![p, q] := by
    rw [DifferentialGeometry.Analysis.Multilinear.Curry.biForm₂ToModel_symm_apply]
    rfl
  have hsummand : ∀ a b : Fin (Module.finrank ℝ E),
      g.inner x (riemannOp (leviCivitaConnection (I := I) g) x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
          (Bf a) (Bf b))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
          Tensor0SSpace.eval D ![Bf a, Bf b] =
        Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.frameRiemannKernel (I := I) g x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) (Bf a) (Bf b) *
          (DifferentialGeometry.Analysis.Multilinear.Curry.biForm₂ToModel (TangentSpace I x)).symm Dt (Bf a) (Bf b) :=
    fun a b => by
      rw [Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.frameRiemannKernel_apply, hDt]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hsummand a b))]
  rw [correctionField_double_frame_bilin_trace_chartα (I := I) g α hxbase
    (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.frameRiemannKernel (I := I) g x
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)))
    ((DifferentialGeometry.Analysis.Multilinear.Curry.biForm₂ToModel (TangentSpace I x)).symm Dt) Bf hBf_on]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
  refine congrArg (fun t => chartInvGramMatrix (I := I) g α x m n * t) ?_
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  rw [Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.frameRiemannKernel_apply, hDt]

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma correctionField_riemannChartLoweredScalar_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (α : M) (i j k l : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner p.1
        (riemannOp (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)) p.1
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i p.1)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j p.1)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k p.1))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hRm : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ m : Fin (Module.finrank ℝ E),
        chartRiemannTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α k i j m
            (extChartAt I α p.1) *
          DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 m l)
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine contMDiffOn_finsetSum (fun m _ => ?_)
    have hriem := correctionField_metricPerturbationPath_chartRiemannTensor_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' α k i j m
    have hgram := chartGramMatrix_metricPerturbationPath_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' α m l
    exact hriem.mul hgram
  refine hRm.congr (fun p hp => ?_)
  obtain ⟨hx, _hs⟩ := hp
  have hxgood : p.1 ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α, extChartAt_source (I := I)]
    exact hx
  set gs := metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2 with hgs
  rw [riemannOp_chartBasisVec_alpha_eq (I := I) gs α k i j hxgood]
  rw [map_sum]
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_smul, smul_apply, smul_eq_mul]
  rw [g_inner_eq_chartGramMatrix_basis (I := I) gs α p.1 m l, mul_comm]

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma correctionField_riemannBiContrFibAppY_chartCoord_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Y : Cₛ^∞⟮I; DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E, fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I
      x⟯)
    (α : M) (σ : Fin 2 → Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.eval
        (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1))
        ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 0) p.1,
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 1) p.1])
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hYbasis : ∀ n l : Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Tensor0SSpace.eval (Y p.1)
          ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n p.1, DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l p.1])
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro n l p₀ hp₀
    have hYon : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
        (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
          (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 (Y p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
      (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst).mono (Set.subset_univ _)
    have hYmdiff := hYon p₀ hp₀
    have hvbasis : ∀ i : Fin 2, ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
          (![fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n b,
              fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b] i p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p₀ := by
      intro i
      fin_cases i
      · exact (DifferentialGeometry.Geometry.Metric.Family.InverseMetric.chartBasisVec_jointContMDiffOn (I := I) α n p₀
          ⟨hp₀.1, Set.mem_univ _⟩).mono
          (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
      · exact (DifferentialGeometry.Geometry.Metric.Family.InverseMetric.chartBasisVec_jointContMDiffOn (I := I) α l p₀
          ⟨hp₀.1, Set.mem_univ _⟩).mono
          (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    have happly := Multilinear.Bundle.contMDiffWithinAt_section_apply_prod (I := I) 2
      (s := (chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) (p₀ := p₀)
      (fun b : M => Y b) hYmdiff
      (![fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n b,
          fun b : M => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l b]) hvbasis
    refine happly.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      congr 1
      funext i; fin_cases i <;> rfl
    · congr 1; funext i; fin_cases i <;> rfl
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => 2 * ∑ m, ∑ n, chartInvGramMatrix (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 k l *
          ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner p.1
              (riemannOp (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)) p.1
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 0) p.1)
                (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α m p.1) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k p.1))
              (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 1) p.1) *
            Tensor0SSpace.eval (Y p.1)
              ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α n p.1,
                DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l p.1])))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine (contMDiffOn_const (c := (2 : ℝ))).mul ?_
    refine contMDiffOn_finsetSum (fun m _ => contMDiffOn_finsetSum (fun n _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α m n).mul
      ?_
    refine contMDiffOn_finsetSum (fun k _ => contMDiffOn_finsetSum (fun l _ => ?_))
    refine (metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α k l).mul
      ?_
    refine (correctionField_riemannChartLoweredScalar_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
      α (σ 0) m k (σ 1)).mul ?_
    exact hYbasis n l
  refine hcomb.congr (fun p hp => ?_)
  obtain ⟨hx, _hs⟩ := hp
  have hxbase : p.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hx
  let vT : Fin 2 → TangentSpace I p.1 :=
    ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 0) p.1,
      DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 1) p.1]
  let vE : Fin 2 → E :=
    fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p.1 (vT i)
  have h := correctionField_riemannBiContrFib_toModel_chartα (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxbase (Y p.1) vE
  simpa [vT, vE, Tensor0SSpace.toModel_apply_tangent] using h

omit [CompactSpace M] [SigmaCompactSpace M] in
private lemma correctionField_riemannBiContrFibAppY_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (Y : Cₛ^∞⟮I; DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E, fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I
      x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 (Y p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  set gfam : ℝ → SmoothRiemannianMetric I M := fun s => metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
    with hgfam
  set S := metricPerturbationPathDomain (δ := δ) (δ' := δ') with hS
  intro p₀ hp₀
  set α := p₀.1 with hα
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) α with he
  set Bcmm := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) 2 with hBcmm
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbaseT : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) α
  have hαbase : α ∈ e.baseSet := by
    rw [he]; exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ S ∈ nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ S,
      (chartAt H α).open_source.prod metricPerturbationPathDomain_isOpen, ⟨hαsource, hp₀.2⟩, fun q hq => hq.1⟩
  have hcoordEach : ∀ σ : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam p.2) p.1 (Y p.1)⟩).2 σ)
        ((Set.univ : Set M) ×ˢ S) p₀ := by
    intro σ
    have hscal := correctionField_riemannBiContrFibAppY_chartCoord_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' Y α σ
    have hscalAt := (hscal p₀ ⟨hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {q : M × ℝ}, q.1 ∈ e.baseSet →
        Bcmm.repr (e ⟨q.1, Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1)⟩).2 σ =
          Tensor0SSpace.eval (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1))
            ![DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 0) q.1,
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 1) q.1] := by
      intro q hqbase
      rw [continuousMultilinearMap_basis_repr]
      have hcoe : (e ⟨q.1,
          Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1)⟩).2 =
          (e.linearMapAt ℝ q.1) (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1)) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hqbase) _).symm
      rw [hcoe]
      have happly := Multilinear.Bundle.tensor0SBundle_linearMapAt_apply_of_mem (I := I) α q.1 hqbase
        (Tensor0SSpace.toModel (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1)))
        (fun j => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (σ j))
      rw [Tensor0SSpace.toModel,
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm_apply_apply] at happly
      rw [happly]
      change Tensor0SSpace.eval (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam q.2) q.1 (Y q.1))
          (fun j => (trivializationAt E (TangentSpace I) α).symmL ℝ q.1
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (σ j))) = _
      congr 1
      funext j
      fin_cases j <;> rfl
    refine hscalAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with q hq
      have hqbaseT : q.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hq.1
      have hqbase : q.1 ∈ e.baseSet := by rw [he]; exact hqbaseT
      exact hcoordinates hqbase
    · exact hcoordinates hαbase
  have hcoordVec : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p : M × ℝ => fun σ : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr (e ⟨p.1, Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam p.2) p.1 (Y p.1)⟩).2 σ)
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    contMDiffWithinAt_pi_module_iff.mpr (fun σ => hcoordEach σ)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => (e ⟨p.1,
        Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam p.2) p.1 (Y p.1)⟩).2)
      ((Set.univ : Set M) ×ˢ S) p₀ := by
    have hequiv := (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
      (x := Bcmm.equivFun
        (e ⟨p₀.1, Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) (gfam p₀.2) p₀.1 (Y p₀.1)⟩).2)).comp_contMDiffWithinAt
      p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

omit [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma raisedKoszulVec_metricPerturbationPath_chartBasis_expansion
    (g₀ : SmoothRiemannianMetric I M) (g₁ : SmoothRiemannianMetric I M) (α : M)
    {x : M} (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (j k : Fin (Module.finrank ℝ E)) :
    Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulVec (I := I) g₀ g₁ x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) =
      ∑ p : Fin (Module.finrank ℝ E),
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g₀ α x p l *
            (∑ q : Fin (Module.finrank ℝ E),
              (ChartBridge.Christoffel.chartChristoffel (I := I) g₁ α k j q (extChartAt I α x) -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α k j q (extChartAt I α x)) *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) g₁ α x q l)) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α p x := by
  classical
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hx
  set W : TangentSpace I x := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) g₁ g₀ x
    (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) with hW
  set cvx : TangentSpace I x →ₗ[ℝ] ℝ := (g₁.inner x W).toLinearMap with hcvx
  have hraisedeq : Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulVec (I := I) g₀ g₁ x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k x) =
      DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g₀ x cvx := by
    rw [Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulVec_apply, inverseMetricSharpFib_apply]
    refine congrArg
      (fun t => DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g₀ x t) ?_
    ext w
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply,
      DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
    rfl
  rw [hraisedeq, metricSharp_eq_chartBasis_sum (I := I) g₀ α cvx hxbase]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  congr 1
  show cvx (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x) = _
  rw [hcvx]
  change g₁.inner x W (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α l x) = _
  rw [hW, DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.connectionDifference_chartBasis_pair_eq_sum (I := I) g₁ g₀ α hx j k]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_smul, smul_apply, smul_eq_mul]
  rw [g_inner_eq_chartGramMatrix_basis (I := I) g₁ α x q l]

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma correctionField_raisedKoszulFibAppOm_chartCoord_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (om : Cₛ^∞⟮I; DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E, fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I
      x⟯)
    (α : M) (σ : Fin 2 → Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.eval (om p.1) (fun _ : Fin 1 =>
        Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulVec (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 0) p.1)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ 1) p.1)))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hcomb : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ r : Fin (Module.finrank ℝ E),
        (∑ l : Fin (Module.finrank ℝ E),
          chartInvGramMatrix (I := I) g₀ α p.1 r l *
            (∑ q : Fin (Module.finrank ℝ E),
              (ChartBridge.Christoffel.chartChristoffel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α (σ 1) (σ 0) q
                  (extChartAt I α p.1) -
                ChartBridge.Christoffel.chartChristoffel (I := I) g₀ α (σ 1) (σ 0) q (extChartAt I α p.1)) *
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 q l)) *
          Tensor0SSpace.eval (om p.1) (fun _ : Fin 1 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α r p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine contMDiffOn_finsetSum (fun r _ => ?_)
    refine ContMDiffOn.mul ?_ (omAppChartBasisVec_jointContMDiffOn (I := I) om α r)
    refine contMDiffOn_finsetSum (fun l _ => ?_)
    refine (chartInvGramMatrix_jointContMDiffOn (I := I) g₀ α r l).mul ?_
    refine contMDiffOn_finsetSum (fun q _ => ?_)
    refine ContMDiffOn.mul ?_
      (chartGramMatrix_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' α q l)
    refine ContMDiffOn.sub ?_ ?_
    · have hΓs := correctionField_metricPerturbationPath_chartChristoffel_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
        α (σ 1) (σ 0) q
      exact hΓs.mono (fun z hz => ⟨hz.1, hz.2⟩)
    · exact Variation.contMDiffOn_chartChristoffel_const (I := I) g₀ α (σ 1) (σ 0) q
  refine hcomb.congr (fun p hp => ?_)
  obtain ⟨hx, _hs⟩ := hp
  have hxgood : p.1 ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α, extChartAt_source (I := I)]
    exact hx
  rw [raisedKoszulVec_metricPerturbationPath_chartBasis_expansion (I := I) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α hxgood (σ 0) (σ 1)]
  set φ : TangentSpace I p.1 →L[ℝ] ℝ :=
    continuousMultilinearCurryFin1 ℝ (TangentSpace I p.1) ℝ
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 p.1 (om p.1)) with hφ
  have hφapply : ∀ v : TangentSpace I p.1,
      Tensor0SSpace.eval (om p.1) (fun _ : Fin 1 => v) = φ v := by
    intro v; rw [hφ, continuousMultilinearCurryFin1_apply]; rfl
  rw [hφapply]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [map_smul, smul_eq_mul, hφapply, mul_comm]

omit [BoundarylessManifold I M] [CompactSpace M] [I.Boundaryless] [T2Space M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma correctionField_tensor2Section_jointContMDiffOn_of_chartCoord
    (K : (p : M × ℝ) → DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1)
    (S : Set ℝ) (hS : IsOpen S)
    (hK : ∀ (α : M) (σ : Fin 2 → Fin (Module.finrank ℝ E)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Tensor0SSpace.eval (K p) (fun j : Fin 2 =>
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ j) p.1))
        ((chartAt H α).source ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1 (K p))
      ((Set.univ : Set M) ×ˢ S) := by
  classical
  intro p₀ hp₀
  set α := p₀.1 with hα
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) α with he
  set Bcmm := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) 2 with hBcmm
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  change ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
    𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E) ∞
    (fun p : M × ℝ => (e ⟨p.1, K p⟩).2) ((Set.univ : Set M) ×ˢ S) p₀
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbaseT : α ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) α
  have hαbase : α ∈ e.baseSet := by
    rw [he]; exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ S ∈ nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ S,
      (chartAt H α).open_source.prod hS, ⟨hαsource, hp₀.2⟩, fun q hq => hq.1⟩
  have hcoordEach : ∀ σ : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, K p⟩).2 σ)
        ((Set.univ : Set M) ×ˢ S) p₀ := by
    intro σ
    have hscalAt := (hK α σ p₀ ⟨hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {q : M × ℝ}, q.1 ∈ e.baseSet →
        Bcmm.repr (e ⟨q.1, K q⟩).2 σ =
          Tensor0SSpace.eval (K q) (fun j : Fin 2 =>
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α (σ j) q.1) := by
      intro q hqbase
      rw [continuousMultilinearMap_basis_repr]
      have hcoe : (e ⟨q.1, K q⟩).2 =
          (e.linearMapAt ℝ q.1) (K q) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hqbase) _).symm
      rw [hcoe]
      have happly := Multilinear.Bundle.tensor0SBundle_linearMapAt_apply_of_mem (I := I) α q.1 hqbase
        (Tensor0SSpace.toModel
          (K q))
        (fun j => (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) (σ j))
      rw [Tensor0SSpace.toModel,
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 q.1).symm_apply_apply] at happly
      rw [happly]
      rfl
    refine hscalAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with q hq
      have hqbaseT : q.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hq.1
      have hqbase : q.1 ∈ e.baseSet := by rw [he]; exact hqbaseT
      exact hcoordinates hqbase
    · exact hcoordinates hαbase
  have hcoordVec : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p : M × ℝ => fun σ : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr (e ⟨p.1, K p⟩).2 σ)
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    contMDiffWithinAt_pi_module_iff.mpr (fun σ => hcoordEach σ)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ => (e ⟨p.1, K p⟩).2)
      ((Set.univ : Set M) ×ˢ S) p₀ := by
    have hequiv := (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
      (x := Bcmm.equivFun
        (e ⟨p₀.1, K p₀⟩).2)).comp_contMDiffWithinAt
      p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with q _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma correctionField_raisedKoszulFibAppOm_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (om : Cₛ^∞⟮I; DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E, fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I
      x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I z) p.1
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
            Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1) (om p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  let gfam : ℝ → SmoothRiemannianMetric I M :=
    fun s => metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
  let K (p : M × ℝ) : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 :=
    Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulFib (I := I) g₀ (gfam p.2) p.1 (om p.1)
  refine correctionField_tensor2Section_jointContMDiffOn_of_chartCoord (I := I) K
    (metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    metricPerturbationPathDomain_isOpen ?_
  intro α σ
  have hscal := correctionField_raisedKoszulFibAppOm_chartCoord_jointContMDiffOn
    (I := I) g₀ T T' hδ hδ' om α σ
  refine hscal.congr (fun p _ => ?_)
  dsimp only [K]
  rw [Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulFib_apply]
  rw [Tensor0SSpace.eval_eq, Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulPairing_apply]
  rfl

noncomputable def correctionFieldChristoffelCoeff0Fib (g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x :=
  Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib (I := I) g₁ x

omit [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem correctionFieldChristoffelCoeff0Fib_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I z) x
        (DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofCLM (correctionFieldChristoffelCoeff0Fib (I := I) g₁ x))) :=
  Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.riemannBiContrFib_contMDiff (I := I) g₁

noncomputable def correctionFieldChristoffelCoeff0 (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I x from
          DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofCLM (correctionFieldChristoffelCoeff0Fib (I := I) g₁ x))
      contMDiff_toFun := correctionFieldChristoffelCoeff0Fib_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem correctionFieldChristoffelCoeff0_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (correctionFieldChristoffelCoeff0 (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I x from
        DifferentialGeometry.Geometry.TensorField.TensorRSSpace.ofCLM (correctionFieldChristoffelCoeff0Fib (I := I) g₁ x)) :=
  rfl

omit [SigmaCompactSpace M] in
theorem correctionFieldChristoffelCoeff0_metricPerturbationPath_jointSmooth (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 2 2 I z) p.1
        ((correctionFieldChristoffelCoeff0 (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      correctionFieldChristoffelCoeff0Fib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun Y => correctionField_riemannBiContrFibAppY_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
      Y)
  exact hCLM

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem correctionField_raisedKoszulFib_metricPerturbationPath_jointContMDiffOn (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 1 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 1 2 I z) p.1
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
          Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E)
      (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I p.1 →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
        Spectral.Tensor.CovGrad.ConnectionDifference.raisedKoszulFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
  intro om
  exact correctionField_raisedKoszulFibAppOm_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' om

noncomputable def correctionFieldChristoffelCoeff1 (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 3 2 where
  toSection :=
    { toFun := fun x : M =>
        (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I x from linearizedRicciFirstOrderFib (I := I) g₀ g₁
          x)
      contMDiff_toFun := linearizedRicciFirstOrderFib_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem correctionFieldChristoffelCoeff1_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (correctionFieldChristoffelCoeff1 (I := I) (M := M) g₀ g₁).toSection x =
      (show DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I x from
        linearizedRicciFirstOrderFib (I := I) g₀ g₁ x) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem correctionFieldChristoffelCoeff1_metricPerturbationPath_jointSmooth (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.TensorRSSpace 3 2 I z) p.1
        ((correctionFieldChristoffelCoeff1 (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
      (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x)
    (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I p.1 →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I p.1 from
        linearizedRicciFirstOrderFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1))
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun Y => by
      have hZ := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := 1) g₀ T T' hδ
        hδ'
        (fun q : M × ℝ => Y q.1) (Y.contMDiff.comp_contMDiffOn contMDiffOn_fst)
      have hkos := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
        (correctionField_raisedKoszulFib_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') hZ
      exact hkos)
  exact hCLM




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields

end
