module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.LoweredTrilinear
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.Algebra.SMul
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Parabolic.DeTurckLinearization.MetricFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem jointTotalSpace0S_smulFun_local {d : ℕ} {S : Set ℝ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (A : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I p.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (A p))
          ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) p.1 (f p.2 • A p))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) d
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  set e := trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z) x₀ with he
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel d ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace d I z)).mp (hA p₀ hp₀)
  have hfm : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => f p.2) :=
    hf.contMDiff.comp contMDiff_snd
  have hfj : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ => f p.2) ((Set.univ : Set M) ×ˢ S) p₀ :=
    (hfm.contMDiffAt).contMDiffWithinAt
  refine (hfj.smul hA'.2).congr_of_eventuallyEq ?_ ?_
  · have hbase : ∀ᶠ p : M × ℝ in nhdsWithin p₀ ((Set.univ : Set M) ×ˢ S), p.1 ∈ e.baseSet :=
      (continuousWithinAt_fst (s := (Set.univ : Set M) ×ˢ S) (p := p₀))
        (e.open_baseSet.mem_nhds (by rw [he]; exact mem_baseSet_trivializationAt _ _ x₀))
    filter_upwards [hbase] with p hx
    exact (e.linear ℝ hx).map_smul (f p.2) (A p)
  · exact (e.linear ℝ (by rw [he, ← hx₀]; exact mem_baseSet_trivializationAt _ _ x₀)).map_smul
      (f p₀.2) (A p₀)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem jointTensor0SProd_local {p q : ℕ} {S : Set ℝ}
    (A : ∀ pp : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace p I pp.1)
    (B : ∀ pp : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace q I pp.1)
    (hA : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel p ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel p ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace p I z) pp.1 (A pp))
      ((Set.univ : Set M) ×ˢ S))
    (hB : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel q ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel q ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace q I z) pp.1 (B pp))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (p + q) ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel (p + q) ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace (p + q) I z) pp.1
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := pp.1)
          (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (A pp))
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (B pp)))))
      ((Set.univ : Set M) ×ˢ S) := by
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) p
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) q
  let _ := DifferentialGeometry.Geometry.TensorField.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
    (p + q)
  intro p₀ hp₀
  rw [Bundle.contMDiffWithinAt_totalSpace_iff]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  set x₀ := p₀.1 with hx₀
  have hA' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel p ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace p I z)).mp (hA p₀ hp₀)
  have hB' := (Bundle.contMDiffWithinAt_totalSpace_iff (F := DifferentialGeometry.Geometry.TensorField.Tensor0SModel q ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace q I z)).mp (hB p₀ hp₀)
  have h_combine : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel (p + q) ℝ E) ∞
      (fun pp : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SModel.productContinuousLinearMap (E := E) p q
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel p ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace p I z) x₀ ⟨pp.1, A pp⟩).2)
        ((trivializationAt (DifferentialGeometry.Geometry.TensorField.Tensor0SModel q ℝ E)
          (fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace q I z) x₀ ⟨pp.1, B pp⟩).2))
      ((Set.univ : Set M) ×ˢ S) p₀ :=
    ((contMDiffWithinAt_const (c := DifferentialGeometry.Geometry.TensorField.Tensor0SModel.productContinuousLinearMap (E := E) p q)).clm_apply
      hA'.2).clm_apply hB'.2
  refine h_combine.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Filter.univ_mem] with pp _
    apply ContinuousMultilinearMap.ext
    intro v
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SModel.productContinuousLinearMap_apply, Bundle.continuousMultilinearMap.modelProduct_apply]
    change (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (A pp))
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) pp.1
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ pp.1
              ((v ∘ Fin.castAdd q) i))) *
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (B pp))
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) pp.1
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ pp.1
              ((v ∘ Fin.natAdd p) i))) =
      (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (A pp))
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (B pp)))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) pp.1
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ pp.1 (v i)))
    rw [Bundle.continuousMultilinearMap.modelProduct_apply]
    rfl
  · apply ContinuousMultilinearMap.ext
    intro v
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SModel.productContinuousLinearMap_apply, Bundle.continuousMultilinearMap.modelProduct_apply]
    change (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (A p₀))
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p₀.1
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ p₀.1
              ((v ∘ Fin.castAdd q) i))) *
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (B p₀))
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p₀.1
            ((trivializationAt E (TangentSpace I) x₀).symmL ℝ p₀.1
              ((v ∘ Fin.natAdd p) i))) =
      (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) p q
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (A p₀))
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (B p₀)))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) p₀.1
          ((trivializationAt E (TangentSpace I) x₀).symmL ℝ p₀.1 (v i)))
    rw [Bundle.continuousMultilinearMap.modelProduct_apply]
    rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem metricPerturbationPath_chartDeTurckVFComp_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) (α : M) (k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg α k (extChartAt I α p.1))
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
  have hentry := chartDeTurckVFComp_joint_contDiffAt (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ') α hG g_bg k hs hy
  have hentryM : ContMDiffAt (𝓘(ℝ, ℝ × E)) 𝓘(ℝ) ∞
      (fun r : ℝ × E => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' r.1) g_bg α k r.2) (p.2, extChartAt I α p.1) :=
    hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p := by
    have hm := hmove p ⟨hx, hs⟩
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
    exact hm
  exact (hentryM.comp_contMDiffWithinAt p hmoveAt).congr (fun q _ => rfl) rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem deTurckVFChartLocal_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) (α : M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg α k (extChartAt I α p.1) •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k p.1))
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hcoeff : ∀ k : Fin (Module.finrank ℝ E),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg α k (extChartAt I α p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    fun k => metricPerturbationPath_chartDeTurckVFComp_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg α k
  set e := trivializationAt E (TangentSpace I) α with he
  have hcoord_eq : ∀ q ∈ (chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'),
      (e ⟨q.1, ∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' q.2) g_bg α k (extChartAt I α q.1) •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k q.1⟩).2 =
        ∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' q.2) g_bg α k (extChartAt I α q.1) •
            (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
    rintro q ⟨hqx, _⟩
    have hqbase : q.1 ∈ e.baseSet := by
      rw [he, trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hqx
    have hclm : ∀ w : TangentSpace I q.1,
        (e ⟨q.1, w⟩).2 = e.continuousLinearMapAt ℝ q.1 w := fun w => by
      rw [Trivialization.continuousLinearMapAt_apply]
      exact (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hqbase) w).symm
    rw [hclm, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_smul, ← hclm]
    congr 1
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_chartBasisVec_snd (I := I) α k hqbase]
  have hcoordSmooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun q : M × ℝ => (e ⟨q.1, ∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' q.2) g_bg α k (extChartAt I α q.1) •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α k q.1⟩).2)
      ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine ContMDiffOn.congr ?_ hcoord_eq
    refine contMDiffOn_finsetSum (fun k _ => ?_)
    exact (hcoeff k).smul contMDiffOn_const
  have : MemTrivializationAtlas e := by rw [he]; infer_instance
  rw [Bundle.Trivialization.contMDiffOn_iff (e := e) ?_]
  · exact ⟨contMDiffOn_fst, hcoordSmooth⟩
  · rintro q ⟨hqx, _⟩
    rw [Trivialization.mem_source, he, trivializationAt_baseSet_eq_chartAt_source (I := I)]
    exact hqx

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem deTurckVF_metricPerturbationPath_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg :
          Π b : M, TangentSpace I b) p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  intro p hp
  obtain ⟨_, hps⟩ := hp
  have hlocal := deTurckVFChartLocal_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg p.1
  have heqOn : ∀ q ∈ (chartAt H p.1).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'),
      TotalSpace.mk' E (E := fun z : M => TangentSpace I z) q.1
          (∑ k : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' q.2) g_bg p.1 k (extChartAt I p.1 q.1) •
              DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) p.1 k q.1) =
        TotalSpace.mk' E (E := fun z : M => TangentSpace I z) q.1
          ((DifferentialGeometry.Geometry.Metric.DeTurck.deTurckVF (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' q.2) g_bg :
            Π b : M, TangentSpace I b) q.1) := by
    rintro q ⟨hqx, _⟩
    have hqgood : q.1 ∈ chartLeviCivitaGoodSet (I := I) p.1 := by
      rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I), extChartAt_source (I := I)]
      exact hqx
    rw [DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.deTurckVF_apply_eq_chartDeTurckVFComp_sum (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' q.2) g_bg p.1 hqgood]
  have hpmem : p ∈ (chartAt H p.1).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    ⟨mem_chart_source H p.1, hps⟩
  have hnhd : (chartAt H p.1).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ') ∈
      nhdsWithin p ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H p.1).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ'),
      (chartAt H p.1).open_source.prod metricPerturbationPathDomain_isOpen, hpmem, fun q hq => hq.1⟩
  have hlocalAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) q.1
        (∑ k : Fin (Module.finrank ℝ E),
          DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.chartDeTurckVFComp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' q.2) g_bg p.1 k (extChartAt I p.1 q.1) •
            DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) p.1 k q.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) p :=
    (hlocal p hpmem).mono_of_mem_nhdsWithin hnhd
  refine hlocalAt.congr_of_eventuallyEq ?_ (heqOn p hpmem).symm
  filter_upwards [hnhd] with q hq using (heqOn q hq).symm

private def firstOrderLowerSwapPermA : Equiv.Perm (Fin 3) :=
  ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩

private def firstOrderLowerSwapPermC : Equiv.Perm (Fin 3) :=
  ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩

private noncomputable def covGradCcTensor02SymmValue (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 2) (x : M) : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x :=
  (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I x from
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (SectionDifference.ccTensor02Symm (I := I) g₀ V)).toSection x)
    (UnitModel.unitTensor (I := I) (M := M) x)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem covGradCcTensor02SymmValue_contMDiff (g₀ : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g₀ 0 2) :
    ContMDiff I (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) x
        (covGradCcTensor02SymmValue (I := I) g₀ V x)) := by
  have h := ContMDiff.clm_bundle_apply (b := id)
    (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (SectionDifference.ccTensor02Symm (I := I) g₀ V)).toSection.contMDiff
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M)).contMDiff
  refine h.congr (fun x => ?_)
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem covGradCcTensor02SymmValue_convexPerturbation (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (s : ℝ) (x : M) :
    covGradCcTensor02SymmValue (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s) x =
      (1 - s) • covGradCcTensor02SymmValue (I := I) g₀ T' x +
        s • covGradCcTensor02SymmValue (I := I) g₀ T x := by
  have hsplit : CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2
      (SectionDifference.ccTensor02Symm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' s)) =
      (1 - s) • CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (SectionDifference.ccTensor02Symm (I := I) g₀ T')
        + s • CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2 (SectionDifference.ccTensor02Symm (I := I) g₀ T) := by
    rw [convexPerturbation, SectionDifference.ccTensor02Symm_add, SectionDifference.ccTensor02Symm_smul, SectionDifference.ccTensor02Symm_smul, CovariantGradient.covGrad_add,
      CovariantGradient.covGrad_smul, CovariantGradient.covGrad_smul]
  rw [covGradCcTensor02SymmValue, hsplit, SmoothCcTensor.toSection_add, SmoothCcTensor.toSection_smul,
    SmoothCcTensor.toSection_smul]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private theorem covGradCcTensor02SymmValueFam_jointContMDiffOn (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    {δ' : ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1
        (covGradCcTensor02SymmValue (I := I) g₀ (convexPerturbation (I := I) g₀ T T' p.2) p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hP' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1
        (covGradCcTensor02SymmValue (I := I) g₀ T' p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (covGradCcTensor02SymmValue_contMDiff (I := I) g₀ T').comp_contMDiffOn contMDiffOn_fst
  have hP : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1
        (covGradCcTensor02SymmValue (I := I) g₀ T p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (covGradCcTensor02SymmValue_contMDiff (I := I) g₀ T).comp_contMDiffOn contMDiffOn_fst
  have hone : ContDiff ℝ ∞ (fun s : ℝ => 1 - s) := contDiff_const.sub contDiff_id
  have hids : ContDiff ℝ ∞ (fun s : ℝ => s) := contDiff_id
  have h1 := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.jointTotalSpace0S_smulFun_local (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) hone
    (fun p : M × ℝ => covGradCcTensor02SymmValue (I := I) g₀ T' p.1) hP'
  have h2 := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.jointTotalSpace0S_smulFun_local (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) hids
    (fun p : M × ℝ => covGradCcTensor02SymmValue (I := I) g₀ T p.1) hP
  have hsum := jointTotalSpace_add (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => (1 - p.2) • covGradCcTensor02SymmValue (I := I) g₀ T' p.1)
    (fun p : M × ℝ => p.2 • covGradCcTensor02SymmValue (I := I) g₀ T p.1) h1 h2
  refine hsum.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 t) ?_
  rw [covGradCcTensor02SymmValue_convexPerturbation]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem connectionDifference_split_middle (gA gC gB : SmoothRiemannianMetric I M) (x : M)
    (u v : TangentSpace I x) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gB x u v =
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gA gC x u v +
        DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) gC gB x u v := by
  classical
  set σ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x u, smoothExtensionTangent_contMDiff (I := I) x u⟩ with hσdef
  have hσx : σ x = u := smoothExtensionTangent_eq (I := I) x u
  have hmd : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (σ y)) x :=
    (σ.contMDiff x).mdifferentiableAt (by simp)
  have h1 := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gA gB (σ := fun y => σ y) hmd v
  have h2 := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gA gC (σ := fun y => σ y) hmd v
  have h3 := DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_apply (I := I) gC gB (σ := fun y => σ y) hmd v
  rw [hσx] at h1 h2 h3
  rw [h1, h2, h3]
  exact (sub_add_sub_cancel _ _ _).symm

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
private theorem metricConnectionDifferenceLoweredFib_split (gm gA gC gB : SmoothRiemannianMetric I M)
    (x : M) :
    ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) gm gA gB x =
      ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) gm gA gC x +
        ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) gm gC gB x := by
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  beta_reduce
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [add_apply, ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel,
    ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel, ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel,
    connectionDifference_split_middle (I := I) gA gC gB, map_add, add_apply]
omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private theorem metricConnectionDifferenceLowered_fixedPair_affine (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (gB : SmoothRiemannianMetric I M) {s : ℝ}
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ')) (x : M) :
    ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ gB x =
      ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₀ g₀ gB x
        + (1 - s) • ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T' g₀ gB x
        + s • ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T g₀ gB x := by
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  beta_reduce
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul]
  apply ContinuousMultilinearMap.ext
  intro v
  rw [add_apply, add_apply,
    smul_apply, smul_apply,
    ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel, ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel,
    ConnectionDifference.ccBilinConnectionDifferenceLoweredFib_toModel, ConnectionDifference.ccBilinConnectionDifferenceLoweredFib_toModel]
  rw [metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hs,
    ccTensorBilinSymm_convexPerturbation]
  simp only [smul_eq_mul]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem metricConnectionDifferenceLowered_selfFam_aux
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ') :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1
        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  set Vfam : ∀ p : M × ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I p.1 :=
    fun p => covGradCcTensor02SymmValue (I := I) g₀ (convexPerturbation (I := I) g₀ T T' p.2) p.1
    with hVfamdef
  have hV : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 (Vfam p))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    covGradCcTensor02SymmValueFam_jointContMDiffOn (I := I) (δ := δ) (δ' := δ') g₀ T T'
  have hU1 := domDomCongrField_jointContMDiffOn (I := I) firstOrderLowerSwapPermA
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) Vfam hV
  have hU3 := domDomCongrField_jointContMDiffOn (I := I) firstOrderLowerSwapPermC
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) Vfam hV
  have hsum := jointTotalSpace_add (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
      (ContinuousMultilinearMap.domDomCongr firstOrderLowerSwapPermA
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Vfam p))))
    Vfam hU1 hV
  have hsub := jointTotalSpace_sub (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ =>
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
        (ContinuousMultilinearMap.domDomCongr firstOrderLowerSwapPermA
          (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Vfam p))) + Vfam p)
    (fun p : M × ℝ => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
      (ContinuousMultilinearMap.domDomCongr firstOrderLowerSwapPermC
        (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Vfam p))))
    hsum hU3
  have hhalf := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.jointTotalSpace0S_smulFun_local (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (f := fun _ : ℝ => (1 / 2 : ℝ)) contDiff_const
    (fun p : M × ℝ =>
      (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
          (ContinuousMultilinearMap.domDomCongr firstOrderLowerSwapPermA
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Vfam p))) + Vfam p) -
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := p.1)
          (ContinuousMultilinearMap.domDomCongr firstOrderLowerSwapPermC
            (DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Vfam p))))
    hsub
  refine hhalf.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 t) ?_
  apply DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_injective
  beta_reduce
  apply ContinuousMultilinearMap.ext
  intro v
  rw [ConnectionDifference.metricConnectionDifferenceLoweredFib_toModel, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_smul,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_sub, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_add,
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel_ofModel]
  rw [smul_apply, sub_apply,
    add_apply, ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  have hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner b u w =
        g₀.inner b u w +
          ccTensorBilinSymm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' p.2) b u w :=
    fun b u w => metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hp.2 b u w
  have hid := ConnectionDifference.connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
    (convexPerturbation (I := I) g₀ T T' p.2) hg₁ p.1
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p.1).symm (v 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p.1).symm (v 1))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) p.1).symm (v 2))
  rw [hid]
  have h1 : (fun j => v (firstOrderLowerSwapPermA j)) = ![v 1, v 0, v 2] := by
    funext j; fin_cases j <;> rfl
  have h3 : (fun j => v (firstOrderLowerSwapPermC j)) = ![v 2, v 1, v 0] := by
    funext j; fin_cases j <;> rfl
  rw [h1, h3]
  have huM : ∀ vv : Fin 3 → E,
      UnitModel.unitModel (I := I) (M := M) g₀ 3
        (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2
          (SectionDifference.ccTensor02Symm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' p.2))) p.1 vv =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Vfam p) vv := fun vv => rfl
  have hunitModelEval (a b c : E) :
      UnitModel.unitModel (I := I) (M := M) g₀ 3
          (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2
            (SectionDifference.ccTensor02Symm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' p.2))) p.1
          ![a, b, c] =
        DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
          (unitEvalSection (I := I) (M := M) g₀ 3
            (CovariantGradient.covGrad (I := I) (M := M) g₀ 0 2
              (SectionDifference.ccTensor02Symm (I := I) g₀ (convexPerturbation (I := I) g₀ T T' p.2))) p.1)
          ![(tangentSpaceModelContinuousLinearEquiv (I := I) p.1).symm a,
            (tangentSpaceModelContinuousLinearEquiv (I := I) p.1).symm b,
            (tangentSpaceModelContinuousLinearEquiv (I := I) p.1).symm c] := by
    rw [UnitModel.unitModel, unitEvalSection_apply]
    rfl
  rw [← hunitModelEval (v 1) (v 0) (v 2), ← hunitModelEval (v 0) (v 1) (v 2),
    ← hunitModelEval (v 2) (v 1) (v 0)]
  rw [huM ![v 1, v 0, v 2], huM ![v 0, v 1, v 2], huM ![v 2, v 1, v 0]]
  have hv012 : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Vfam p) v =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toModel (Vfam p) ![v 0, v 1, v 2] := by
    congr 1
    funext j; fin_cases j <;> rfl
  rw [hv012]
  simp only [smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem metricConnectionDifferenceLowered_bgFam_jointContMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1
        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  classical
  have hself := metricConnectionDifferenceLowered_selfFam_aux (I := I) g₀ T T' hδ hδ'
  have hfix0 : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1
        (ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₀ g₀ g_bg p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (ConnectionDifference.metricConnectionDifferenceLoweredFib_contMDiff (I := I) g₀ g₀ g_bg).comp_contMDiffOn contMDiffOn_fst
  have hfixT' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1
        (ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T' g₀ g_bg p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (ConnectionDifference.ccBilinConnectionDifferenceLoweredFib_contMDiff (I := I) g₀ T' g₀ g_bg).comp_contMDiffOn contMDiffOn_fst
  have hfixT : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
        (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1
        (ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T g₀ g_bg p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    (ConnectionDifference.ccBilinConnectionDifferenceLoweredFib_contMDiff (I := I) g₀ T g₀ g_bg).comp_contMDiffOn contMDiffOn_fst
  have hone : ContDiff ℝ ∞ (fun s : ℝ => 1 - s) := contDiff_const.sub contDiff_id
  have hids : ContDiff ℝ ∞ (fun s : ℝ => s) := contDiff_id
  have h1 := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.jointTotalSpace0S_smulFun_local (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) hone
    (fun p : M × ℝ => ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T' g₀ g_bg p.1) hfixT'
  have h2 := DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.jointTotalSpace0S_smulFun_local (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ')) hids
    (fun p : M × ℝ => ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T g₀ g_bg p.1) hfixT
  have hsum1 := jointTotalSpace_add (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₀ g₀ g_bg p.1)
    (fun p : M × ℝ => (1 - p.2) • ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T' g₀ g_bg p.1)
    hfix0 h1
  have hsum2 := jointTotalSpace_add (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₀ g₀ g_bg p.1 +
      (1 - p.2) • ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T' g₀ g_bg p.1)
    (fun p : M × ℝ => p.2 • ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T g₀ g_bg p.1)
    hsum1 h2
  have hsum3 := jointTotalSpace_add (I := I) (d := 3)
    (S := metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)
    (fun p : M × ℝ => ConnectionDifference.metricConnectionDifferenceLoweredFib (I := I) g₀ g₀ g_bg p.1 +
        (1 - p.2) • ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T' g₀ g_bg p.1 +
      p.2 • ConnectionDifference.ccBilinConnectionDifferenceLoweredFib (I := I) g₀ T g₀ g_bg p.1)
    hself hsum2
  refine hsum3.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' (DifferentialGeometry.Geometry.TensorField.Tensor0SModel 3 ℝ E)
    (E := fun z : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 3 I z) p.1 t) ?_
  rw [metricConnectionDifferenceLoweredFib_split (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ g_bg p.1]
  congr 1
  exact metricConnectionDifferenceLowered_fixedPair_affine (I := I) g₀ T T' hδ hδ' g_bg hp.2 p.1




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck
