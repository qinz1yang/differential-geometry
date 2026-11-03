module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartLeviCivitaParallelExtend
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.PartialEvaluation

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SNabla
open DifferentialGeometry.Tensor0SPartialEval

def TensorSectionMDiffAt (n : ℕ)
    (T : Π b : M, Tensor0SSpace n I b) (b : M) : Prop :=
  letI _h_top : TopologicalSpace (TotalSpace (Tensor0SModel n ℝ E)
      (fun x : M => Tensor0SSpace n I x)) :=
    tensor0SBundleTopology n
  MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel n ℝ E))
    (fun b' : M => TotalSpace.mk' (Tensor0SModel n ℝ E)
      (E := fun x : M => Tensor0SSpace n I x) b' (T b')) b

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem differentiableAt_tensor0SChartE_pullback_of_mdifferentiableAt
    (n : ℕ) (α : M) (T : Π b : M, Tensor0SSpace n I b)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (hT_at : TensorSectionMDiffAt (I := I) n T b) :
    DifferentiableAt ℝ
      (tensor0SChartESectionRepr (I := I) n α T ∘ (extChartAt I α).symm)
      (extChartAt I α b) := by
  classical
  have hb_source : b ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hb
  have hb_base : b ∈ (trivializationAt (Tensor0SModel n ℝ E)
      (fun y : M => Tensor0SSpace n I y) α).baseSet := by
    change b ∈ (trivializationAt E (TangentSpace I) α).baseSet
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hb_int : extChartAt I α b ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hb
  have hdiff := (Bundle.Trivialization.differentiableAt_section_iff_chart (I := I)
    (e := trivializationAt (Tensor0SModel n ℝ E)
      (fun y : M => Tensor0SSpace n I y) α)
    (sigma := T) hb_source hb_base hb_int).mp hT_at
  refine hdiff.congr_of_eventuallyEq ?_
  have hsrc_ext : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]
    exact hb_source
  have hb_base' : (extChartAt I α).symm (extChartAt I α b) ∈
      (trivializationAt (Tensor0SModel n ℝ E)
        (fun y : M => Tensor0SSpace n I y) α).baseSet := by
    rw [(extChartAt I α).left_inv hsrc_ext]
    exact hb_base
  have hbase_nhds : (extChartAt I α).symm ⁻¹'
      (trivializationAt (Tensor0SModel n ℝ E)
        (fun y : M => Tensor0SSpace n I y) α).baseSet ∈ 𝓝 (extChartAt I α b) :=
    (continuousAt_extChartAt_symm' (I := I) hsrc_ext).preimage_mem_nhds
      ((trivializationAt (Tensor0SModel n ℝ E)
        (fun y : M => Tensor0SSpace n I y) α).open_baseSet.mem_nhds hb_base')
  filter_upwards [hbase_nhds] with b' hb'
  unfold tensor0SChartESectionRepr
  exact congrFun ((trivializationAt (Tensor0SModel n ℝ E)
    (fun y : M => Tensor0SSpace n I y) α).coe_linearMapAt_of_mem (R := ℝ) hb')
    (T ((extChartAt I α).symm b'))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem mdifferentiableAt_curriedSection_of_section
    (s : ℕ) (T : Π b : M, Tensor0SSpace (s + 1) I b) {b : M}
    (hT_at : TensorSectionMDiffAt (I := I) (s + 1) T b) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel s ℝ E))
      (fun b' : M => TotalSpace.mk' (E →L[ℝ] Tensor0SModel s ℝ E)
        (E := fun y : M => TangentSpace I y →L[ℝ] Tensor0SSpace s I y)
        b' (curriedSection I M T b')) b :=
  (mdifferentiableAt_curriedSection_iff_section (I := I) (M := M) T).mp hT_at

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M]
    [BoundarylessManifold I M] in
theorem TensorSectionMDiffAt_partialEval
    (s : ℕ) (α : M)
    (T : Π b : M, Tensor0SSpace (s + 1) I b)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (hT_at : TensorSectionMDiffAt (I := I) (s + 1) T b)
    (v : TangentSpace I b) :
    TensorSectionMDiffAt (I := I) s
      (tensor0SPartialEval I M T (chartParallelExtend (I := I) α b v)) b := by
  classical
  unfold TensorSectionMDiffAt
  let _h_top : TopologicalSpace (TotalSpace (Tensor0SModel s ℝ E)
      (fun x : M => Tensor0SSpace s I x)) :=
    tensor0SBundleTopology s
  have hY_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b' : M => TotalSpace.mk' E
        (E := fun x : M => TangentSpace I x) b'
        (chartParallelExtend (I := I) α b v b')) b :=
    chartParallelExtend_mdifferentiableAt (I := I) α hb v
  have hCurried_at := mdifferentiableAt_curriedSection_of_section
    (I := I) (M := M) s T hT_at
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := E) (F₂ := Tensor0SModel s ℝ E)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => Tensor0SSpace s I x)
    (IM := I) (IB := I)
    (b := id) (ϕ := fun b' : M => curriedSection I M T b')
    (v := fun b' : M => chartParallelExtend (I := I) α b v b')
    hCurried_at hY_at

end Connection
end Geometry
end DifferentialGeometry
