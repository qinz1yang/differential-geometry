import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Tensor0S.Tensor0SChartChristoffel
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local
import DifferentialGeometry.Geometry.Bundle.Section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

noncomputable def chartTensor0SParallelExtend
    (r : ℕ) (α b : M) (T₀ : Tensor0SSpace r I b) :
    Π b' : M, Tensor0SSpace r I b' :=
  fun b' =>
    (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b'
      ((trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b T₀)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_apply
    (r : ℕ) (α b : M) (T₀ : Tensor0SSpace r I b) (b' : M) :
    chartTensor0SParallelExtend (I := I) r α b T₀ b' =
      (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).symmL ℝ b'
        ((trivializationAt (Tensor0SModel r ℝ E)
            (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b T₀) := rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SE_section_repr_chartTensor0SParallelExtend
    (r : ℕ) (α b : M) (T₀ : Tensor0SSpace r I b) {b' : M}
    (hb' : b' ∈ (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet) :
    tensor0SChartESectionRepr (I := I) r α
        (chartTensor0SParallelExtend (I := I) r α b T₀) b' =
      (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b T₀ := by
  classical
  set e := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with he_def
  unfold tensor0SChartESectionRepr chartTensor0SParallelExtend
  exact (trivializationAt (Tensor0SModel r ℝ E)
      (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt_symmL
    (R := ℝ) hb' _

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartLeviCivitaGoodSet_mem_tensor0S_baseSet
    {α x : M} (r : ℕ)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    x ∈ (trivializationAt (Tensor0SModel r ℝ E)
        (fun y : M => Tensor0SSpace r I y) α).baseSet := by
  classical
  change x ∈ (trivializationAt E (TangentSpace I) α).baseSet
  exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hx

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_repr_eventuallyEq_const
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) :
    (tensor0SChartESectionRepr (I := I) r α
        (chartTensor0SParallelExtend (I := I) r α b T₀)) ∘ (extChartAt I α).symm
      =ᶠ[𝓝 (extChartAt I α b)]
      (fun _ : E => (trivializationAt (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y) α).continuousLinearMapAt ℝ b T₀) := by
  classical
  set e := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α with he_def
  have hb_U : b ∈ e.baseSet :=
    chartLeviCivitaGoodSet_mem_tensor0S_baseSet (I := I) r hb
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hmem : e.baseSet ∈ 𝓝 ((extChartAt I α).symm (extChartAt I α b)) := by
    rw [show (extChartAt I α).symm (extChartAt I α b) = b from
      (extChartAt I α).left_inv hb_source]
    exact e.open_baseSet.mem_nhds hb_U
  have hpre : (extChartAt I α).symm ⁻¹' e.baseSet ∈ 𝓝 (extChartAt I α b) :=
    (continuousAt_extChartAt_symm' hb_source).preimage_mem_nhds hmem
  filter_upwards [hpre] with y hy
  change tensor0SChartESectionRepr (I := I) r α
      (chartTensor0SParallelExtend (I := I) r α b T₀)
      ((extChartAt I α).symm y) = e.continuousLinearMapAt ℝ b T₀
  exact chartTensor0SE_section_repr_chartTensor0SParallelExtend
    (I := I) r α b T₀ hy

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_repr_pullback_fderiv_eq_zero
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) :
    fderiv ℝ
        (tensor0SChartESectionRepr (I := I) r α
          (chartTensor0SParallelExtend (I := I) r α b T₀) ∘ (extChartAt I α).symm)
      (extChartAt I α b) = 0 := by
  classical
  have hev :=
    chartTensor0SParallelExtend_repr_eventuallyEq_const (I := I) r α hb T₀
  rw [Filter.EventuallyEq.fderiv_eq hev]
  exact fderiv_const_apply _

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_repr_pullback_fderiv_apply_eq_zero
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) (w : E) :
    fderiv ℝ
        (tensor0SChartESectionRepr (I := I) r α
          (chartTensor0SParallelExtend (I := I) r α b T₀) ∘ (extChartAt I α).symm)
      (extChartAt I α b) w = 0 := by
  rw [chartTensor0SParallelExtend_repr_pullback_fderiv_eq_zero
        (I := I) r α hb T₀]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartTensor0SParallelExtend_mdifferentiableAt
    (r : ℕ) (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (T₀ : Tensor0SSpace r I b) :
    letI _h_top : TopologicalSpace
        (TotalSpace (Tensor0SModel r ℝ E)
          (fun x : M => Tensor0SSpace r I x)) :=
      tensor0SBundleTopology r
    MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
      (fun b' : M => TotalSpace.mk'
        (Tensor0SModel r ℝ E)
        (E := fun x : M => Tensor0SSpace r I x) b'
        (chartTensor0SParallelExtend (I := I) r α b T₀ b')) b := by
  classical
  let _h_top : TopologicalSpace
      (TotalSpace (Tensor0SModel r ℝ E)
        (fun x : M => Tensor0SSpace r I x)) :=
    tensor0SBundleTopology r
  let _h_fib : FiberBundle (Tensor0SModel r ℝ E)
      (fun x : M => Tensor0SSpace r I x) :=
    tensor0SBundleFiber r
  let e := trivializationAt (Tensor0SModel r ℝ E)
    (fun y : M => Tensor0SSpace r I y) α
  have hb_base : b ∈ e.baseSet :=
    chartLeviCivitaGoodSet_mem_tensor0S_baseSet (I := I) r hb
  have hcont : ContMDiffOn I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
      (fun x => (⟨x, e.symmL ℝ x (e.continuousLinearMapAt ℝ b T₀)⟩ :
        TotalSpace (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y))) e.baseSet :=
    Bundle.Trivialization.contMDiffOn_symmL_section
      (I := I) (V := fun y : M => Tensor0SSpace r I y) (e := e)
      (w := e.continuousLinearMapAt ℝ b T₀)
  have hdiff : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E))
      (fun x => (⟨x, e.symmL ℝ x (e.continuousLinearMapAt ℝ b T₀)⟩ :
        TotalSpace (Tensor0SModel r ℝ E)
          (fun y : M => Tensor0SSpace r I y))) b :=
    (hcont.mdifferentiableOn (by simp) b hb_base).mdifferentiableAt
      (e.open_baseSet.mem_nhds hb_base)
  simpa only [chartTensor0SParallelExtend] using hdiff

end Connection
end Geometry
end DifferentialGeometry
