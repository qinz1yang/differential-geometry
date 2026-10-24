import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Tensor0S.ChartTensor0SCovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Torsion
import DifferentialGeometry.Geometry.Bundle.Section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

omit [NeZero (Module.finrank ℝ E)] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartParallelExtend_repr_eventuallyEq_const
    (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (v : TangentSpace I b) :
    (chartESectionRepr (I := I) α
        (chartParallelExtend (I := I) α b v)) ∘ (extChartAt I α).symm
      =ᶠ[𝓝 (extChartAt I α b)]
      (fun _ : E => trivToE (I := I) α b v) := by
  classical
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hb_source : b ∈ (extChartAt I α).source :=
    chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hb
  have hmem : (trivializationAt E (TangentSpace I) α).baseSet ∈
      𝓝 ((extChartAt I α).symm (extChartAt I α b)) := by
    rw [show (extChartAt I α).symm (extChartAt I α b) = b from
      (extChartAt I α).left_inv hb_source]
    exact (trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hb_base
  have hpre : (extChartAt I α).symm ⁻¹'
      (trivializationAt E (TangentSpace I) α).baseSet ∈ 𝓝 (extChartAt I α b) :=
    (continuousAt_extChartAt_symm' hb_source).preimage_mem_nhds hmem
  filter_upwards [hpre] with y hy
  change chartESectionRepr (I := I) α (chartParallelExtend (I := I) α b v)
      ((extChartAt I α).symm y) = trivToE (I := I) α b v
  exact chartE_section_repr_chartParallelExtend (I := I) α b v hy

omit [NeZero (Module.finrank ℝ E)] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartParallelExtend_repr_pullback_fderiv_eq_zero
    (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (v : TangentSpace I b) :
    fderiv ℝ (chartESectionRepr (I := I) α
        (chartParallelExtend (I := I) α b v) ∘ (extChartAt I α).symm)
      (extChartAt I α b) = 0 := by
  classical
  have hev :=
    chartParallelExtend_repr_eventuallyEq_const (I := I) α hb v
  rw [Filter.EventuallyEq.fderiv_eq hev]
  exact fderiv_const_apply _

omit [NeZero (Module.finrank ℝ E)] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
lemma chartParallelExtend_repr_pullback_fderiv_apply_eq_zero
    (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (v : TangentSpace I b) (w : E) :
    fderiv ℝ (chartESectionRepr (I := I) α
        (chartParallelExtend (I := I) α b v) ∘ (extChartAt I α).symm)
      (extChartAt I α b) w = 0 := by
  rw [chartParallelExtend_repr_pullback_fderiv_eq_zero (I := I) α hb v]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem chartLeviCivita_chartParallelExtend
    (g : SmoothRiemannianMetric I M) (α : M)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (v : TangentSpace I b)
    (X : Π b' : M, TangentSpace I b') :
    chartLeviCivita (I := I) g α (chartParallelExtend (I := I) α b v) b (X b) =
      trivFromE (I := I) α b
        (christoffelCorrection (I := I) g α b
          (trivToE (I := I) α b v) (X b)) := by
  classical
  rw [chartLeviCivita_apply (I := I) g α
        (chartParallelExtend (I := I) α b v) hb (X b)]
  have hb_base : b ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hrepr :
      chartESectionRepr (I := I) α (chartParallelExtend (I := I) α b v) b =
        trivToE (I := I) α b v :=
    chartE_section_repr_chartParallelExtend (I := I) α b v hb_base
  have hfderiv :
      fderiv ℝ (chartESectionRepr (I := I) α
          (chartParallelExtend (I := I) α b v) ∘ (extChartAt I α).symm)
        (extChartAt I α b) (trivToE (I := I) α b (X b)) = 0 :=
    chartParallelExtend_repr_pullback_fderiv_apply_eq_zero
      (I := I) α hb v (trivToE (I := I) α b (X b))
  rw [hfderiv, hrepr]
  rw [zero_add]

omit [NeZero (Module.finrank ℝ E)] in
omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem chartLeviCivita_chartParallelExtend_symm
    (g : SmoothRiemannianMetric I M) (α : M)
    {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (v : TangentSpace I b)
    (X : Π b' : M, TangentSpace I b') :
    chartLeviCivita (I := I) g α (chartParallelExtend (I := I) α b v) b (X b) =
      trivFromE (I := I) α b
        (christoffelCorrection (I := I) g α b
          (trivToE (I := I) α b (X b)) v) := by
  classical
  rw [chartLeviCivita_chartParallelExtend (I := I) g α hb v X]
  congr 1
  exact (christoffelCorrection_symm_cancel (I := I) g α b v (X b)).symm

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [T2Space M] in
lemma chartParallelExtend_mdifferentiableAt
    (α : M) {b : M} (hb : b ∈ chartLeviCivitaGoodSet (I := I) α)
    (v : TangentSpace I b) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b' : M => TotalSpace.mk' E
        (E := fun x : M => TangentSpace I x) b'
        (chartParallelExtend (I := I) α b v b')) b := by
  classical
  let e := trivializationAt E (TangentSpace I) α
  have hb_base : b ∈ e.baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hb
  have hcont : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e.symmL ℝ x (e.continuousLinearMapAt ℝ b v)⟩ :
        TotalSpace E (TangentSpace I))) e.baseSet :=
    Bundle.Trivialization.contMDiffOn_symmL_section
      (I := I) (V := TangentSpace I) (e := e)
      (w := e.continuousLinearMapAt ℝ b v)
  have hdiff : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun x => (⟨x, e.symmL ℝ x (e.continuousLinearMapAt ℝ b v)⟩ :
        TotalSpace E (TangentSpace I))) b :=
    (hcont.mdifferentiableOn (by simp) b hb_base).mdifferentiableAt
      (e.open_baseSet.mem_nhds hb_base)
  simpa [chartParallelExtend, trivFromE, trivToE, e] using hdiff

end Connection
end Geometry
end DifferentialGeometry
