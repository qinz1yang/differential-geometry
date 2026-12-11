module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import DifferentialGeometry.Analysis.Integration.Lp.ContinuousOn

public section

section

noncomputable section

namespace DifferentialGeometry.Analysis.Integration.Lp

open Filter
open scoped NNReal Topology

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_fderiv_comp_inl_le_of_lipschitzOn
    (f : E × F → G) (z : E × F) {U : Set E} (hU : U ∈ 𝓝 z.1)
    {C : ℝ≥0} (hf : LipschitzOnWith C (fun x => f (x, z.2)) U) :
    ‖(fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E F)‖ ≤ C := by
  by_cases hdiff : DifferentiableAt ℝ f z
  · have he : fderiv ℝ (fun x => f (x, z.2)) z.1 =
        (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E F) :=
      (hdiff.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).fderiv
    rw [← he]
    exact norm_fderiv_le_of_lipschitzOn ℝ hU hf
  · rw [fderiv_zero_of_not_differentiableAt hdiff]
    simpa only [ContinuousLinearMap.zero_comp, norm_zero] using C.coe_nonneg

end DifferentialGeometry.Analysis.Integration.Lp

namespace MeasureTheory

open Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem memLp_fderiv_comp_inl_of_lipschitzOn
    (f : E × ℝ → ℝ) (μ : Measure (E × ℝ)) {U K : Set E} {J : Set ℝ}
    (hU : IsOpen U) (hK : MeasurableSet K) (hJ : MeasurableSet J) (hKU : K ⊆ U)
    [IsFiniteMeasure (μ.restrict (K ×ˢ J))] {C : ℝ≥0}
    (hf : ∀ t ∈ J, LipschitzOnWith C (fun x => f (x, t)) U) (p : ℝ≥0∞) :
    MemLp (fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)) p
      (μ.restrict (K ×ˢ J)) := by
  have hm : Measurable
      (fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
    (((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ E ℝ)).continuous.measurable).comp
        (measurable_fderiv ℝ f)
  apply MemLp.of_bound hm.aestronglyMeasurable (C : ℝ)
  filter_upwards [ae_restrict_mem (hK.prod hJ)] with z hz
  exact DifferentialGeometry.Analysis.Integration.Lp.norm_fderiv_comp_inl_le_of_lipschitzOn
    f z (hU.mem_nhds (hKU hz.1)) (hf z.2 hz.2)

end MeasureTheory

end

end

section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis

variable {Z E F : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace (Z × E)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem memLp_top_and_spatial_fderiv_of_contDiffOn
    {S J : Set Z} (hS : IsOpen S) (hJ : IsCompact J) (hJS : J ⊆ S)
    {U Ω : Set E} (hU : IsOpen U) (hΩ : MeasurableSet Ω)
    (hΩc : IsCompact (closure Ω)) (hΩU : closure Ω ⊆ U)
    {A : Z → E → F}
    (hA : ContDiffOn ℝ 1 (fun p : Z × E => A p.1 p.2) (S ×ˢ U))
    (μ : Measure (Z × E)) :
    MemLp (fun p : Z × E => A p.1 p.2) ∞ (μ.restrict (J ×ˢ Ω)) ∧
      (∀ v : E, MemLp (fun p : Z × E => fderiv ℝ (A p.1) p.2 v)
        ∞ (μ.restrict (J ×ˢ Ω))) := by
  constructor
  · exact (hA.continuousOn.mono (prod_mono hJS hΩU)).memLp_top_of_subset_isCompact
      (hJ.prod hΩc) (hJ.measurableSet.prod hΩ) (prod_mono Subset.rfl subset_closure)
  · intro v
    have hc : ContinuousOn (fun p : Z × E =>
        fderiv ℝ (fun q : Z × E => A q.1 q.2) p (0, v)) (S ×ˢ U) :=
      (hA.continuousOn_fderiv_of_isOpen (hS.prod hU) le_rfl).clm_apply continuousOn_const
    have heq (p : Z × E) (hp : p ∈ S ×ˢ U) :
        fderiv ℝ (A p.1) p.2 v = fderiv ℝ (fun q : Z × E => A q.1 q.2) p (0, v) := by
      have hd := ((hA.differentiableOn (by norm_num) p hp).differentiableAt
        ((hS.prod hU).mem_nhds hp)).hasFDerivAt
      have hh := hd.comp p.2 ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))
      exact congrArg (fun L : E →L[ℝ] F => L v) hh.fderiv
    have hs : ContinuousOn (fun p : Z × E => fderiv ℝ (A p.1) p.2 v) (S ×ˢ U) :=
      hc.congr (fun p hp => heq p hp)
    exact (hs.mono (prod_mono hJS hΩU)).memLp_top_of_subset_isCompact
      (hJ.prod hΩc) (hJ.measurableSet.prod hΩ) (prod_mono Subset.rfl subset_closure)


section

open scoped ContDiff

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem memLp_top_spatial_fderiv_of_contDiffOn
    {b : ℝ × E → F} {S : Set ℝ} {U : Set E}
    (hS : IsOpen S) (hU : IsOpen U) (hb : ContDiffOn ℝ 1 b (S ×ˢ U))
    {J : Set ℝ} {Ω : Set E} (hJ : IsCompact J) (hΩ : MeasurableSet Ω)
    (hΩc : IsCompact (closure Ω)) (hJsub : J ⊆ S) (hΩsub : closure Ω ⊆ U)
    (v : E) (μ : Measure (ℝ × E)) :
    MemLp (fun p : ℝ × E => fderiv ℝ (fun x => b (p.1, x)) p.2 v) ∞
      (μ.restrict (J ×ˢ Ω)) :=
  (memLp_top_and_spatial_fderiv_of_contDiffOn
    (Z := ℝ) (E := E) (F := F) (S := S) (J := J) (U := U) (Ω := Ω)
    hS hJ hJsub hU hΩ hΩc hΩsub (A := fun t x => b (t, x))
    (hA := hb) (μ := μ)).2 v

end

end DifferentialGeometry.Analysis

end

end
