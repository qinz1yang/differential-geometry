module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Analysis.Calculus.Trace
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.PartialDerivWithin

@[expose] public section

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor.Coordinates
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def localDivergenceWithin (g : SmoothRiemannianMetric I M)
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun x =>
    (∑ i : Fin (Module.finrank ℝ E),
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun y : E =>
            chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y)
          (extChartAt I α x))
      / chartDensity (I := I) g α x

@[simp] lemma localDivergenceWithin_def
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    localDivergenceWithin (I := I) g α X x =
      (∑ i : Fin (Module.finrank ℝ E),
          partialDerivWithin (E := E) (extChartAt I α).target i
            (fun y : E =>
              chartCoeffOnE (I := I) α X i y *
                chartDensityOnE (I := I) g α y)
            (extChartAt I α x))
        / chartDensity (I := I) g α x := rfl

omit [Module.Finite ℝ E] in
lemma extChartAt_mem_interior_target_of_isInteriorPoint
    (α : M) {x : M} (hx_source : x ∈ (chartAt H α).source)
    (hx_int : x ∈ I.interior M) :
    extChartAt I α x ∈ interior (extChartAt I α).target := by
  have h := (I.isInteriorPoint_iff_of_mem_atlas (M := M) (n := ∞)
      (e := chartAt H α) (x := x)
      (by exact (by decide : (∞ : WithTop ℕ∞) ≠ 0))
      (chart_mem_atlas H α) hx_source).1 hx_int
  exact h

theorem localDivergenceWithin_eq_localDivergence_of_isInteriorPoint
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_source : x ∈ (chartAt H α).source)
    (hx_int : x ∈ I.interior M) :
    localDivergenceWithin (I := I) g α X x =
      localDivergence (I := I) g α X x := by
  classical
  have hy_int : extChartAt I α x ∈ interior (extChartAt I α).target :=
    extChartAt_mem_interior_target_of_isInteriorPoint
      (I := I) α hx_source hx_int
  have hsum :
      (∑ i : Fin (Module.finrank ℝ E),
          partialDerivWithin (E := E) (extChartAt I α).target i
            (fun y : E =>
              chartCoeffOnE (I := I) α X i y *
                chartDensityOnE (I := I) g α y)
            (extChartAt I α x))
        = ∑ i : Fin (Module.finrank ℝ E),
            DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
              (fun y : E =>
                chartCoeffOnE (I := I) α X i y *
                  chartDensityOnE (I := I) g α y)
              (extChartAt I α x) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    exact partialDerivWithin_extChartAt_target_eq_partialDeriv
      (I := I) (M := M) α i
      (fun y : E =>
        chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y)
      hy_int
  rw [localDivergenceWithin_def, localDivergence_def, hsum]

lemma partialDerivWithin_chartCoeffOnE_mul_chartDensityOnE_contDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : E =>
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun z : E =>
            chartCoeffOnE (I := I) α X i z *
              chartDensityOnE (I := I) g α z) y)
      (extChartAt I α).target := by
  have hu : ContDiffOn ℝ ∞
      (fun z : E =>
        chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z)
      (extChartAt I α).target :=
    chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g α X i
  have hUD : UniqueDiffOn ℝ (extChartAt I α).target :=
    uniqueDiffOn_extChartAt_target (I := I) α
  exact partialDerivWithin_contDiffOn_top_of_uniqueDiffOn (i := i) hu hUD

omit [Module.Finite ℝ E] in
lemma extChartAt_contMDiffOn_chartAt_source (α : M) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E) (chartAt H α).source :=
  contMDiffOn_extChartAt (I := I) (x := α)

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
lemma extChartAt_mapsTo_target (α : M) :
    Set.MapsTo (extChartAt I α : M → E) (chartAt H α).source
      (extChartAt I α).target := by
  intro x hx
  have hx' : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]; exact hx
  exact (extChartAt I α).map_source hx'

lemma localDivergenceWithin_summand_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M =>
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun y : E =>
            chartCoeffOnE (I := I) α X i y *
              chartDensityOnE (I := I) g α y)
          (extChartAt I α x))
      (chartAt H α).source := by
  have hpartial : ContDiffOn ℝ ∞
      (fun y : E =>
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun z : E =>
            chartCoeffOnE (I := I) α X i z *
              chartDensityOnE (I := I) g α z) y)
      (extChartAt I α).target :=
    partialDerivWithin_chartCoeffOnE_mul_chartDensityOnE_contDiffOn
      (I := I) g α X i
  have hpartialM : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun y : E =>
        partialDerivWithin (E := E) (extChartAt I α).target i
          (fun z : E =>
            chartCoeffOnE (I := I) α X i z *
              chartDensityOnE (I := I) g α z) y)
      (extChartAt I α).target := hpartial.contMDiffOn
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I α : M → E)
      (chartAt H α).source :=
    extChartAt_contMDiffOn_chartAt_source (I := I) α
  have hsubset : (chartAt H α).source ⊆
      (extChartAt I α : M → E) ⁻¹' (extChartAt I α).target :=
    fun x hx => extChartAt_mapsTo_target (I := I) α hx
  exact hpartialM.comp hchart hsubset

lemma localDivergenceWithin_numerator_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M =>
        ∑ i : Fin (Module.finrank ℝ E),
          partialDerivWithin (E := E) (extChartAt I α).target i
            (fun y : E =>
              chartCoeffOnE (I := I) α X i y *
                chartDensityOnE (I := I) g α y)
            (extChartAt I α x))
      (chartAt H α).source :=
  contMDiffOn_finsetSum
    (fun i _ => localDivergenceWithin_summand_contMDiffOn (I := I) g α X i)

private lemma chartDensity_contMDiffOn_chartAt_source
    (g : SmoothRiemannianMetric I M) (α : M) :
    ContMDiffOn I 𝓘(ℝ) ∞ (chartDensity (I := I) g α) (chartAt H α).source :=
  chartDensity_contMDiffOn (I := I) g α

private lemma chartDensity_ne_zero_on_chartAt_source
    (g : SmoothRiemannianMetric I M) (α : M) :
    ∀ x ∈ (chartAt H α).source, chartDensity (I := I) g α x ≠ 0 :=
  fun _ hx => ne_of_gt (chartDensity_pos (I := I) g α hx)

theorem localDivergenceWithin_contMDiffOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞ (localDivergenceWithin (I := I) g α X)
      (chartAt H α).source := by
  have hnum : ContMDiffOn I 𝓘(ℝ) ∞
      (fun x : M =>
        ∑ i : Fin (Module.finrank ℝ E),
          partialDerivWithin (E := E) (extChartAt I α).target i
            (fun y : E =>
              chartCoeffOnE (I := I) α X i y *
                chartDensityOnE (I := I) g α y)
            (extChartAt I α x))
      (chartAt H α).source :=
    localDivergenceWithin_numerator_contMDiffOn (I := I) g α X
  have hden : ContMDiffOn I 𝓘(ℝ) ∞ (chartDensity (I := I) g α)
      (chartAt H α).source :=
    chartDensity_contMDiffOn_chartAt_source (I := I) g α
  exact hnum.div₀ hden (chartDensity_ne_zero_on_chartAt_source (I := I) g α)

theorem localDivergenceWithin_continuousOn
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (localDivergenceWithin (I := I) g α X) (chartAt H α).source :=
  (localDivergenceWithin_contMDiffOn (I := I) g α X).continuousOn

theorem localDivergenceWithin_eq_trace_fderivWithin
    (g : SmoothRiemannianMetric I M) (alpha : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx : x ∈ (chartAt H alpha).source) :
    localDivergenceWithin (I := I) g alpha X x =
      LinearMap.trace Real E
        (fderivWithin Real
          (fun y : E => chartDensityOnE (I := I) g alpha y •
            ((trivializationAt E (TangentSpace I) alpha)
              ⟨(extChartAt I alpha).symm y, X ((extChartAt I alpha).symm y)⟩).2)
          (extChartAt I alpha).target (extChartAt I alpha x)).toLinearMap /
        chartDensity (I := I) g alpha x := by
  let b := chartModelBasis E
  let u : E → E := fun y => chartDensityOnE (I := I) g alpha y •
    ((trivializationAt E (TangentSpace I) alpha)
      ⟨(extChartAt I alpha).symm y, X ((extChartAt I alpha).symm y)⟩).2
  have hu_eq : u = fun y => ∑ i, (chartCoeffOnE (I := I) alpha X i y *
      chartDensityOnE (I := I) g alpha y) • b i := by
    funext y
    rw [← b.sum_repr (u y)]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    simp only [u, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  have hu : ContDiffOn Real ∞ u (extChartAt I alpha).target := by
    rw [hu_eq]
    exact ContDiffOn.sum fun i _ =>
      (chartCoeffOnE_mul_chartDensityOnE_contDiffOn g alpha X i).smul contDiffOn_const
  have hxy : extChartAt I alpha x ∈ (extChartAt I alpha).target := by
    apply (extChartAt I alpha).map_source
    simpa only [extChartAt_source_eq_chartAt_source] using hx
  have htrace := DifferentialGeometry.Analysis.trace_fderivWithin_eq_sum b
    (uniqueDiffOn_extChartAt_target (I := I) alpha _ hxy)
    (hu.differentiableOn (by simp) _ hxy)
  rw [localDivergenceWithin_def]
  change _ = LinearMap.trace Real E
    (fderivWithin Real u (extChartAt I alpha).target (extChartAt I alpha x)).toLinearMap / _
  rw [htrace]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDerivWithin
  congr 2
  funext y
  simp only [u, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_comm _ _

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
