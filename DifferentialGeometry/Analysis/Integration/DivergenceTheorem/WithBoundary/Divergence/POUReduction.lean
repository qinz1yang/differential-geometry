module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Global

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

theorem tangentSectionAction_chartLocal_within
    (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    tangentSectionAction (I := I) X f x =
      ∑ i : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) α X i x *
          partialDerivWithin (E := E) (extChartAt I α).target i
            (scalarOnE (I := I) α f) ((extChartAt I α) x) := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]; exact hx
  have hXrecomp : X x = ∑ i, chartCoeff (I := I) α X i x •
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i x :=
    chartCoeff_recompose (I := I) α X hbase
  rw [tangentSectionAction_def, hXrecomp]
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [map_smul]
  rw [Geometry.Operator.WithBoundary.mfderiv_chartBasisVecFiber_within_of_smooth (I := I) α hf hx i]
  exact smul_eq_mul ..

private lemma chartCoeffOnE_mul_chartDensityOnE_differentiableWithinAt
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    DifferentiableWithinAt ℝ
      (fun z : E =>
        chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z)
      (extChartAt I α).target y := by
  have hsmooth : ContDiffOn ℝ ∞
      (fun z : E =>
        chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z)
      (extChartAt I α).target :=
    chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g α X i
  exact (hsmooth y hy).differentiableWithinAt (by simp)

omit [Module.Finite ℝ E] in
private lemma scalarOnE_differentiableWithinAt
    (α : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    DifferentiableWithinAt ℝ (scalarOnE (I := I) α φ)
      (extChartAt I α).target y := by
  have hsmooth : ContDiffOn ℝ ∞ (scalarOnE (I := I) α φ) (extChartAt I α).target :=
    scalarOnE_contDiffOn (I := I) α hφ
  exact (hsmooth y hy).differentiableWithinAt (by simp)

private lemma localDivergenceWithin_at_self_smoothSmul
    (g : SmoothRiemannianMetric I M) (x : M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    localDivergenceWithin (I := I) g x
        (Geometry.Connection.sectionSmul
          (I := I) φ hφ X) x =
      φ x * localDivergenceWithin (I := I) g x X x +
        tangentSectionAction (I := I) X φ x := by
  classical
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  have hρ_pos : 0 < chartDensity (I := I) g x x :=
    chartDensity_pos (I := I) g x hbase
  have hρ_ne : chartDensity (I := I) g x x ≠ 0 := ne_of_gt hρ_pos
  have huniq : UniqueDiffWithinAt ℝ (extChartAt I x).target y₀ :=
    uniqueDiffOn_extChartAt_target_apply (I := I) x hy₀_target
  rw [localDivergenceWithin_def, localDivergenceWithin_def]
  set u : E → ℝ := scalarOnE (I := I) x φ with hu_def
  set v : Fin (Module.finrank ℝ E) → E → ℝ :=
    fun i y => chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y
    with hv_def
  have hintegrand_eq : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeffOnE (I := I) x
          (Geometry.Connection.sectionSmul
            (I := I) φ hφ X) i y *
          chartDensityOnE (I := I) g x y =
        u y * v i y := by
    intro y hy i
    rw [DifferentialGeometry.Geometry.Connection.chartCoeffOnE_sectionSmul
      (I := I) x φ hφ X i hy]
    change scalarOnE (I := I) x φ y * chartCoeffOnE (I := I) x X i y *
        chartDensityOnE (I := I) g x y =
      u y * (chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y)
    ring
  have hpartial_eq : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => chartCoeffOnE (I := I) x
          (Geometry.Connection.sectionSmul
            (I := I) φ hφ X) i y *
          chartDensityOnE (I := I) g x y) y₀ =
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => u y * v i y) y₀ := by
    intro i
    refine partialDerivWithin_congr_of_eqOn_of_mem ?_ hy₀_target
    intro y hy
    exact hintegrand_eq y hy i
  have hu_diff : DifferentiableWithinAt ℝ u (extChartAt I x).target y₀ :=
    scalarOnE_differentiableWithinAt (I := I) x hφ hy₀_target
  have hv_diff : ∀ i : Fin (Module.finrank ℝ E),
      DifferentiableWithinAt ℝ (v i) (extChartAt I x).target y₀ :=
    fun i => chartCoeffOnE_mul_chartDensityOnE_differentiableWithinAt
      (I := I) g x X i hy₀_target
  have hLeibniz : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => u y * v i y) y₀ =
        u y₀ * partialDerivWithin (E := E) (extChartAt I x).target i (v i) y₀ +
          v i y₀ * partialDerivWithin (E := E) (extChartAt I x).target i u y₀ := by
    intro i
    exact partialDerivWithin_mul (s := (extChartAt I x).target) (y := y₀) (i := i)
      u (v i) huniq hu_diff (hv_diff i)
  have hLHS_num :
      ∑ i : Fin (Module.finrank ℝ E),
        partialDerivWithin (E := E) (extChartAt I x).target i
          (fun y => chartCoeffOnE (I := I) x
            (Geometry.Connection.sectionSmul
              (I := I) φ hφ X) i y *
            chartDensityOnE (I := I) g x y) y₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (u y₀ * partialDerivWithin (E := E) (extChartAt I x).target i (v i) y₀ +
          v i y₀ * partialDerivWithin (E := E) (extChartAt I x).target i u y₀) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hpartial_eq i, hLeibniz i]
  rw [hLHS_num]
  rw [Finset.sum_add_distrib]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            u y₀ * partialDerivWithin (E := E) (extChartAt I x).target i
              (v i) y₀) =
          u y₀ *
            ∑ i : Fin (Module.finrank ℝ E),
              partialDerivWithin (E := E) (extChartAt I x).target i (v i) y₀ from
        (Finset.mul_sum _ _ _).symm]
  rw [add_div]
  have hsymm_inv : (extChartAt I x).symm y₀ = x := (extChartAt I x).left_inv hxsrc
  have hu_eq_φ : u y₀ = φ x := by
    change scalarOnE (I := I) x φ y₀ = φ x
    exact scalarOnE_extChartAt (I := I) x φ hxsrc
  congr 1
  · rw [hu_eq_φ, mul_div_assoc]
  · have hρOnE : chartDensityOnE (I := I) g x y₀ = chartDensity (I := I) g x x := by
      change chartDensity (I := I) g x ((extChartAt I x).symm y₀) = _
      rw [hsymm_inv]
    have heach : ∀ i : Fin (Module.finrank ℝ E),
        v i y₀ *
          partialDerivWithin (E := E) (extChartAt I x).target i u y₀ =
          (chartCoeffOnE (I := I) x X i y₀ *
              partialDerivWithin (E := E) (extChartAt I x).target i u y₀) *
            chartDensity (I := I) g x x := by
      intro i
      change (chartCoeffOnE (I := I) x X i y₀ *
            chartDensityOnE (I := I) g x y₀) *
          partialDerivWithin (E := E) (extChartAt I x).target i u y₀ =
        (chartCoeffOnE (I := I) x X i y₀ *
            partialDerivWithin (E := E) (extChartAt I x).target i u y₀) *
          chartDensity (I := I) g x x
      rw [hρOnE]
      ring
    rw [show (∑ i : Fin (Module.finrank ℝ E),
              v i y₀ *
                partialDerivWithin (E := E) (extChartAt I x).target i u y₀) =
            ∑ i : Fin (Module.finrank ℝ E),
              (chartCoeffOnE (I := I) x X i y₀ *
                  partialDerivWithin (E := E) (extChartAt I x).target i u y₀) *
                chartDensity (I := I) g x x from
          Finset.sum_congr rfl (fun i _ => heach i)]
    rw [← Finset.sum_mul]
    rw [mul_div_assoc, div_self hρ_ne, mul_one]
    have hchartCoeff : ∀ i : Fin (Module.finrank ℝ E),
        chartCoeffOnE (I := I) x X i y₀ = chartCoeff (I := I) x X i x := by
      intro i
      change chartCoeff (I := I) x X i ((extChartAt I x).symm y₀) = _
      rw [hsymm_inv]
    have htsa := tangentSectionAction_chartLocal_within (I := I) (α := x) X
      (f := φ) hφ (mem_chart_source H x)
    rw [htsa]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hchartCoeff i]

theorem divergence_g_with_boundary_smoothSmul
    (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M,
      divergenceGWithBoundary (I := I) g
        (Geometry.Connection.sectionSmul
          (I := I) φ hφ X) x =
        φ x * divergenceGWithBoundary (I := I) g X x +
          tangentSectionAction (I := I) X φ x := by
  intro x
  rw [divergence_g_with_boundary_def, divergence_g_with_boundary_def]
  exact localDivergenceWithin_at_self_smoothSmul (I := I) g x φ hφ X

theorem divergence_g_with_boundary_add
    (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M,
      divergenceGWithBoundary (I := I) g (X + Y) x =
        divergenceGWithBoundary (I := I) g X x +
          divergenceGWithBoundary (I := I) g Y x := by
  intro x
  classical
  rw [divergence_g_with_boundary_def, divergence_g_with_boundary_def,
      divergence_g_with_boundary_def]
  rw [localDivergenceWithin_def, localDivergenceWithin_def, localDivergenceWithin_def]
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have huniq : UniqueDiffWithinAt ℝ (extChartAt I x).target y₀ :=
    uniqueDiffOn_extChartAt_target_apply (I := I) x hy₀_target
  have hchartCoeff_add : ∀ z ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) x (X + Y) i z =
          chartCoeff (I := I) x X i z + chartCoeff (I := I) x Y i z := by
    intro z hz i
    classical
    set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
      trivializationAt E (TangentSpace I) x
    have hadd : (T ⟨z, (X + Y) z⟩).2 = (T ⟨z, X z⟩).2 + (T ⟨z, Y z⟩).2 := by
      have h := (T.linear ℝ hz).map_add (X z) (Y z)
      change (T ⟨z, X z + Y z⟩).2 = (T ⟨z, X z⟩).2 + (T ⟨z, Y z⟩).2
      exact h
    unfold chartCoeff
    rw [hadd, LinearEquiv.map_add, Finsupp.add_apply]
  have hchartCoeffOnE_add : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeffOnE (I := I) x (X + Y) i y =
          chartCoeffOnE (I := I) x X i y + chartCoeffOnE (I := I) x Y i y := by
    intro y hy i
    have hsymm_source : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy
    have hsymm_chart : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
      exact hsymm_source
    have hsymm_base : (extChartAt I x).symm y ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact hsymm_chart
    unfold chartCoeffOnE
    exact hchartCoeff_add ((extChartAt I x).symm y) hsymm_base i
  have hpartial_split : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => chartCoeffOnE (I := I) x (X + Y) i y *
          chartDensityOnE (I := I) g x y) y₀ =
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => chartCoeffOnE (I := I) x X i y *
          chartDensityOnE (I := I) g x y) y₀ +
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => chartCoeffOnE (I := I) x Y i y *
          chartDensityOnE (I := I) g x y) y₀ := by
    intro i
    have hcongr : partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => chartCoeffOnE (I := I) x (X + Y) i y *
          chartDensityOnE (I := I) g x y) y₀ =
        partialDerivWithin (E := E) (extChartAt I x).target i
          (fun y =>
            chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y +
            chartCoeffOnE (I := I) x Y i y * chartDensityOnE (I := I) g x y) y₀ := by
      refine partialDerivWithin_congr_of_eqOn_of_mem ?_ hy₀_target
      intro y hy
      simp only []
      rw [hchartCoeffOnE_add y hy i]
      ring
    rw [hcongr]
    have hX_diff : DifferentiableWithinAt ℝ
        (fun y => chartCoeffOnE (I := I) x X i y *
          chartDensityOnE (I := I) g x y) (extChartAt I x).target y₀ :=
      chartCoeffOnE_mul_chartDensityOnE_differentiableWithinAt
        (I := I) g x X i hy₀_target
    have hY_diff : DifferentiableWithinAt ℝ
        (fun y => chartCoeffOnE (I := I) x Y i y *
          chartDensityOnE (I := I) g x y) (extChartAt I x).target y₀ :=
      chartCoeffOnE_mul_chartDensityOnE_differentiableWithinAt
        (I := I) g x Y i hy₀_target
    exact partialDerivWithin_add (s := (extChartAt I x).target) (y := y₀) (i := i)
      _ _ huniq hX_diff hY_diff
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            partialDerivWithin (E := E) (extChartAt I x).target i
              (fun y => chartCoeffOnE (I := I) x (X + Y) i y *
                chartDensityOnE (I := I) g x y) y₀) =
          ∑ i : Fin (Module.finrank ℝ E),
            (partialDerivWithin (E := E) (extChartAt I x).target i
              (fun y => chartCoeffOnE (I := I) x X i y *
                chartDensityOnE (I := I) g x y) y₀ +
            partialDerivWithin (E := E) (extChartAt I x).target i
              (fun y => chartCoeffOnE (I := I) x Y i y *
                chartDensityOnE (I := I) g x y) y₀) from
        Finset.sum_congr rfl (fun i _ => hpartial_split i)]
  rw [Finset.sum_add_distrib, add_div]

theorem divergence_g_with_boundary_zero
    (g : SmoothRiemannianMetric I M) :
    ∀ x : M, divergenceGWithBoundary (I := I) g
      (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x = 0 := by
  intro x
  classical
  rw [divergence_g_with_boundary_def, localDivergenceWithin_def]
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have hchartCoeff_zero : ∀ z ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeff (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i z = 0 := by
    intro z hz i
    classical
    set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
      trivializationAt E (TangentSpace I) x
    have h0 : (T ⟨z, (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) z⟩).2 = 0 := by
      have h := (T.linear ℝ hz).map_zero
      change (T ⟨z, (0 : TangentSpace I z)⟩).2 = 0
      exact h
    unfold chartCoeff
    rw [h0]
    simp
  have hchartCoeffOnE_zero : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        chartCoeffOnE (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y = 0 := by
    intro y hy i
    have hsymm_source : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy
    have hsymm_chart : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
      exact hsymm_source
    have hsymm_base : (extChartAt I x).symm y ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source]
      exact hsymm_chart
    unfold chartCoeffOnE
    exact hchartCoeff_zero _ hsymm_base i
  have hpartial_zero : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => chartCoeffOnE (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
          chartDensityOnE (I := I) g x y) y₀ = 0 := by
    intro i
    have hcongr_zero :
        partialDerivWithin (E := E) (extChartAt I x).target i
          (fun y => chartCoeffOnE (I := I) x
            (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
            chartDensityOnE (I := I) g x y) y₀ =
        partialDerivWithin (E := E) (extChartAt I x).target i
          (fun _ : E => (0 : ℝ)) y₀ := by
      refine partialDerivWithin_congr_of_eqOn_of_mem ?_ hy₀_target
      intro y hy
      simp only []
      rw [hchartCoeffOnE_zero y hy i]
      ring
    rw [hcongr_zero]
    unfold partialDerivWithin
    have h_const_eq : (fun _ : E => (0 : ℝ)) = Function.const E (0 : ℝ) := rfl
    rw [h_const_eq, fderivWithin_const]
    rfl
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            partialDerivWithin (E := E) (extChartAt I x).target i
              (fun y => chartCoeffOnE (I := I) x
                (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
                chartDensityOnE (I := I) g x y) y₀) = 0 from
        Finset.sum_eq_zero (fun i _ => hpartial_zero i)]
  rw [zero_div]

theorem divergence_g_with_boundary_pou_tsum (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, divergenceGWithBoundary (I := I) g X x =
      ∑' α : M, divergenceGWithBoundary (I := I) g
        (Geometry.Connection.sectionSmul
          (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x := by
  intro x
  classical
  set S : Finset M := ρ.fintsupport x with hS_def
  have h_tsum_eq_sum :
      (∑' α : M, divergenceGWithBoundary (I := I) g
          (Geometry.Connection.sectionSmul
            (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x) =
        ∑ α ∈ S, divergenceGWithBoundary (I := I) g
          (Geometry.Connection.sectionSmul
            (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x := by
    refine tsum_eq_sum ?_
    intro α hα
    have hxnotin : x ∉ tsupport (ρ α : M → ℝ) := by
      intro h
      apply hα
      rw [ρ.mem_fintsupport_iff]
      exact h
    rw [divergence_g_with_boundary_smoothSmul (I := I) g
        (ρ α : M → ℝ) (ρ α).contMDiff X x]
    have hραx : (ρ α : M → ℝ) x = 0 := by
      by_contra hne
      exact hxnotin (subset_tsupport _ hne)
    have htsa_zero : tangentSectionAction (I := I) X (ρ α : M → ℝ) x = 0 := by
      unfold tangentSectionAction
      have h_open : IsOpen (tsupport (ρ α : M → ℝ))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have hev : (ρ α : M → ℝ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [h_open.mem_nhds hxnotin] with y hy
        by_contra hne
        exact hy (subset_tsupport _ hne)
      rw [Filter.EventuallyEq.mfderiv_eq hev, mfderiv_const]
      rfl
    rw [hραx, htsa_zero, zero_mul, add_zero]
  rw [h_tsum_eq_sum]
  have h_each : ∀ α ∈ S,
      divergenceGWithBoundary (I := I) g
        (Geometry.Connection.sectionSmul
          (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x =
        (ρ α : M → ℝ) x * divergenceGWithBoundary (I := I) g X x +
          tangentSectionAction (I := I) X (ρ α : M → ℝ) x := by
    intro α _
    exact divergence_g_with_boundary_smoothSmul (I := I) g
      (ρ α : M → ℝ) (ρ α).contMDiff X x
  rw [Finset.sum_congr rfl h_each]
  rw [Finset.sum_add_distrib]
  rw [show (∑ α ∈ S, (ρ α : M → ℝ) x *
              divergenceGWithBoundary (I := I) g X x) =
        (∑ α ∈ S, (ρ α : M → ℝ) x) *
          divergenceGWithBoundary (I := I) g X x from
      (Finset.sum_mul _ _ _).symm]
  rw [ρ.sum_finsupport' x (mem_univ x)
        (ρ.finsupport_subset_fintsupport x)]
  rw [one_mul]
  have hsum_action : ∑ α ∈ S,
      tangentSectionAction (I := I) X (ρ α : M → ℝ) x = 0 :=
    sum_tangentSectionAction_partitionOfUnity_eq_zero ρ X (by simp)
  rw [hsum_action]
  ring

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
