module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Topology.Algebra.Support
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.InteriorCompactSupport
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity
public import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Global

@[expose] public section

section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Chart

theorem tangentSectionAction_chartLocal_within
    (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x =
      ∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) α X i x *
          partialDerivWithin (E := E) (extChartAt I α).target i
            (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α f) ((extChartAt I α) x) := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]; exact hx
  have hXrecomp : X x = ∑ i, DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) α X i x •
        DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x :=
    DifferentialGeometry.Geometry.Coordinates.Fields.chartCoeff_recompose (I := I) α X hbase
  rw [DifferentialGeometry.Geometry.Operator.tangentSectionAction_def, hXrecomp]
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
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z)
      (extChartAt I α).target y := by
  have hsmooth : ContDiffOn ℝ ∞
      (fun z : E =>
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i z * chartDensityOnE (I := I) g α z)
      (extChartAt I α).target :=
    Local.chartCoeffOnE_mul_chartDensityOnE_contDiffOn (I := I) g α X i
  exact (hsmooth y hy).differentiableWithinAt (by simp)

omit [Module.Finite ℝ E] in
private lemma scalarOnE_differentiableWithinAt
    (α : M) {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    DifferentiableWithinAt ℝ (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ)
      (extChartAt I α).target y := by
  have hsmooth : ContDiffOn ℝ ∞ (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ) (extChartAt I α).target :=
    DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffOn (I := I) α hφ
  exact (hsmooth y hy).differentiableWithinAt (by simp)

private lemma localDivergenceWithin_at_self_smoothSmul
    (g : SmoothRiemannianMetric I M) (x : M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    localDivergenceWithin (I := I) g x
        (Geometry.Connection.sectionSmul
          (I := I) φ hφ X) x =
      φ x * localDivergenceWithin (I := I) g x X x +
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ x := by
  classical
  set y₀ : E := extChartAt I x x with hy₀_def
  have hxsrc : x ∈ (extChartAt I x).source := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have hbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
    exact mem_chart_source H x
  have hρ_pos : 0 < chartDensity (I := I) g x x :=
    chartDensity_pos (I := I) g x hbase
  have hρ_ne : chartDensity (I := I) g x x ≠ 0 := ne_of_gt hρ_pos
  have huniq : UniqueDiffWithinAt ℝ (extChartAt I x).target y₀ :=
    uniqueDiffOn_extChartAt_target_apply (I := I) x hy₀_target
  rw [localDivergenceWithin_def, localDivergenceWithin_def]
  set u : E → ℝ := DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) x φ with hu_def
  set v : Fin (Module.finrank ℝ E) → E → ℝ :=
    fun i y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y
    with hv_def
  have hintegrand_eq : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
          (Geometry.Connection.sectionSmul
            (I := I) φ hφ X) i y *
          chartDensityOnE (I := I) g x y =
        u y * v i y := by
    intro y hy i
    rw [DifferentialGeometry.Geometry.Connection.chartCoeffOnE_sectionSmul
      (I := I) x φ hφ X i hy]
    change DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) x φ y * DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y *
        chartDensityOnE (I := I) g x y =
      u y * (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y)
    ring
  have hpartial_eq : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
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
          (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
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
    change DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) x φ y₀ = φ x
    exact DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_extChartAt (I := I) x φ hxsrc
  congr 1
  · rw [hu_eq_φ, mul_div_assoc]
  · have hρOnE : chartDensityOnE (I := I) g x y₀ = chartDensity (I := I) g x x := by
      change chartDensity (I := I) g x ((extChartAt I x).symm y₀) = _
      rw [hsymm_inv]
    have heach : ∀ i : Fin (Module.finrank ℝ E),
        v i y₀ *
          partialDerivWithin (E := E) (extChartAt I x).target i u y₀ =
          (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y₀ *
              partialDerivWithin (E := E) (extChartAt I x).target i u y₀) *
            chartDensity (I := I) g x x := by
      intro i
      change (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y₀ *
            chartDensityOnE (I := I) g x y₀) *
          partialDerivWithin (E := E) (extChartAt I x).target i u y₀ =
        (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y₀ *
            partialDerivWithin (E := E) (extChartAt I x).target i u y₀) *
          chartDensity (I := I) g x x
      rw [hρOnE]
      ring
    rw [show (∑ i : Fin (Module.finrank ℝ E),
              v i y₀ *
                partialDerivWithin (E := E) (extChartAt I x).target i u y₀) =
            ∑ i : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y₀ *
                  partialDerivWithin (E := E) (extChartAt I x).target i u y₀) *
                chartDensity (I := I) g x x from
          Finset.sum_congr rfl (fun i _ => heach i)]
    rw [← Finset.sum_mul]
    rw [mul_div_assoc, div_self hρ_ne, mul_one]
    have hchartCoeff : ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y₀ = DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x X i x := by
      intro i
      change DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x X i ((extChartAt I x).symm y₀) = _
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
          DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X φ x := by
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
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have huniq : UniqueDiffWithinAt ℝ (extChartAt I x).target y₀ :=
    uniqueDiffOn_extChartAt_target_apply (I := I) x hy₀_target
  have hchartCoeff_add : ∀ z ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x (X + Y) i z =
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x X i z + DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x Y i z := by
    intro z hz i
    classical
    set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
      trivializationAt E (TangentSpace I) x
    have hadd : (T ⟨z, (X + Y) z⟩).2 = (T ⟨z, X z⟩).2 + (T ⟨z, Y z⟩).2 := by
      have h := (T.linear ℝ hz).map_add (X z) (Y z)
      change (T ⟨z, X z + Y z⟩).2 = (T ⟨z, X z⟩).2 + (T ⟨z, Y z⟩).2
      exact h
    unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff
    rw [hadd, LinearEquiv.map_add, Finsupp.add_apply]
  have hchartCoeffOnE_add : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x (X + Y) i y =
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y + DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y := by
    intro y hy i
    have hsymm_source : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy
    have hsymm_chart : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
      exact hsymm_source
    have hsymm_base : (extChartAt I x).symm y ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
      exact hsymm_chart
    unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE
    exact hchartCoeff_add ((extChartAt I x).symm y) hsymm_base i
  have hpartial_split : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x (X + Y) i y *
          chartDensityOnE (I := I) g x y) y₀ =
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y *
          chartDensityOnE (I := I) g x y) y₀ +
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y *
          chartDensityOnE (I := I) g x y) y₀ := by
    intro i
    have hcongr : partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x (X + Y) i y *
          chartDensityOnE (I := I) g x y) y₀ =
        partialDerivWithin (E := E) (extChartAt I x).target i
          (fun y =>
            DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y * chartDensityOnE (I := I) g x y +
            DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y * chartDensityOnE (I := I) g x y) y₀ := by
      refine partialDerivWithin_congr_of_eqOn_of_mem ?_ hy₀_target
      intro y hy
      simp only []
      rw [hchartCoeffOnE_add y hy i]
      ring
    rw [hcongr]
    have hX_diff : DifferentiableWithinAt ℝ
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y *
          chartDensityOnE (I := I) g x y) (extChartAt I x).target y₀ :=
      chartCoeffOnE_mul_chartDensityOnE_differentiableWithinAt
        (I := I) g x X i hy₀_target
    have hY_diff : DifferentiableWithinAt ℝ
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y *
          chartDensityOnE (I := I) g x y) (extChartAt I x).target y₀ :=
      chartCoeffOnE_mul_chartDensityOnE_differentiableWithinAt
        (I := I) g x Y i hy₀_target
    exact partialDerivWithin_add (s := (extChartAt I x).target) (y := y₀) (i := i)
      _ _ huniq hX_diff hY_diff
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            partialDerivWithin (E := E) (extChartAt I x).target i
              (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x (X + Y) i y *
                chartDensityOnE (I := I) g x y) y₀) =
          ∑ i : Fin (Module.finrank ℝ E),
            (partialDerivWithin (E := E) (extChartAt I x).target i
              (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x X i y *
                chartDensityOnE (I := I) g x y) y₀ +
            partialDerivWithin (E := E) (extChartAt I x).target i
              (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x Y i y *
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
    rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]
    exact mem_chart_source H x
  have hy₀_target : y₀ ∈ (extChartAt I x).target :=
    (extChartAt I x).map_source hxsrc
  have hchartCoeff_zero : ∀ z ∈ (trivializationAt E (TangentSpace I) x).baseSet,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i z = 0 := by
    intro z hz i
    classical
    set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
      trivializationAt E (TangentSpace I) x
    have h0 : (T ⟨z, (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) z⟩).2 = 0 := by
      have h := (T.linear ℝ hz).map_zero
      change (T ⟨z, (0 : TangentSpace I z)⟩).2 = 0
      exact h
    unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff
    rw [h0]
    simp
  have hchartCoeffOnE_zero : ∀ y ∈ (extChartAt I x).target,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y = 0 := by
    intro y hy i
    have hsymm_source : (extChartAt I x).symm y ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hy
    have hsymm_chart : (extChartAt I x).symm y ∈ (chartAt H x).source := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
      exact hsymm_source
    have hsymm_base : (extChartAt I x).symm y ∈
        (trivializationAt E (TangentSpace I) x).baseSet := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.trivializationAt_baseSet_eq_chartAt_source]
      exact hsymm_chart
    unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE
    exact hchartCoeff_zero _ hsymm_base i
  have hpartial_zero : ∀ i : Fin (Module.finrank ℝ E),
      partialDerivWithin (E := E) (extChartAt I x).target i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
          (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) i y *
          chartDensityOnE (I := I) g x y) y₀ = 0 := by
    intro i
    have hcongr_zero :
        partialDerivWithin (E := E) (extChartAt I x).target i
          (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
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
              (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) x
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
    have htsa_zero : DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (ρ α : M → ℝ) x = 0 := by
      unfold DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction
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
          DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (ρ α : M → ℝ) x := by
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
      DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (ρ α : M → ℝ) x = 0 :=
    Global.sum_tangentSectionAction_partitionOfUnity_eq_zero ρ X (by simp)
  rw [hsum_action]
  ring




end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence

end

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

lemma tangentSectionAction_continuous_of_interior_support
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_int : tsupport f ⊆ I.interior M) :
    Continuous (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx_support : x ∈ tsupport f
  · have hx_int : x ∈ I.interior M := hf_int hx_support
    have hx_chart : x ∈ (chartAt H x).source := mem_chart_source H x
    have hx_target_int : extChartAt I x x ∈ interior (extChartAt I x).target :=
      extChartAt_mem_interior_target_of_isInteriorPoint
        (I := I) (M := M) x hx_chart hx_int
    have hsmooth : ContMDiffOn I 𝓘(ℝ) ∞ (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f)
        ((extChartAt I x).source ∩
          (extChartAt I x : M → E) ⁻¹' interior (extChartAt I x).target) :=
      DifferentialGeometry.Geometry.Operator.tangentSectionAction_contMDiffOn (I := I) x X hf
    have hxsrc : x ∈ (extChartAt I x).source := by
      rw [DifferentialGeometry.Geometry.Coordinates.Frame.extChartAt_source_eq_chartAt_source (I := I)]; exact hx_chart
    have hxU : x ∈ (extChartAt I x).source ∩
        (extChartAt I x : M → E) ⁻¹' interior (extChartAt I x).target :=
      ⟨hxsrc, hx_target_int⟩
    have hUopen : IsOpen ((extChartAt I x).source ∩
        (extChartAt I x : M → E) ⁻¹' interior (extChartAt I x).target) := by
      have hcontOn := continuousOn_extChartAt (I := I) x
      exact hcontOn.isOpen_inter_preimage (isOpen_extChartAt_source (I := I) x)
        isOpen_interior
    exact ((hsmooth x hxU).continuousWithinAt.continuousAt) (hUopen.mem_nhds hxU)
  · have h_open : IsOpen (tsupport f)ᶜ := (isClosed_tsupport _).isOpen_compl
    have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [h_open.mem_nhds hx_support] with y hy
      by_contra hne
      exact hy (subset_tsupport _ hne)
    have hev_action : DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hev.eventually_nhds] with y hy
      have hmfderiv_zero : mfderiv I 𝓘(ℝ) f y = 0 := by
        rw [Filter.EventuallyEq.mfderiv_eq hy, mfderiv_const]
        rfl
      change mfderiv I 𝓘(ℝ) f y (X y) = 0
      rw [hmfderiv_zero]; rfl
    exact (continuous_const.continuousAt.congr hev_action.symm)

omit [Module.Finite ℝ E] in
lemma support_smoothSmul_subset
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Function.support ((Geometry.Connection.sectionSmul (I := I) f hf X) : ∀ x, TangentSpace I x) ⊆
      Function.support (X : ∀ x, TangentSpace I x) := by
  intro x hx
  by_contra hneX
  have hXzero : X x = 0 := by
    change ¬X x ≠ 0 at hneX
    exact not_ne_iff.mp hneX
  have hYx : (Geometry.Connection.sectionSmul (I := I) f hf X : ∀ x, TangentSpace I x) x =
      (0 : TangentSpace I x) := by
    change f x • X x = (0 : TangentSpace I x)
    rw [hXzero]; exact smul_zero _
  exact hx hYx

omit [Module.Finite ℝ E] in
lemma support_smoothSmul_subset_left
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Function.support ((Geometry.Connection.sectionSmul (I := I) f hf X) : ∀ x, TangentSpace I x) ⊆
      Function.support f := by
  intro x hx
  by_contra hne
  have hzero : f x = 0 := Function.notMem_support.mp hne
  apply hx
  change f x • X x = 0
  rw [hzero]
  exact zero_smul ℝ (X x)

omit [Module.Finite ℝ E] in
lemma tsupport_smoothSmul_subset
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    tsupport ((Geometry.Connection.sectionSmul (I := I) f hf X) : ∀ x, TangentSpace I x) ⊆ tsupport X :=
  closure_minimal
    ((support_smoothSmul_subset (I := I) hf X).trans (subset_tsupport _))
    (isClosed_tsupport _)

omit [Module.Finite ℝ E] in
lemma tsupport_smoothSmul_subset_left
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    tsupport ((Geometry.Connection.sectionSmul (I := I) f hf X) : ∀ x, TangentSpace I x) ⊆ tsupport f :=
  closure_minimal
    ((support_smoothSmul_subset_left (I := I) hf X).trans (subset_tsupport f))
    (isClosed_tsupport _)

omit [Module.Finite ℝ E] in
lemma hasCompactSupport_smoothSmul
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport X) :
    HasCompactSupport (Geometry.Connection.sectionSmul (I := I) f hf X) :=
  hX.mono' ((support_smoothSmul_subset (I := I) hf X).trans (subset_tsupport _))

omit [Module.Finite ℝ E] in
lemma tsupport_smoothSmul_subset_interior
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX_int : tsupport X ⊆ I.interior M) :
    tsupport ((Geometry.Connection.sectionSmul (I := I) f hf X) : ∀ x, TangentSpace I x) ⊆ I.interior M :=
  (tsupport_smoothSmul_subset (I := I) hf X).trans hX_int

theorem integral_tangentSectionAction_eq_neg_integral_smul_divergence_with_boundary_of_integrable
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hprod : HasCompactSupport (Geometry.Connection.sectionSmul (I := I) f hf X))
    (hprod_int : tsupport (Geometry.Connection.sectionSmul (I := I) f hf X) ⊆ I.interior M)
    (hact_int : Integrable (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f)
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)) :
    ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, f x * divergenceGWithBoundary (I := I) g X x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
  let Y := Geometry.Connection.sectionSmul (I := I) f hf X
  have hdiv_zero :
      ∫ x, divergenceGWithBoundary (I := I) g Y x
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) = 0 :=
    integral_divergence_with_boundary_eq_zero_of_hasCompactSupport_of_interior_support
      (I := I) g Y hprod hprod_int
  have hdiv_supp : tsupport (divergenceGWithBoundary (I := I) g Y) ⊆
      I.interior M :=
    (tsupport_divergence_g_with_boundary_subset (I := I) g Y).trans hprod_int
  have hdiv_cont : Continuous (divergenceGWithBoundary (I := I) g Y) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport (divergenceGWithBoundary (I := I) g Y)
    · exact ((divergence_g_with_boundary_continuousOn_interior
        (I := I) g Y) x (hdiv_supp hx)).continuousAt
          (Geometry.Operator.WithBoundary.isOpen_interior.mem_nhds (hdiv_supp hx))
    · have hopen : IsOpen (tsupport (divergenceGWithBoundary (I := I) g Y))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have heq : divergenceGWithBoundary (I := I) g Y =ᶠ[𝓝 x]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        exact Function.notMem_support.mp (fun h => hy (subset_tsupport _ h))
      exact continuousAt_const.congr heq.symm
  have hdiv_int : Integrable (divergenceGWithBoundary (I := I) g Y)
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) :=
    Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hdiv_cont (hasCompactSupport_divergence_g_with_boundary
        (I := I) g hprod)
  have hmul_int : Integrable
      (fun x : M => f x * divergenceGWithBoundary (I := I) g X x)
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine (hdiv_int.sub hact_int).congr (Filter.Eventually.of_forall fun x => ?_)
    change divergenceGWithBoundary (I := I) g Y x -
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x = _
    rw [show Y = Geometry.Connection.sectionSmul (I := I) f hf X from rfl,
      divergence_g_with_boundary_smoothSmul (I := I) g f hf X x]
    ring
  have hsplit :
      ∫ x, divergenceGWithBoundary (I := I) g Y x
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
        (∫ x, f x * divergenceGWithBoundary (I := I) g X x
            ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g)) +
          ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x
            ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [show (fun x : M => divergenceGWithBoundary (I := I) g Y x) =
        fun x => f x * divergenceGWithBoundary (I := I) g X x +
          DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x by
      funext x
      exact divergence_g_with_boundary_smoothSmul (I := I) g f hf X x]
    exact integral_add hmul_int hact_int
  rw [hdiv_zero] at hsplit
  linarith

theorem integral_tangentSectionAction_eq_neg_integral_smul_divergence_with_boundary_of_hasCompactSupport
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hfc : HasCompactSupport f) (hf_int : tsupport f ⊆ I.interior M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, f x * divergenceGWithBoundary (I := I) g X x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
  have haction_support : Function.support (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f) ⊆
      tsupport f := by
    intro x hx
    by_contra hne
    have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport _).isOpen_compl
    have heq : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hne] with y hy
      exact Function.notMem_support.mp (fun h => hy (subset_tsupport _ h))
    apply hx
    change mfderiv I 𝓘(ℝ) f x (X x) = 0
    rw [heq.mfderiv_eq, mfderiv_const]
    rfl
  apply integral_tangentSectionAction_eq_neg_integral_smul_divergence_with_boundary_of_integrable
    (I := I) g hf X
  · exact hfc.mono' ((support_smoothSmul_subset_left (I := I) hf X).trans
      (subset_tsupport f))
  · exact (tsupport_smoothSmul_subset_left (I := I) hf X).trans hf_int
  · exact Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g (tangentSectionAction_continuous_of_interior_support
        (I := I) X hf hf_int) (hfc.mono' haction_support)

theorem integral_tangentSectionAction_eq_neg_integral_smul_divergence_with_boundary
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hf_int : tsupport f ⊆ I.interior M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport X)
    (hX_int : tsupport X ⊆ I.interior M) :
    ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, f x * divergenceGWithBoundary (I := I) g X x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    Geometry.Connection.sectionSmul (I := I) f hf X with hY_def
  have hY_cs : HasCompactSupport Y :=
    hasCompactSupport_smoothSmul (I := I) hf X hX
  have hY_int : tsupport (Y : ∀ x, TangentSpace I x) ⊆ I.interior M :=
    tsupport_smoothSmul_subset_interior (I := I) hf X hX_int
  have hY_div : ∀ x : M,
      divergenceGWithBoundary (I := I) g Y x =
        f x * divergenceGWithBoundary (I := I) g X x +
          DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x :=
    divergence_g_with_boundary_smoothSmul (I := I) g f hf X
  have hf_cont : Continuous f := hf.continuous
  have hX_div_cont : Continuous (divergenceGWithBoundary (I := I) g X) := by
    have hdiv_support : tsupport (divergenceGWithBoundary (I := I) g X) ⊆ tsupport X :=
      tsupport_divergence_g_with_boundary_subset
        (I := I) g X
    have hdiv_support_int :
        tsupport (divergenceGWithBoundary (I := I) g X) ⊆ I.interior M :=
      hdiv_support.trans hX_int
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx_support : x ∈ tsupport (divergenceGWithBoundary (I := I) g X)
    · have hx_int : x ∈ I.interior M := hdiv_support_int hx_support
      have hcont_int :
          ContinuousOn (divergenceGWithBoundary (I := I) g X) (I.interior M) :=
        divergence_g_with_boundary_continuousOn_interior (I := I) g X
      exact (hcont_int x hx_int).continuousAt (Geometry.Operator.WithBoundary.isOpen_interior.mem_nhds hx_int)
    · have h_open : IsOpen (tsupport (divergenceGWithBoundary (I := I) g X))ᶜ :=
        (isClosed_tsupport _).isOpen_compl
      have hev_zero : (divergenceGWithBoundary (I := I) g X) =ᶠ[𝓝 x]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [h_open.mem_nhds hx_support] with y hy
        by_contra hne
        exact hy (subset_tsupport _ hne)
      exact (continuous_const.continuousAt.congr hev_zero.symm)
  have hAct_cont : Continuous (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f) :=
    tangentSectionAction_continuous_of_interior_support (I := I) X hf hf_int
  have hX_div_cs : HasCompactSupport (divergenceGWithBoundary (I := I) g X) :=
    hasCompactSupport_divergence_g_with_boundary (I := I) g hX
  have hAct_cs : HasCompactSupport (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f) :=
    Global.hasCompactSupport_tangentSectionAction (I := I) hX f
  have hMul_cont : Continuous (fun x : M => f x * divergenceGWithBoundary (I := I) g X x) :=
    hf_cont.mul hX_div_cont
  have hMul_cs : HasCompactSupport (fun x : M => f x * divergenceGWithBoundary (I := I) g X x) :=
    hX_div_cs.mul_left
  have h_div_Y_zero :
      ∫ x, divergenceGWithBoundary (I := I) g Y x
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) = 0 :=
    integral_divergence_with_boundary_eq_zero_of_hasCompactSupport_of_interior_support
      (I := I) g Y hY_cs hY_int
  have h_eq_pointwise : ∀ x : M, divergenceGWithBoundary (I := I) g Y x =
      f x * divergenceGWithBoundary (I := I) g X x +
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x := hY_div
  have h_div_Y_split :
      ∫ x, divergenceGWithBoundary (I := I) g Y x
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, (f x * divergenceGWithBoundary (I := I) g X x +
                DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x)
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact h_eq_pointwise x
  have h_int_mul : Integrable (fun x : M => f x * divergenceGWithBoundary (I := I) g X x)
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) :=
    Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hMul_cont hMul_cs
  have h_int_act : Integrable (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f)
      (Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) :=
    Global.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      (I := I) g hAct_cont hAct_cs
  have h_int_split :
      ∫ x, (f x * divergenceGWithBoundary (I := I) g X x +
              DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x)
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, f x * divergenceGWithBoundary (I := I) g X x
            ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) +
          ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x
            ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_add h_int_mul h_int_act
  have h_sum_zero :
      ∫ x, f x * divergenceGWithBoundary (I := I) g X x
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) +
        ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
    rw [← h_int_split, ← h_div_Y_split]; exact h_div_Y_zero
  linarith [h_sum_zero]

private lemma tsupport_mul_subset_left (f h : M → ℝ) :
    tsupport (fun x : M => f x * h x) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hne
  have hf_zero : f x = 0 := by
    by_contra hne'
    exact hne (subset_tsupport _ hne')
  exact hx (by rw [hf_zero, zero_mul])

theorem integral_tangentSectionAction_mul_add_eq_neg_with_boundary
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ) ∞ h)
    (hf_int : tsupport f ⊆ I.interior M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport X)
    (hX_int : tsupport X ⊆ I.interior M) :
    ∫ x, (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x * h x +
            f x * DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X h x)
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, f x * h x * divergenceGWithBoundary (I := I) g X x
        ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  have hfh : ContMDiff I 𝓘(ℝ) ∞ (f * h) := hf.mul hh
  have hfh_int : tsupport (f * h) ⊆ I.interior M := by
    have : tsupport (fun x : M => (f * h) x) ⊆ tsupport f := by
      change tsupport (fun x : M => f x * h x) ⊆ tsupport f
      exact tsupport_mul_subset_left (M := M) f h
    exact this.trans hf_int
  have h_a := integral_tangentSectionAction_eq_neg_integral_smul_divergence_with_boundary
    (I := I) g hfh hfh_int X hX hX_int
  have h_leibniz : ∀ x : M,
      DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (f * h) x =
        DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x * h x +
          f x * DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X h x := fun x =>
    Global.tangentSectionAction_mul (I := I) X hf hh x
  have h_lhs_eq :
      ∫ x, DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X (f * h) x
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, (DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X f x * h x +
                f x * DifferentialGeometry.Geometry.Operator.DirectionalDerivative.tangentSectionAction (I := I) X h x)
          ∂(Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact h_leibniz x
  rw [← h_lhs_eq, h_a]
  rfl




end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence
