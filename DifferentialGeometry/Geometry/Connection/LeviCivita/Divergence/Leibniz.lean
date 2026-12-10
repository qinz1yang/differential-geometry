module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import DifferentialGeometry.Geometry.Coordinates.Fields.LocalScalarRegularity
public import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Geometry.Operator.DirectionalDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def sectionSmul (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x : M => φ x • X x, hφ.smul_section X.contMDiff⟩

omit [Module.Finite ℝ E] in
@[simp] lemma sectionSmul_apply (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (sectionSmul (I := I) φ hφ X) x = φ x • X x := rfl

lemma chartCoeff_sectionSmul (α : M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E))
    {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) α
        (sectionSmul (I := I) φ hφ X) i x =
      φ x * DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) α X i x := by
  classical
  set T : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)) :=
    trivializationAt E (TangentSpace I) α
  have hlin : (T ⟨x, (sectionSmul (I := I) φ hφ X) x⟩).2 =
      φ x • (T ⟨x, X x⟩).2 := by
    have h := (T.linear ℝ hx).map_smul (φ x) (X x)
    change (T ⟨x, φ x • X x⟩).2 = φ x • (T ⟨x, X x⟩).2
    exact h
  unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff
  rw [hlin]
  rw [LinearEquiv.map_smul]
  rw [Finsupp.smul_apply, smul_eq_mul]

lemma chartCoeffOnE_sectionSmul (α : M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (i : Fin (Module.finrank ℝ E))
    {y : E} (hy : y ∈ (extChartAt I α).target) :
    DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α
        (sectionSmul (I := I) φ hφ X) i y =
      DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ y *
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y := by
  have hsymm_source : (extChartAt I α).symm y ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hy
  have hsymm_chart : (extChartAt I α).symm y ∈ (chartAt H α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)] at hsymm_source
    exact hsymm_source
  have hsymm_base : (extChartAt I α).symm y ∈
      (trivializationAt E (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source]
    exact hsymm_chart
  unfold DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE
    DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE
  exact chartCoeff_sectionSmul (I := I) α φ hφ X i hsymm_base

noncomputable def chartDivergenceDensity (rho : M → ℝ) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (∑ i : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
      (fun y : E =>
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y *
          DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y)
      (extChartAt I α x)) / rho x

noncomputable def divergenceDensity (rho : M → ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  chartDivergenceDensity (I := I) rho x X x

@[simp] lemma divergenceDensity_def (rho : M → ℝ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceDensity (I := I) rho X x = chartDivergenceDensity (I := I) rho x X x := rfl

theorem chartDivergenceDensity_smul [I.Boundaryless]
    (rho : M → ℝ) (α : M) {x : M} (hx : x ∈ (chartAt H α).source)
    (hρ : ContMDiffOn I 𝓘(ℝ) ∞ rho (chartAt H α).source) (hρpos : 0 < rho x)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    chartDivergenceDensity (I := I) rho α (sectionSmul (I := I) φ hφ X) x =
      φ x * chartDivergenceDensity (I := I) rho α X x +
        tangentSectionAction (I := I) X φ x := by
  classical
  set y₀ : E := extChartAt I α x with hy₀_def
  have hxsrc : x ∈ (extChartAt I α).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    exact hx
  have hy₀_target : y₀ ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source hxsrc
  have hρ_ne : rho x ≠ 0 := ne_of_gt hρpos
  rw [chartDivergenceDensity, chartDivergenceDensity]
  set u : E → ℝ := DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ with hu_def
  set v : Fin (Module.finrank ℝ E) → E → ℝ :=
    fun i y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y *
      DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y with hv_def
  have hintegrand_eq : ∀ y ∈ (extChartAt I α).target,
      ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α
            (sectionSmul (I := I) φ hφ X) i y *
          DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y = u y * v i y := by
    intro y hy i
    rw [chartCoeffOnE_sectionSmul (I := I) α φ hφ X i hy]
    change DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ y *
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y *
          DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y =
      u y * (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y *
        DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y)
    ring
  have htarget_open : IsOpen (extChartAt I α).target := isOpen_extChartAt_target (I := I) α
  have htarget_nhd : (extChartAt I α).target ∈ 𝓝 y₀ := htarget_open.mem_nhds hy₀_target
  have hpartial_eq : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α
            (sectionSmul (I := I) φ hφ X) i y *
          DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y) y₀ =
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => u y * v i y) y₀ := by
    intro i
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    have hev : (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α
            (sectionSmul (I := I) φ hφ X) i y *
          DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y) =ᶠ[𝓝 y₀]
        (fun y => u y * v i y) := by
      filter_upwards [htarget_nhd] with y hy
      exact hintegrand_eq y hy i
    rw [hev.fderiv_eq]
  have hu_diff : DifferentiableAt ℝ u y₀ := by
    have hu_smooth : ContDiffOn ℝ ∞ u (extChartAt I α).target :=
      DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffOn (I := I) α hφ
    have hu_at : ContDiffAt ℝ ∞ u y₀ :=
      (hu_smooth y₀ hy₀_target).contDiffAt htarget_nhd
    exact hu_at.differentiableAt (by simp)
  have hρ_diff : DifferentiableAt ℝ
      (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho) y₀ := by
    have hρ_at : ContDiffAt ℝ ∞
        (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho) y₀ :=
      DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_contDiffAt_of_contMDiffOn
        (I := I) α hρ (chartAt H α).open_source hy₀_target (by
        rw [hy₀_def, (extChartAt I α).left_inv hxsrc]
        exact hx)
    exact hρ_at.differentiableAt (by simp)
  have hv_diff : ∀ i : Fin (Module.finrank ℝ E), DifferentiableAt ℝ (v i) y₀ := by
    intro i
    have hcoe : DifferentiableAt ℝ
        (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i) y₀ := by
      have hc_smooth : ContDiffOn ℝ ∞
          (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i)
          (extChartAt I α).target :=
        DifferentialGeometry.Geometry.Coordinates.Fields.chartCoeffOnE_contDiffOn (I := I) α X i
      have hc_at : ContDiffAt ℝ ∞
          (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i) y₀ :=
        (hc_smooth y₀ hy₀_target).contDiffAt htarget_nhd
      exact hc_at.differentiableAt (by simp)
    exact hcoe.mul hρ_diff
  have hLeibniz : ∀ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (fun y => u y * v i y) y₀ =
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y₀ * v i y₀ +
          u y₀ * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (v i) y₀ := by
    intro i
    unfold DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv
    have hmul : fderiv ℝ (fun y => u y * v i y) y₀ =
        u y₀ • fderiv ℝ (v i) y₀ + v i y₀ • fderiv ℝ u y₀ :=
      fderiv_fun_mul hu_diff (hv_diff i)
    rw [hmul]
    rw [add_apply, smul_apply, smul_apply]
    simp only [smul_eq_mul]
    ring
  have hLHS_num :
      ∑ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (fun y => DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α
            (sectionSmul (I := I) φ hφ X) i y *
            DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y) y₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y₀ * v i y₀ +
          u y₀ * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (v i) y₀) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hpartial_eq i, hLeibniz i]
  rw [hLHS_num]
  rw [Finset.sum_add_distrib]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
            u y₀ * DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (v i) y₀) =
          u y₀ *
            ∑ i : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i (v i) y₀ from
        (Finset.mul_sum _ _ _).symm]
  rw [add_div, add_comm]
  have hsymm_inv : (extChartAt I α).symm y₀ = x := (extChartAt I α).left_inv hxsrc
  have hu_eq_φ : u y₀ = φ x := by
    change DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ y₀ = φ x
    exact DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_extChartAt (I := I) α φ hxsrc
  congr 1
  · rw [hu_eq_φ, mul_div_assoc]
  · have hρOnE : DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y₀ = rho x := by
      change rho ((extChartAt I α).symm y₀) = rho x
      rw [hsymm_inv]
    have heach : ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y₀ * v i y₀ =
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y₀ *
            DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y₀) * rho x := by
      intro i
      change DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y₀ *
          (DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y₀ *
            DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α rho y₀) =
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y₀ *
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y₀) * rho x
      rw [hρOnE]
      ring
    rw [show (∑ i : Fin (Module.finrank ℝ E),
              DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y₀ * v i y₀) =
            ∑ i : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i u y₀ *
                DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y₀) * rho x from
          Finset.sum_congr rfl (fun i _ => heach i)]
    rw [← Finset.sum_mul, mul_div_assoc, div_self hρ_ne, mul_one]
    have hchartCoeff : ∀ i : Fin (Module.finrank ℝ E),
        DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeffOnE (I := I) α X i y₀ =
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) α X i x := by
      intro i
      change DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) α X i
        ((extChartAt I α).symm y₀) = _
      rw [hsymm_inv]
    rw [Operator.tangentSectionAction_chartLocal_of_boundaryless (I := I) α X hφ hx]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hchartCoeff i]
    change DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ) y₀ *
          DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) α X i x =
      DifferentialGeometry.Geometry.Coordinates.Fields.Vector.chartCoeff (I := I) α X i x *
        DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
          (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := I) α φ)
          (extChartAt I α x)
    ring

theorem divergenceDensity_smul [I.Boundaryless]
    (rho : M → ℝ) (x : M) (hρ : ContMDiffOn I 𝓘(ℝ) ∞ rho (chartAt H x).source)
    (hρpos : 0 < rho x) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    divergenceDensity (I := I) rho (sectionSmul (I := I) φ hφ X) x =
      φ x * divergenceDensity (I := I) rho X x + tangentSectionAction (I := I) X φ x := by
  rw [divergenceDensity_def, divergenceDensity_def]
  exact chartDivergenceDensity_smul (I := I) rho x (mem_chart_source H x)
    hρ hρpos φ hφ X

end Connection
end Geometry
end DifferentialGeometry
