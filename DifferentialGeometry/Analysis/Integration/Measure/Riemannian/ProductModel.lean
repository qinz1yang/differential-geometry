module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.HaarBasis

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

open DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private local instance instMeasurableSpaceProductModelE : MeasurableSpace E := borel E
private local instance instBorelSpaceProductModelE : BorelSpace E := ⟨rfl⟩
local instance instF : MeasurableSpace F := borel F
local instance instFB : BorelSpace F := ⟨rfl⟩

theorem cast_smul_measure {X : Type*} {m₁ m₂ : MeasurableSpace X} (hm : m₁ = m₂)
    (c : ℝ≥0∞) (μ : @Measure X m₁) :
    cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) (c • μ) =
      c • cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ := by
  cases hm
  rfl

theorem cast_addHaar {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {m₁ m₂ : MeasurableSpace X} (hm : m₁ = m₂)
    (b₁ : @BorelSpace X _ m₁) (b₂ : @BorelSpace X _ m₂) (b : Basis ι ℝ X) :
    cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm)
        (@Module.Basis.addHaar ι X _ _ _ m₁ b₁ b) =
      @Module.Basis.addHaar ι X _ _ _ m₂ b₂ b := by
  let _ := b₁
  let _ := b₂
  cases hm
  rfl

noncomputable def finrankProdEquiv :
    Fin (Module.finrank ℝ (E × F)) ≃ Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ F) :=
  (finCongr (Module.finrank_prod (M := E) (M' := F))).trans finSumFinEquiv.symm

theorem addHaar_chartModelBasis_prod :
    ENNReal.ofReal |(((chartModelBasis E).prod (chartModelBasis F)).det
        ((chartModelBasis (E × F)).reindex (finrankProdEquiv (E := E) (F := F))))| •
        ((chartModelBasis (E × F)).addHaar) =
      (Chart.modelHaar (E := E)).prod (Chart.modelHaar (E := F)) := by
  have h := Module.Basis.det_smul_addHaar ((chartModelBasis E).prod (chartModelBasis F))
    ((chartModelBasis (E × F)).reindex (finrankProdEquiv (E := E) (F := F)))
  rw [Module.Basis.addHaar_reindex, Module.Basis.prod_addHaar] at h
  exact h

theorem modelHaar_prod :
    cast (congrArg (fun m : MeasurableSpace (E × F) => @Measure (E × F) m)
        (@BorelSpace.measurable_eq (E × F) _
          (@Prod.instMeasurableSpace E F _ _) (Prod.borelSpace)))
      ((Chart.modelHaar (E := E)).prod (Chart.modelHaar (E := F))) =
    ENNReal.ofReal |(((chartModelBasis E).prod (chartModelBasis F)).det
        ((chartModelBasis (E × F)).reindex (finrankProdEquiv (E := E) (F := F))))| •
      Chart.modelHaar (E := E × F) := by
  have h := addHaar_chartModelBasis_prod (E := E) (F := F)
  have h1 := congrArg
    (cast (congrArg (fun m : MeasurableSpace (E × F) => @Measure (E × F) m)
      (@BorelSpace.measurable_eq (E × F) _
        (@Prod.instMeasurableSpace E F _ _) (Prod.borelSpace)))) h
  rw [cast_smul_measure] at h1
  · rw [cast_addHaar] at h1
    · exact h1.symm
    · exact (Prod.borelSpace).measurable_eq
  · exact (Prod.borelSpace).measurable_eq

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian
