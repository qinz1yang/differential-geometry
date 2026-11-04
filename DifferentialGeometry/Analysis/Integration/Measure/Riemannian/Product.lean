
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.HaarBasis
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.ProductModel

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Module
open scoped ENNReal

namespace DifferentialGeometry
namespace Integral
namespace Measure

open Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance instE : MeasurableSpace E := borel E
local instance instEB : BorelSpace E := ⟨rfl⟩

noncomputable def finrankProdRealEquiv :
    Fin (Module.finrank ℝ (E × ℝ)) ≃ Fin (Module.finrank ℝ E) ⊕ Fin (Module.finrank ℝ ℝ) :=
  (finCongr (Module.finrank_prod (M := E) (M' := ℝ))).trans finSumFinEquiv.symm

theorem addHaar_chartModelBasis_prod_real :
    ENNReal.ofReal |(((chartModelBasis E).prod (chartModelBasis ℝ)).det
        ((chartModelBasis (E × ℝ)).reindex (finrankProdRealEquiv (E := E))))| •
        ((chartModelBasis (E × ℝ)).addHaar) =
      (modelHaar (E := E)).prod (modelHaar (E := ℝ)) := by
  simpa only [finrankProdRealEquiv, finrankProdEquiv] using
    addHaar_chartModelBasis_prod (E := E) (F := ℝ)

theorem modelHaar_prod_real :
    cast (congrArg (fun m : MeasurableSpace (E × ℝ) => @Measure (E × ℝ) m)
        (@BorelSpace.measurable_eq (E × ℝ) _
          (@Prod.instMeasurableSpace E ℝ _ _) (Prod.borelSpace)))
      ((modelHaar (E := E)).prod (modelHaar (E := ℝ))) =
    ENNReal.ofReal |(((chartModelBasis E).prod (chartModelBasis ℝ)).det
        ((chartModelBasis (E × ℝ)).reindex (finrankProdRealEquiv (E := E))))| •
      modelHaar (E := E × ℝ) := by
  simpa only [finrankProdRealEquiv, finrankProdEquiv] using
    modelHaar_prod (E := E) (F := ℝ)

end Measure
end Integral
end DifferentialGeometry
