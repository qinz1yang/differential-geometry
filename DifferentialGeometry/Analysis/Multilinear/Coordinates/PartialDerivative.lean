module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.ModelBasis

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Analysis.Multilinear.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]

def partialDeriv (i : Fin (Module.finrank ℝ E)) (u : E → ℝ) (y : E) : ℝ :=
  fderiv ℝ u y ((chartModelBasis E) i)

end DifferentialGeometry.Analysis.Multilinear.Coordinates
