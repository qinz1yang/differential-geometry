module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open scoped ContDiff

namespace EuclideanSpace

theorem contDiff_apply (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

end EuclideanSpace
