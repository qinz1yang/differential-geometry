module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.Instances.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold

namespace DifferentialGeometry

theorem hasDerivAt_val_zero_of_hasMFDerivAt {f : ℝ → EuclideanHalfSpace 1} {t : ℝ}
    {f' : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace (𝓡∂ 1) (f t)}
    (hf : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) f t f') :
    HasDerivAt (fun s => (f s).val 0)
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (f' 1)) t := by
  obtain ⟨-, hd⟩ := hf
  simp only [writtenInExtChartAt, mfld_simps] at hd
  have h1 := ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    (x := (f t).val)).comp t (hasFDerivWithinAt_univ.mp hd)
  exact h1.hasDerivAt

end DifferentialGeometry
