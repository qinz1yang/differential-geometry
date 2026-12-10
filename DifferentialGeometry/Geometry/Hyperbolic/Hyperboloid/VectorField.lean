module

public import DifferentialGeometry.Geometry.Connection.LeviCivita.Koszul.Scalar
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Manifold

@[expose] public section

noncomputable section

open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def spaceVectorField (v : E) (x : Hyperboloid E) : TangentSpace 𝓘(ℝ, E) x :=
  (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) x).symm v

theorem tangentConstAt_spaceVectorField (x : Hyperboloid E) (v : E) :
    DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart (𝕜 := Real) (I := 𝓘(ℝ, E)) x ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x).continuousLinearMapAt Real x (spaceVectorField v x)) = spaceVectorField v := by
  funext y
  have h := DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart_self_continuousLinearMapAt
    (𝕜 := Real) (I := 𝓘(ℝ, E)) x (spaceVectorField v x)
  unfold DifferentialGeometry.Geometry.Connection.TensorNabla.tangentConstInChart at h ⊢
  rw [tangent_trivializationAt_symmL] at h ⊢
  exact h

theorem mdifferentiableAt_spaceVectorField (x : Hyperboloid E) (v : E) :
    MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E))
      (fun y : Hyperboloid E =>
        (⟨y, spaceVectorField v y⟩ : TangentBundle 𝓘(ℝ, E) (Hyperboloid E))) x := by
  rw [← tangentConstAt_spaceVectorField x v]
  exact DifferentialGeometry.Geometry.Connection.mdifferentiableAt_tangentConstInChart_self
    (I := 𝓘(ℝ, E)) x (spaceVectorField v x)

end DifferentialGeometry.Hyperboloid
