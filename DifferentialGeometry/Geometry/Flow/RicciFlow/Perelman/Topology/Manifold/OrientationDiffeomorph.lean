module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Orientation

@[expose] public section

set_option autoImplicit false
noncomputable section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
variable {ι ι' : Type*}

theorem Orientation.map_reindex (e : ι ≃ ι') (L : E ≃ₗ[ℝ] F)
    (o : Orientation ℝ E ι) :
    Orientation.reindex ℝ F e (Orientation.map ι L o) =
      Orientation.map ι' L (Orientation.reindex ℝ E e o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl
