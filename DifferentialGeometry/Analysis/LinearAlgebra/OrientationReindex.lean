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

theorem Orientation.reindex_trans {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ μ : Type*} (e : ι ≃ κ) (f : κ ≃ μ) (o : Orientation ℝ V ι) :
    Orientation.reindex ℝ V (e.trans f) o =
      Orientation.reindex ℝ V f (Orientation.reindex ℝ V e o) := by
  induction o using Module.Ray.ind with
  | h v hv => rfl

theorem Orientation.neg_eq_iff_ne {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    (h : Fintype.card ι = Module.finrank ℝ V) {X Y : Orientation ℝ V ι} :
    -X = Y ↔ X ≠ Y := by
  have hneg : -X = Y ↔ X = -Y := by
    constructor
    · intro hXY
      rw [← hXY, neg_neg]
    · intro hXY
      rw [hXY, neg_neg]
  rw [hneg]
  exact (Orientation.ne_iff_eq_neg X Y h).symm

end
