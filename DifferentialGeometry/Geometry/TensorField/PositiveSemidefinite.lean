module

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Geometry.TensorField.Evaluation
public import DifferentialGeometry.Analysis.LinearAlgebra.QuadraticForm.PositiveSemidefinite

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry

open Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
private theorem eval02_slots_eq
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (m : Fin 2 -> TangentSpace I x) (v w : TangentSpace I x)
    (h0 : m 0 = v) (h1 : m 1 = w) :
    A m = tensorBilinearEval (I := I) (M := M) A v w := by
  congr 1
  funext i
  fin_cases i <;> simp [h0, h1]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
private theorem quad02_add_smul_eq
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {v w : TangentSpace I x} {a : Real}
    (hsym : tensorBilinearEval (I := I) (M := M) A w v =
      tensorBilinearEval (I := I) (M := M) A v w) :
    tensorQuadraticForm (I := I) (M := M) A (v + a • w) =
      tensorQuadraticForm (I := I) (M := M) A v +
        2 * a * tensorBilinearEval (I := I) (M := M) A v w +
        a * a * tensorQuadraticForm (I := I) (M := M) A w := by
  let m : Fin 2 -> TangentSpace I x := fun _ => v + a • w
  have h0 := A.map_update_add m (0 : Fin 2) v (a • w)
  have h00 :
      Function.update m (0 : Fin 2) (v + a • w) = m := by
    funext i
    fin_cases i <;> simp [m]
  have h0v :
      A (Function.update m (0 : Fin 2) v) =
        tensorBilinearEval (I := I) (M := M) A v (v + a • w) := by
    apply eval02_slots_eq
    · simp [m]
    · simp [m]
  have h0w :
      A (Function.update m (0 : Fin 2) (a • w)) =
        a * tensorBilinearEval (I := I) (M := M) A w (v + a • w) := by
    have hsmul := A.map_update_smul m (0 : Fin 2) a w
    have hslot :
        A (Function.update m (0 : Fin 2) w) =
          tensorBilinearEval (I := I) (M := M) A w (v + a • w) := by
      apply eval02_slots_eq
      · simp [m]
      · simp [m]
    calc
      A (Function.update m (0 : Fin 2) (a • w))
          = a • A (Function.update m (0 : Fin 2) w) := by
              exact hsmul
      _ = a * tensorBilinearEval (I := I) (M := M) A w (v + a • w) := by
              simp [hslot, smul_eq_mul]
  have hfirst :
      tensorQuadraticForm (I := I) (M := M) A (v + a • w) =
        tensorBilinearEval (I := I) (M := M) A v (v + a • w) +
          a * tensorBilinearEval (I := I) (M := M) A w (v + a • w) := by
    calc
      tensorQuadraticForm (I := I) (M := M) A (v + a • w) = A m := by
        rfl
      _ = A (Function.update m (0 : Fin 2) (v + a • w)) := by rw [h00]
      _ = A (Function.update m (0 : Fin 2) v) +
            A (Function.update m (0 : Fin 2) (a • w)) := by
              exact h0
      _ = tensorBilinearEval (I := I) (M := M) A v (v + a • w) +
            a * tensorBilinearEval (I := I) (M := M) A w (v + a • w) := by
              rw [h0v, h0w]
  have hv_add :
      tensorBilinearEval (I := I) (M := M) A v (v + a • w) =
        tensorQuadraticForm (I := I) (M := M) A v +
          a * tensorBilinearEval (I := I) (M := M) A v w := by
    let mv : Fin 2 -> TangentSpace I x := fun i => if i = 0 then v else v + a • w
    have hslot :
        mv = Function.update mv (1 : Fin 2) (v + a • w) := by
      funext i
      fin_cases i <;> simp [mv]
    have hadd := A.map_update_add mv (1 : Fin 2) v (a • w)
    have hleft :
        A (Function.update mv (1 : Fin 2) (v + a • w)) =
          tensorBilinearEval (I := I) (M := M) A v (v + a • w) := by
      apply eval02_slots_eq <;> simp [mv]
    have hvv :
        A (Function.update mv (1 : Fin 2) v) =
          tensorQuadraticForm (I := I) (M := M) A v := by
      calc
        A (Function.update mv (1 : Fin 2) v) =
            tensorBilinearEval (I := I) (M := M) A v v := by
              apply eval02_slots_eq <;> simp [mv]
        _ = tensorQuadraticForm (I := I) (M := M) A v := by
              rw [self]
    have hvw_smul :
        A (Function.update mv (1 : Fin 2) (a • w)) =
          a * tensorBilinearEval (I := I) (M := M) A v w := by
      have hsmul := A.map_update_smul mv (1 : Fin 2) a w
      have hvw :
          A (Function.update mv (1 : Fin 2) w) =
            tensorBilinearEval (I := I) (M := M) A v w := by
        apply eval02_slots_eq <;> simp [mv]
      calc
        A (Function.update mv (1 : Fin 2) (a • w))
            = a • A (Function.update mv (1 : Fin 2) w) := by
                exact hsmul
        _ = a * tensorBilinearEval (I := I) (M := M) A v w := by
                simp [hvw, smul_eq_mul]
    calc
      tensorBilinearEval (I := I) (M := M) A v (v + a • w)
          = A (Function.update mv (1 : Fin 2) (v + a • w)) := by
              rw [hleft]
      _ = A (Function.update mv (1 : Fin 2) v) +
            A (Function.update mv (1 : Fin 2) (a • w)) := by
              exact hadd
      _ = tensorQuadraticForm (I := I) (M := M) A v +
            a * tensorBilinearEval (I := I) (M := M) A v w := by
              rw [hvv, hvw_smul]
  have hw_add :
      tensorBilinearEval (I := I) (M := M) A w (v + a • w) =
        tensorBilinearEval (I := I) (M := M) A w v +
          a * tensorQuadraticForm (I := I) (M := M) A w := by
    let mw : Fin 2 -> TangentSpace I x := fun i => if i = 0 then w else v + a • w
    have hadd := A.map_update_add mw (1 : Fin 2) v (a • w)
    have hleft :
        A (Function.update mw (1 : Fin 2) (v + a • w)) =
          tensorBilinearEval (I := I) (M := M) A w (v + a • w) := by
      apply eval02_slots_eq <;> simp [mw]
    have hwv :
        A (Function.update mw (1 : Fin 2) v) =
          tensorBilinearEval (I := I) (M := M) A w v := by
      apply eval02_slots_eq <;> simp [mw]
    have hww_smul :
        A (Function.update mw (1 : Fin 2) (a • w)) =
          a * tensorQuadraticForm (I := I) (M := M) A w := by
      have hsmul := A.map_update_smul mw (1 : Fin 2) a w
      have hww :
          A (Function.update mw (1 : Fin 2) w) =
            tensorQuadraticForm (I := I) (M := M) A w := by
        calc
          A (Function.update mw (1 : Fin 2) w) =
              tensorBilinearEval (I := I) (M := M) A w w := by
                apply eval02_slots_eq <;> simp [mw]
          _ = tensorQuadraticForm (I := I) (M := M) A w := by
                rw [self]
      calc
        A (Function.update mw (1 : Fin 2) (a • w))
            = a • A (Function.update mw (1 : Fin 2) w) := by
                exact hsmul
        _ = a * tensorQuadraticForm (I := I) (M := M) A w := by
                simp [hww, smul_eq_mul]
    calc
      tensorBilinearEval (I := I) (M := M) A w (v + a • w)
          = A (Function.update mw (1 : Fin 2) (v + a • w)) := by
              rw [hleft]
      _ = A (Function.update mw (1 : Fin 2) v) +
            A (Function.update mw (1 : Fin 2) (a • w)) := by
              exact hadd
      _ = tensorBilinearEval (I := I) (M := M) A w v +
            a * tensorQuadraticForm (I := I) (M := M) A w := by
              rw [hwv, hww_smul]
  calc
    tensorQuadraticForm (I := I) (M := M) A (v + a • w)
        = tensorBilinearEval (I := I) (M := M) A v (v + a • w) +
            a * tensorBilinearEval (I := I) (M := M) A w (v + a • w) := hfirst
    _ = tensorQuadraticForm (I := I) (M := M) A v +
          2 * a * tensorBilinearEval (I := I) (M := M) A v w +
          a * a * tensorQuadraticForm (I := I) (M := M) A w := by
            rw [hv_add, hw_add, hsym]
            ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
theorem psd_null_left
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {v : TangentSpace I x}
    (hsym : ∀ u w : TangentSpace I x,
      tensorBilinearEval (I := I) (M := M) A u w = tensorBilinearEval (I := I) (M := M) A w u)
    (hpsd : ∀ u : TangentSpace I x, 0 ≤ tensorQuadraticForm (I := I) (M := M) A u)
    (hnull : tensorQuadraticForm (I := I) (M := M) A v = 0) :
    ∀ w : TangentSpace I x, tensorBilinearEval (I := I) (M := M) A v w = 0 := by
  classical
  have h_eval_zero : ∀ u w : TangentSpace I x,
      tensorBilinearEval (I := I) (M := M) A u w =
        A (Function.update (fun _ : Fin 2 => w) 0 u) := by
    intro u w
    unfold tensorBilinearEval
    congr 1
    funext i
    fin_cases i <;> simp
  have h_eval_one : ∀ u w : TangentSpace I x,
      tensorBilinearEval (I := I) (M := M) A u w =
        A (Function.update (fun _ : Fin 2 => u) 1 w) := by
    intro u w
    unfold tensorBilinearEval
    congr 1
    funext i
    fin_cases i <;> simp
  let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
    LinearMap.mk₂ ℝ (fun u w => tensorBilinearEval (I := I) (M := M) A u w)
      (by
        intro u₁ u₂ w
        rw [h_eval_zero (u₁ + u₂) w, h_eval_zero u₁ w, h_eval_zero u₂ w]
        exact A.map_update_add (fun _ : Fin 2 => w) 0 u₁ u₂)
      (by
        intro c u w
        rw [h_eval_zero (c • u) w, h_eval_zero u w]
        exact A.map_update_smul (fun _ : Fin 2 => w) 0 c u)
      (by
        intro u w₁ w₂
        rw [h_eval_one u (w₁ + w₂), h_eval_one u w₁, h_eval_one u w₂]
        exact A.map_update_add (fun _ : Fin 2 => u) 1 w₁ w₂)
      (by
        intro c u w
        rw [h_eval_one u (c • w), h_eval_one u w]
        exact A.map_update_smul (fun _ : Fin 2 => u) 1 c w)
  have hBquad : ∀ u : TangentSpace I x, B u u = tensorQuadraticForm (I := I) (M := M) A u := by
    intro u
    change tensorBilinearEval (I := I) (M := M) A u u = tensorQuadraticForm (I := I) (M := M) A u
    rw [self]
  have hB : B.IsPosSemidef :=
    { isSymm := ⟨fun u w => hsym u w⟩
      isNonneg := ⟨fun u => by rw [hBquad u]; exact hpsd u⟩ }
  intro w
  exact BilinForm.IsPosSemidef.apply_eq_zero_of_apply_self_eq_zero B hB
    (by rw [hBquad v]; exact hnull) w

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I 1 M] in
theorem psd_null_right
    {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    {v : TangentSpace I x}
    (hsym : ∀ u w : TangentSpace I x,
      tensorBilinearEval (I := I) (M := M) A u w = tensorBilinearEval (I := I) (M := M) A w u)
    (hpsd : ∀ u : TangentSpace I x, 0 ≤ tensorQuadraticForm (I := I) (M := M) A u)
    (hnull : tensorQuadraticForm (I := I) (M := M) A v = 0) :
    ∀ w : TangentSpace I x, tensorBilinearEval (I := I) (M := M) A w v = 0 := by
  intro w
  rw [← hsym v w]
  exact psd_null_left (I := I) (M := M) A hsym hpsd hnull w

end DifferentialGeometry
