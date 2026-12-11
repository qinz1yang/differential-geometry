module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def phaseField (G : ℝ → E → E →L[ℝ] E) (F : ℝ → E × E → E)
    (u q : ℝ → E) (t : ℝ) : E :=
  (Ring.inverse (G t (u t))) (F t (u t, q t) - deriv (fun s => G s (u s) (q t)) t)

theorem momentum_deriv_eq_force_iff_velocity_deriv_eq_phaseField
    (G : ℝ → E → E →L[ℝ] E) (F : ℝ → E × E → E) (u q : ℝ → E) (t : ℝ)
    (hG : Function.Bijective (G t (u t)))
    (hA : DifferentiableAt ℝ (fun s => G s (u s)) t)
    (hq : DifferentiableAt ℝ q t) :
    deriv (fun s => G s (u s) (q s)) t = F t (u t, q t) ↔
      deriv q t = phaseField G F u q t := by
  let A : ℝ → E →L[ℝ] E := fun s => G s (u s)
  let d : E := deriv (fun s => A s (q t)) t
  have hA' : DifferentiableAt ℝ A t := hA
  have hd : d = deriv A t (q t) := by
    dsimp only [d]
    rw [deriv_clm_apply hA' (differentiableAt_const (c := q t))]
    simp
  have hmom : deriv (fun s => A s (q s)) t = d + A t (deriv q t) := by
    rw [deriv_clm_apply hA' hq, hd]
  have hunit : IsUnit (A t) :=
    (ContinuousLinearMap.isUnit_iff_bijective).mpr hG
  let U : E →L[ℝ] E := ↑hunit.unit
  let V : E →L[ℝ] E := ↑(hunit.unit)⁻¹
  have hUA : U = A t := hunit.unit_spec
  have hUV (x : E) : V (U x) = x := by
    dsimp only [U, V]
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  have hVU (x : E) : U (V x) = x := by
    dsimp only [U, V]
    rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
  have hinv : Ring.inverse (A t) = V := by
    rw [show A t = ↑hunit.unit from hunit.unit_spec.symm]
    exact Ring.inverse_unit hunit.unit
  have hphase : phaseField G F u q t = (Ring.inverse (A t)) (F t (u t, q t) - d) := rfl
  constructor
  · intro h
    rw [hmom] at h
    have h' : A t (deriv q t) = F t (u t, q t) - d := by
      rw [← h]
      abel
    rw [hphase, hinv]
    calc
      deriv q t = V (U (deriv q t)) := (hUV (deriv q t)).symm
      _ = V (F t (u t, q t) - d) := congrArg V h'
  · intro h
    rw [hphase, hinv] at h
    rw [hmom]
    have h' : A t (deriv q t) = F t (u t, q t) - d := by
      calc
        A t (deriv q t) = U (V (F t (u t, q t) - d)) := by
          rw [h, ← hUA]
        _ = F t (u t, q t) - d := hVU _
    rw [h']
    abel

end DifferentialGeometry.Geometry.Geodesic
