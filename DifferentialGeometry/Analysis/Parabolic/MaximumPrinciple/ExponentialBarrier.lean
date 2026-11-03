module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Parabolic

def exponentialBarrierPhi
    (epsilon A origin h t : Real) : Real :=
  epsilon * Real.exp (A * (t - origin)) * h

def exponentialBarrierPsi
    (kappa epsilon B origin t : Real) : Real :=
  kappa * epsilon * Real.exp (B * (t - origin))

theorem exists_exponential_barrier_parameters
    {C Ch S : Real} (hC : 0 <= C) (hCh : 0 <= Ch) :
    exists A B kappa : Real,
      0 < kappa ∧ C < A - Ch ∧ C < B ∧
        forall s, s ∈ Set.Icc (0 : Real) S ->
          C * kappa * Real.exp ((B - A) * s) < 1 := by
  let A := C + Ch + 1
  let B := A + 1
  let kappa := (2 * (C + 1) * Real.exp S)⁻¹
  have hC1 : 0 < C + 1 := by linarith
  have hden : 0 < 2 * (C + 1) * Real.exp S := by positivity
  refine ⟨A, B, kappa, inv_pos.mpr hden, ?_, ?_, ?_⟩
  · dsimp only [A]
    linarith
  · dsimp only [B, A]
    linarith
  · intro s hs
    have hexp : Real.exp s <= Real.exp S := Real.exp_le_exp.mpr hs.2
    have hfactor : 0 <= C * kappa := mul_nonneg hC (inv_pos.mpr hden).le
    calc
      C * kappa * Real.exp ((B - A) * s) =
          C * kappa * Real.exp s := by
            congr 2
            dsimp only [B]
            ring
      _ <= C * kappa * Real.exp S :=
        mul_le_mul_of_nonneg_left hexp hfactor
      _ = C / (2 * (C + 1)) := by
        dsimp only [kappa]
        field_simp [Real.exp_ne_zero]
      _ < 1 := by
        rw [div_lt_one (by positivity : 0 < 2 * (C + 1))]
        linarith

theorem control_mul_exponentialBarrierPsi_lt_phi
    {C A B kappa epsilon origin stop t h : Real}
    (hclock : origin <= t) (htstop : t <= stop)
    (hepsilon : 0 < epsilon) (hh : 1 <= h)
    (hsmall : forall s, s ∈ Set.Icc (0 : Real) (stop - origin) ->
      C * kappa * Real.exp ((B - A) * s) < 1) :
    C * exponentialBarrierPsi kappa epsilon B origin t <
      exponentialBarrierPhi epsilon A origin h t := by
  have htau : t - origin ∈ Set.Icc (0 : Real) (stop - origin) := by
    constructor <;> linarith
  have hfactor : 0 < epsilon * Real.exp (A * (t - origin)) := by positivity
  have hstrict : C * kappa * Real.exp ((B - A) * (t - origin)) < h :=
    (hsmall (t - origin) htau).trans_le hh
  have hexp : Real.exp (B * (t - origin)) =
      Real.exp (A * (t - origin)) *
        Real.exp ((B - A) * (t - origin)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold exponentialBarrierPsi exponentialBarrierPhi
  rw [hexp]
  nlinarith

theorem exponentialBarrierPsi_derivative_gt_control_mul_psi
    {C B kappa epsilon origin t : Real}
    (hCB : C < B) (hkappa : 0 < kappa) (hepsilon : 0 < epsilon) :
    C * exponentialBarrierPsi kappa epsilon B origin t <
      B * exponentialBarrierPsi kappa epsilon B origin t := by
  have hpsi : 0 < exponentialBarrierPsi kappa epsilon B origin t := by
    unfold exponentialBarrierPsi
    positivity
  exact mul_lt_mul_of_pos_right hCB hpsi

theorem supported_exponentialBarrierPhi_heat_gt_control_mul_phi
    {C Ch A epsilon origin t h lap : Real}
    (hCA : C < A - Ch) (hepsilon : 0 < epsilon)
    (hh : 1 <= h) (hlap : lap <= Ch * h) :
    C * (epsilon * Real.exp (A * (t - origin)) * h) <
      A * (epsilon * Real.exp (A * (t - origin)) * h) -
        epsilon * Real.exp (A * (t - origin)) * lap := by
  let factor := epsilon * Real.exp (A * (t - origin))
  have hfactor : 0 < factor := by
    dsimp only [factor]
    positivity
  have hphi : 0 < factor * h :=
    mul_pos hfactor (lt_of_lt_of_le zero_lt_one hh)
  have hlapScaled : factor * lap <= Ch * (factor * h) := by
    calc
      factor * lap <= factor * (Ch * h) :=
        mul_le_mul_of_nonneg_left hlap hfactor.le
      _ = Ch * (factor * h) := by ring
  dsimp only [factor] at hphi hlapScaled ⊢
  nlinarith

end DifferentialGeometry.Analysis.Parabolic
