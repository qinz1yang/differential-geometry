module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefix.Defs

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem cstar_numerics {r ρ c Qb R Rad L κ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hc : 0 ≤ c)
    (hQb : 1 ≤ Qb) (hR : 1 ≤ R)
    (hκdef : κ = min (min (r / 50) (ρ / 2))
      (min 1 (1 / (2 * Real.sqrt 3 * (9 + 2 * Real.exp 4)))))
    (hL1 : 2 * ρ ≤ L / 2) (hL2 : Rad + 8 * c / κ < L / 2) :
    0 < κ / Real.sqrt (Qb * R) ∧ Qb * R / κ ^ 2 * (κ / Real.sqrt (Qb * R)) ^ 2 ≤ 1 ∧
      κ / Real.sqrt (Qb * R) ≤ r / 50 ∧ 1 / r ^ 2 ≤ Qb * R / κ ^ 2 ∧
      2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤ Qb * R / κ ^ 2 ∧
      κ / Real.sqrt (Qb * R) ≤ ρ / Real.sqrt (2 * (Qb * R)) ∧
      2 * (ρ / Real.sqrt (2 * (Qb * R))) ≤ L / 2 / Real.sqrt R ∧
      Rad / Real.sqrt R + 8 / (κ / Real.sqrt (Qb * R)) * (c / Qb / R) < L / 2 / Real.sqrt R := by
  set C₁ : ℝ := 2 * Real.sqrt 3 * (9 + 2 * Real.exp 4) with hC₁
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have he : 0 < Real.exp 4 := Real.exp_pos 4
  have hC₁1 : 1 ≤ C₁ := by
    have : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hC₁]
    nlinarith only [this, he]
  have hκpos : 0 < κ := by
    rw [hκdef]
    refine lt_min (lt_min (by positivity) (by positivity)) (lt_min one_pos ?_)
    exact one_div_pos.mpr (by linarith only [hC₁1])
  have hκr : κ ≤ r / 50 := hκdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hκρ : κ ≤ ρ / 2 := hκdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hκ1 : κ ≤ 1 := hκdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hκC : κ ≤ 1 / C₁ := hκdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hQR1 : 1 ≤ Qb * R := by nlinarith only [hQb, hR]
  have hQR0 : 0 < Qb * R := zero_lt_one.trans_le hQR1
  have hsQR : 0 < Real.sqrt (Qb * R) := Real.sqrt_pos.mpr hQR0
  have hsQR1 : 1 ≤ Real.sqrt (Qb * R) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hQR1
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr (zero_lt_one.trans_le hR)
  have hsq : Real.sqrt (Qb * R) ^ 2 = Qb * R := Real.sq_sqrt hQR0.le
  have hκ2 : κ ^ 2 ≤ 1 / C₁ := by nlinarith only [hκpos, hκ1, hκC]
  refine ⟨div_pos hκpos hsQR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, hsq]
    have : Qb * R / κ ^ 2 * (κ ^ 2 / (Qb * R)) = 1 := by field_simp
    rw [this]
  · exact (div_le_self hκpos.le hsQR1).trans hκr
  · have hκr' : κ ^ 2 ≤ r ^ 2 := by
      have : κ ≤ r := hκr.trans (by linarith only [hr])
      nlinarith only [hκpos, hr, this]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 1 * κ ^ 2 = κ ^ 2 := one_mul _
      _ ≤ r ^ 2 := hκr'
      _ = 1 * r ^ 2 := (one_mul _).symm
      _ ≤ Qb * R * r ^ 2 := mul_le_mul_of_nonneg_right hQR1 (sq_nonneg r)
  · have hmax : 6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4) ≤ (9 + 2 * Real.exp 4) * Qb := by
      have : max (6 * Qb) (2 * Real.exp 4) ≤ 6 * Qb + 2 * Real.exp 4 :=
        max_le (by linarith only [he]) (by linarith only [hQb])
      nlinarith only [this, hQb, he]
    have h1 : 2 * Real.sqrt 3 * (6 * Qb / 2 + max (6 * Qb) (2 * Real.exp 4)) * R ≤
        C₁ * (Qb * R) := by
      rw [hC₁]
      have hR0 : 0 ≤ R := zero_le_one.trans hR
      have := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 3)
      calc _ ≤ (2 * Real.sqrt 3 * ((9 + 2 * Real.exp 4) * Qb)) * R :=
          mul_le_mul_of_nonneg_right this hR0
        _ = 2 * Real.sqrt 3 * (9 + 2 * Real.exp 4) * (Qb * R) := by ring
    have h2 : C₁ ≤ 1 / κ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hκ2 (by linarith only [hC₁1] : (0 : ℝ) ≤ C₁)
      rw [mul_one_div_cancel (by linarith only [hC₁1])] at this
      exact this
    calc _ ≤ C₁ * (Qb * R) := h1
      _ ≤ 1 / κ ^ 2 * (Qb * R) := mul_le_mul_of_nonneg_right h2 hQR0.le
      _ = Qb * R / κ ^ 2 := by ring
  · have hs2 : Real.sqrt (2 * (Qb * R)) = Real.sqrt 2 * Real.sqrt (Qb * R) :=
      Real.sqrt_mul (by norm_num) _
    have hs2le : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hs20 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [hs2, ← div_div]
    apply div_le_div_of_nonneg_right _ hsQR.le
    rw [le_div_iff₀ hs20]
    nlinarith only [hκpos, hκρ, hs2le]
  · have hle : Real.sqrt R ≤ Real.sqrt (2 * (Qb * R)) :=
      Real.sqrt_le_sqrt (by nlinarith only [hQb, hR])
    have h1 : ρ / Real.sqrt (2 * (Qb * R)) ≤ ρ / Real.sqrt R :=
      div_le_div_of_nonneg_left hρ.le hsR hle
    have h2 : 2 * (ρ / Real.sqrt R) ≤ L / 2 / Real.sqrt R := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hL1 hsR.le
    linarith only [h1, h2]
  · have hsle : Real.sqrt R ≤ Real.sqrt (Qb * R) :=
      Real.sqrt_le_sqrt (by nlinarith only [hQb, hR])
    have hterm : 8 / (κ / Real.sqrt (Qb * R)) * (c / Qb / R) =
        8 * c / κ / Real.sqrt (Qb * R) := by
      set s := Real.sqrt (Qb * R) with hs
      rw [div_div c Qb R, ← hsq]
      field_simp
    have hterm2 : 8 * c / κ / Real.sqrt (Qb * R) ≤ 8 * c / κ / Real.sqrt R :=
      div_le_div_of_nonneg_left (by positivity) hsR hsle
    rw [hterm]
    calc Rad / Real.sqrt R + 8 * c / κ / Real.sqrt (Qb * R)
        ≤ Rad / Real.sqrt R + 8 * c / κ / Real.sqrt R := by linarith only [hterm2]
      _ = (Rad + 8 * c / κ) / Real.sqrt R := by ring
      _ < L / 2 / Real.sqrt R := div_lt_div_of_pos_right hL2 hsR


theorem exists_trace_transport {H : EventData.ObservedHistory.{u}} {f l l' : Fin (H.eventCount + 1)}
    {hle : f ≤ l} (hle' : f ≤ l') {x : (H.stage l).Carrier} (x' : (H.stage l').Carrier)
    (hl : l = l') (hx : HEq x x') (A : Surgery.Topology.BackwardPointTrace H f l hle x) :
    ∃ A' : Surgery.Topology.BackwardPointTrace H f l' hle' x', ∀ (m : Fin (H.eventCount + 1)) (h1 : f ≤ m)
      (h2 : m ≤ l) (h2' : m ≤ l'), A'.point m h1 h2' = A.point m h1 h2 := by
  subst hl
  obtain rfl := eq_of_heq hx
  exact ⟨A, fun _ _ _ _ => rfl⟩

theorem ofPrefix_point_heq (K : Surgery.Topology.RetainedCoreHistory.{u}) (k : Fin (K.eventCount + 1))
    {first last : Fin ((K.prefixAt k).eventCount + 1)} {hle : first ≤ last}
    {x : ((K.prefixAt k).stage last).Carrier}
    (Btr : Surgery.Topology.BackwardPointTrace (K.prefixAt k).toHistory first last hle x)
    (m : Fin ((K.prefixAt k).eventCount + 1)) (hm1 : first ≤ m) (hm2 : m ≤ last)
    (m' : Fin (K.eventCount + 1)) (hm' : m'.val = m.val)
    (h1 : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) first ≤ m')
    (h2 : m' ≤ Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) last) :
    HEq ((K.backwardPointTraceOfPrefix k Btr).point m' h1 h2) (Btr.point m hm1 hm2) := by
  obtain ⟨mv, hmv⟩ := m
  obtain ⟨mv', hmv'⟩ := m'
  simp only at hm'
  subst hm'
  rfl

end DifferentialGeometry.RicciFlow.LongTime
