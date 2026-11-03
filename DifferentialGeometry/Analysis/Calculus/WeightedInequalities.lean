module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Calculus

private theorem sum_wmid_mul_le_sqrt {ι : Type*} (S : Finset ι)
    (wlo wmid whi : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < wlo i ∧ 0 < wmid i ∧ 0 < whi i ∧ wmid i ^ 2 = wlo i * whi i)
    (u v : ι → ℝ) :
    ∑ i ∈ S, wmid i * (u i * v i) ≤
      Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) *
        Real.sqrt (∑ i ∈ S, wlo i * (v i) ^ 2) := by
  set p : ι → ℝ := fun i => Real.sqrt (whi i) * u i with hp
  set q : ι → ℝ := fun i => Real.sqrt (wlo i) * v i with hq
  have hp_sq : ∀ i ∈ S, (p i) ^ 2 = whi i * (u i) ^ 2 := by
    intro i hi
    obtain ⟨hwlo, hwmid, hwhi, hsq⟩ := hw i hi
    rw [hp, mul_pow, Real.sq_sqrt hwhi.le]
  have hq_sq : ∀ i ∈ S, (q i) ^ 2 = wlo i * (v i) ^ 2 := by
    intro i hi
    obtain ⟨hwlo, hwmid, hwhi, hsq⟩ := hw i hi
    rw [hq, mul_pow, Real.sq_sqrt hwlo.le]
  have hwmid : ∀ i ∈ S, wmid i = Real.sqrt (wlo i) * Real.sqrt (whi i) := by
    intro i hi
    obtain ⟨hwlo, hwmid, hwhi, hsq⟩ := hw i hi
    rw [← Real.sqrt_mul hwlo.le, ← hsq, Real.sqrt_sq_eq_abs, abs_of_pos hwmid]
  have hpq : ∀ i ∈ S, wmid i * (u i * v i) = p i * q i := by
    intro i hi
    rw [hwmid i hi, hp, hq]
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S p q
  rw [Finset.sum_congr rfl hp_sq, Finset.sum_congr rfl hq_sq] at hCS
  have hsq : (∑ i ∈ S, wmid i * (u i * v i)) ^ 2 ≤
      (∑ i ∈ S, whi i * (u i) ^ 2) * (∑ i ∈ S, wlo i * (v i) ^ 2) := by
    rw [Finset.sum_congr rfl hpq]
    exact hCS
  have hA0 : 0 ≤ ∑ i ∈ S, whi i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.2.1.le (sq_nonneg _))
  have hle : ∑ i ∈ S, wmid i * (u i * v i) ≤
      Real.sqrt ((∑ i ∈ S, whi i * (u i) ^ 2) * (∑ i ∈ S, wlo i * (v i) ^ 2)) := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul hA0 (∑ i ∈ S, wlo i * (v i) ^ 2)] at hle
  exact hle

private theorem sum_wmid_mul_le_sqrt_same {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (u v : ι → ℝ) :
    ∑ i ∈ S, w i * (u i * v i) ≤
      Real.sqrt (∑ i ∈ S, w i * (u i) ^ 2) *
        Real.sqrt (∑ i ∈ S, w i * (v i) ^ 2) := by
  set p : ι → ℝ := fun i => Real.sqrt (w i) * u i with hp
  set q : ι → ℝ := fun i => Real.sqrt (w i) * v i with hq
  have hp_sq : ∀ i ∈ S, (p i) ^ 2 = w i * (u i) ^ 2 := by
    intro i hi
    rw [hp, mul_pow, Real.sq_sqrt (hw i hi).le]
  have hq_sq : ∀ i ∈ S, (q i) ^ 2 = w i * (v i) ^ 2 := by
    intro i hi
    rw [hq, mul_pow, Real.sq_sqrt (hw i hi).le]
  have hpq : ∀ i ∈ S, w i * (u i * v i) = p i * q i := by
    intro i hi
    have hw' : w i = Real.sqrt (w i) * Real.sqrt (w i) := by
      rw [← Real.sqrt_mul (hw i hi).le, ← pow_two, Real.sqrt_sq_eq_abs,
        abs_of_pos (hw i hi)]
    rw [hw', hp, hq]
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S p q
  rw [Finset.sum_congr rfl hp_sq, Finset.sum_congr rfl hq_sq] at hCS
  have hsq : (∑ i ∈ S, w i * (u i * v i)) ^ 2 ≤
      (∑ i ∈ S, w i * (u i) ^ 2) * (∑ i ∈ S, w i * (v i) ^ 2) := by
    rw [Finset.sum_congr rfl hpq]
    exact hCS
  have hA0 : 0 ≤ ∑ i ∈ S, w i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _))
  have hle : ∑ i ∈ S, w i * (u i * v i) ≤
      Real.sqrt ((∑ i ∈ S, w i * (u i) ^ 2) * (∑ i ∈ S, w i * (v i) ^ 2)) := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul hA0 (∑ i ∈ S, w i * (v i) ^ 2)] at hle
  exact hle

private theorem two_mul_young {x y beta epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    2 * beta * (x * y) ≤ epsilon * x ^ 2 + (beta ^ 2 / epsilon) * y ^ 2 := by
  set s := Real.sqrt epsilon with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hepsilon
  have hs2 : s ^ 2 = epsilon := Real.sq_sqrt hepsilon.le
  have hexpand : (s * x - (beta / s) * y) ^ 2 =
      s ^ 2 * x ^ 2 - 2 * (s * (beta / s)) * (x * y) + (beta ^ 2 / s ^ 2) * y ^ 2 := by
    field_simp
    ring
  have hcancel : s * (beta / s) = beta := by field_simp
  rw [hcancel, hs2] at hexpand
  nlinarith only [sq_nonneg (s * x - (beta / s) * y), hexpand]

private theorem two_mul_young_linear {x gamma epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    2 * gamma * x ≤ epsilon * x ^ 2 + gamma ^ 2 / epsilon := by
  have hkey : epsilon * (epsilon * x ^ 2 + gamma ^ 2 / epsilon - 2 * gamma * x) =
      (epsilon * x - gamma) ^ 2 := by
    field_simp
    ring
  nlinarith only [sq_nonneg (epsilon * x - gamma), hkey, hepsilon]

private theorem two_mul_sum_ladder_core {ι : Type*} (S : Finset ι)
    (wlo wmid whi : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < wlo i ∧ 0 < wmid i ∧ 0 < whi i ∧ wmid i ^ 2 = wlo i * whi i)
    (u fd fs f : ι → ℝ) {alpha beta gamma D : ℝ} (hD : 0 ≤ D)
    (hsplit : ∀ i ∈ S, f i = fd i + fs i)
    (hladder : Real.sqrt (∑ i ∈ S, wlo i * (fd i) ^ 2) ≤
      alpha * Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) +
        beta * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) + gamma)
    (hstat : ∑ i ∈ S, wmid i * (fs i) ^ 2 ≤ D ^ 2) :
    2 * ∑ i ∈ S, wmid i * (u i * f i) ≤
      2 * alpha * (∑ i ∈ S, whi i * (u i) ^ 2) +
        2 * beta * (Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) *
          Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2)) +
        2 * gamma * Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) +
        2 * D * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) := by
  set A := ∑ i ∈ S, whi i * (u i) ^ 2 with hA
  set E := ∑ i ∈ S, wmid i * (u i) ^ 2 with hE
  set B := ∑ i ∈ S, wlo i * (fd i) ^ 2 with hB
  set C := ∑ i ∈ S, wmid i * (fs i) ^ 2 with hC
  have hA0 : 0 ≤ A := by
    rw [hA]
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.2.1.le (sq_nonneg _))
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.1.le (sq_nonneg _))
  set sA := Real.sqrt A with hsA
  set sE := Real.sqrt E with hsE
  have hsA0 : 0 ≤ sA := by rw [hsA]; exact Real.sqrt_nonneg A
  have hsE0 : 0 ≤ sE := by rw [hsE]; exact Real.sqrt_nonneg E
  have hsA2 : sA ^ 2 = A := by rw [hsA]; exact Real.sq_sqrt hA0
  have hsE2 : sE ^ 2 = E := by rw [hsE]; exact Real.sq_sqrt hE0
  have hcross := sum_wmid_mul_le_sqrt S wlo wmid whi hw u fd
  have hcross' : ∑ i ∈ S, wmid i * (u i * fd i) ≤
      alpha * A + beta * (sA * sE) + gamma * sA := by
    calc
      ∑ i ∈ S, wmid i * (u i * fd i) ≤ Real.sqrt A * Real.sqrt B := by
        simpa only [← hA, ← hB] using hcross
      _ = sA * Real.sqrt B := by rw [← hsA]
      _ ≤ sA * (alpha * sA + beta * sE + gamma) := by
        refine mul_le_mul_of_nonneg_left ?_ hsA0
        simpa only [← hA, ← hB, ← hE, ← hsA, ← hsE] using hladder
      _ = alpha * A + beta * (sA * sE) + gamma * sA := by
        rw [show sA * (alpha * sA + beta * sE + gamma) =
          alpha * sA ^ 2 + beta * (sA * sE) + gamma * sA by ring, hsA2]
  have hstatle := sum_wmid_mul_le_sqrt_same S wmid (fun i hi => (hw i hi).2.1) u fs
  have hC_le : Real.sqrt C ≤ D := by
    have h := Real.sqrt_le_sqrt (by simpa only [← hC] using hstat)
    rwa [Real.sqrt_sq hD] at h
  have hstat' : ∑ i ∈ S, wmid i * (u i * fs i) ≤ sE * D := by
    calc
      ∑ i ∈ S, wmid i * (u i * fs i) ≤ Real.sqrt E * Real.sqrt C := by
        simpa only [← hE, ← hC] using hstatle
      _ = sE * Real.sqrt C := by rw [← hsE]
      _ ≤ sE * D := mul_le_mul_of_nonneg_left hC_le hsE0
  have hsum : ∑ i ∈ S, wmid i * (u i * f i) =
      (∑ i ∈ S, wmid i * (u i * fd i)) + ∑ i ∈ S, wmid i * (u i * fs i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hsplit i hi]
    ring
  rw [hsum]
  nlinarith only [hcross', hstat']

theorem two_mul_sum_ladder_le {ι : Type*} (S : Finset ι) (wlo wmid whi : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < wlo i ∧ 0 < wmid i ∧ 0 < whi i ∧ wmid i ^ 2 = wlo i * whi i)
    (u fd fs f : ι → ℝ) {alpha beta D epsilon : ℝ} (hD : 0 ≤ D) (hepsilon : 0 < epsilon)
    (hsplit : ∀ i ∈ S, f i = fd i + fs i)
    (hladder : Real.sqrt (∑ i ∈ S, wlo i * (fd i) ^ 2) ≤
      alpha * Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) +
        beta * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2))
    (hstat : ∑ i ∈ S, wmid i * (fs i) ^ 2 ≤ D ^ 2) :
    2 * ∑ i ∈ S, wmid i * (u i * f i) ≤
      (2 * alpha + epsilon) * (∑ i ∈ S, whi i * (u i) ^ 2) +
        (beta ^ 2 / epsilon) * (∑ i ∈ S, wmid i * (u i) ^ 2) +
        2 * D * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) := by
  have hcore := two_mul_sum_ladder_core S wlo wmid whi hw u fd fs f (gamma := 0) hD hsplit
    (by simpa using hladder) hstat
  have hA0 : 0 ≤ ∑ i ∈ S, whi i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.2.1.le (sq_nonneg _))
  have hE0 : 0 ≤ ∑ i ∈ S, wmid i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.1.le (sq_nonneg _))
  have hyoung := two_mul_young (x := Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2))
    (y := Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2)) (beta := beta)
    (epsilon := epsilon) hepsilon
  rw [Real.sq_sqrt hA0, Real.sq_sqrt hE0] at hyoung
  nlinarith only [hcore, hyoung]

theorem two_mul_sum_ladder_add_le {ι : Type*} (S : Finset ι) (wlo wmid whi : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < wlo i ∧ 0 < wmid i ∧ 0 < whi i ∧ wmid i ^ 2 = wlo i * whi i)
    (u fd fs f : ι → ℝ) {alpha beta gamma D epsilon : ℝ} (hD : 0 ≤ D)
    (hepsilon : 0 < epsilon)
    (hsplit : ∀ i ∈ S, f i = fd i + fs i)
    (hladder : Real.sqrt (∑ i ∈ S, wlo i * (fd i) ^ 2) ≤
      alpha * Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2) +
        beta * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) + gamma)
    (hstat : ∑ i ∈ S, wmid i * (fs i) ^ 2 ≤ D ^ 2) :
    2 * ∑ i ∈ S, wmid i * (u i * f i) ≤
      (2 * alpha + 2 * epsilon) * (∑ i ∈ S, whi i * (u i) ^ 2) +
        (beta ^ 2 / epsilon) * (∑ i ∈ S, wmid i * (u i) ^ 2) +
        2 * D * Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2) + gamma ^ 2 / epsilon := by
  have hcore := two_mul_sum_ladder_core S wlo wmid whi hw u fd fs f hD hsplit hladder hstat
  have hA0 : 0 ≤ ∑ i ∈ S, whi i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.2.1.le (sq_nonneg _))
  have hE0 : 0 ≤ ∑ i ∈ S, wmid i * (u i) ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi).2.1.le (sq_nonneg _))
  have hyoung := two_mul_young (x := Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2))
    (y := Real.sqrt (∑ i ∈ S, wmid i * (u i) ^ 2)) (beta := beta)
    (epsilon := epsilon) hepsilon
  rw [Real.sq_sqrt hA0, Real.sq_sqrt hE0] at hyoung
  have hyoung' := two_mul_young_linear (x := Real.sqrt (∑ i ∈ S, whi i * (u i) ^ 2))
    (gamma := gamma) (epsilon := epsilon) hepsilon
  rw [Real.sq_sqrt hA0] at hyoung'
  nlinarith only [hcore, hyoung, hyoung']

end DifferentialGeometry.Analysis.Calculus
