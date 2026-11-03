module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Def

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem exists_whitney_isotopy (m r : ℕ) (hr : 1 ≤ r) (hrm : r + 2 ≤ m) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set (Fin m → ℝ), IsCompact K ∧ K ⊆ whitneyDom m η ∧
      ∃ Hs : ℝ → (Fin m → ℝ) → (Fin m → ℝ),
        ContDiff ℝ ∞ (fun p : ℝ × (Fin m → ℝ) => Hs p.1 p.2) ∧
        (∀ t, Function.Bijective (Hs t)) ∧ (∀ t y, Function.Bijective (fderiv ℝ (Hs t) y)) ∧
        (∀ t y, y ∉ K → Hs t y = y) ∧ (∀ t, t ≤ 0 → ∀ y, Hs t y = y) ∧
        (∀ t, 1 ≤ t → ∀ y, Hs t y = Hs 1 y) ∧
        ∀ y ∈ whitneyA m r, y ∈ whitneyDom m η → Hs 1 y ∉ whitneyB m r := by
  classical
  have hm3 : 3 ≤ m := by omega
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin m, (i : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i : Fin m, (i : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  have h01 : i₀ ≠ i₁ := by
    intro h; rw [h] at hi₀; omega
  have hc0 : ∀ y : Fin m → ℝ, coordN y 0 = y i₀ := fun y => by
    have h : 0 < m := by omega
    simp only [coordN, h, dite_true]; congr 1; exact Fin.ext hi₀.symm
  have hc1 : ∀ y : Fin m → ℝ, coordN y 1 = y i₁ := fun y => by
    have h : 1 < m := by omega
    simp only [coordN, h, dite_true]; congr 1; exact Fin.ext hi₁.symm
  have hge2 : ∀ i : Fin m, i ≠ i₀ → i ≠ i₁ → 2 ≤ (i : ℕ) := by
    intro i h0 h1
    have h0' : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext (by rw [h, hi₀]))
    have h1' : (i : ℕ) ≠ 1 := fun h => h1 (Fin.ext (by rw [h, hi₁]))
    omega
  obtain ⟨a, a₂, γ, L, δ, ε, c, ha1, haa₂, ha₂γ, hL1, hLγ, hδ0, hδ1, hδγ, hε0, hεη, hc0', hc1',
      hcγ, hγη⟩ :
      ∃ a a₂ γ L δ ε c : ℝ, 1 < a ∧ a < a₂ ∧ a₂ ^ 2 < γ ∧ 1 < L ∧ L ^ 2 * γ < (1 + η) ^ 2 ∧
        0 < δ ∧ δ ≤ 1 ∧ δ ^ 2 * γ < η ^ 2 ∧ 0 < ε ∧ ε < η ∧ 0 < c ∧ c < 1 ∧ 1 < c ^ 2 * γ ∧
        γ < (1 + η) ^ 2 := by
    set e : ℝ := min η 1 with he
    have he0 : 0 < e := lt_min hη one_pos
    have he1 : e ≤ 1 := min_le_right _ _
    have heη : e ≤ η := min_le_left _ _
    have hpos : 0 < 1 + e / 2 := by linarith
    refine ⟨1 + e / 8, 1 + e / 4, (1 + e / 2) ^ 2, 1 + e / 8, e / 4, e / 2,
      (1 + e / 4) / (1 + e / 2), by linarith, by linarith, ?_, by linarith, ?_, by linarith,
      by linarith, ?_, by linarith, by linarith, by positivity, ?_, ?_, ?_⟩
    · exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
    · have hee : e * e ≤ e * 1 := mul_le_mul_of_nonneg_left he1 he0.le
      have h1 : (1 + e / 8) * (1 + e / 2) < 1 + η := by linarith only [hee, he0, heη]
      have h2 : 0 ≤ (1 + e / 8) * (1 + e / 2) := by positivity
      calc (1 + e / 8) ^ 2 * (1 + e / 2) ^ 2 = ((1 + e / 8) * (1 + e / 2)) ^ 2 := by ring
        _ < (1 + η) ^ 2 := pow_lt_pow_left₀ h1 h2 two_ne_zero
    · have hee : e * e ≤ e * 1 := mul_le_mul_of_nonneg_left he1 he0.le
      have h1 : e / 4 * (1 + e / 2) < η := by linarith only [hee, he0, heη]
      have h2 : 0 ≤ e / 4 * (1 + e / 2) := by positivity
      calc (e / 4) ^ 2 * (1 + e / 2) ^ 2 = (e / 4 * (1 + e / 2)) ^ 2 := by ring
        _ < η ^ 2 := pow_lt_pow_left₀ h1 h2 two_ne_zero
    · rw [div_lt_one hpos]; linarith
    · rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      have : (1 : ℝ) ^ 2 < (1 + e / 4) ^ 2 := pow_lt_pow_left₀ (by linarith) zero_le_one two_ne_zero
      simpa using this
    · exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  obtain ⟨T, hTs, hTm, hT0, hT1, hTz, hTo⟩ : ∃ T : ℝ → ℝ, ContDiff ℝ ∞ T ∧ Monotone T ∧
      (∀ x, 0 ≤ T x) ∧ (∀ x, T x ≤ 1) ∧ (∀ x, x ≤ 0 → T x = 0) ∧ (∀ x, 1 ≤ x → T x = 1) :=
    ⟨Real.smoothTransition, Real.smoothTransition.contDiff, Real.smoothTransition.monotone,
      Real.smoothTransition.nonneg, Real.smoothTransition.le_one,
      fun _ hx => Real.smoothTransition.zero_of_nonpos hx,
      fun _ hx => Real.smoothTransition.one_of_one_le hx⟩
  obtain ⟨S, hSs, hSm, hSlo, hShi, hS0⟩ : ∃ S : ℝ → ℝ, ContDiff ℝ ∞ S ∧ Monotone S ∧
      (∀ x, x ≤ -δ → S x = x) ∧ (∀ x, L ≤ x → S x = x) ∧ S 0 = 1 := by
    have hu1 : ∀ x : ℝ, 0 ≤ x → T ((x + δ) / δ) = 1 := fun x hx =>
      hTo _ (by rw [le_div_iff₀ hδ0]; linarith)
    have hw0 : ∀ x : ℝ, x ≤ 1 → T ((x - 1) / (L - 1)) = 0 := fun x hx =>
      hTz _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hlo : ∀ x : ℝ, x ≤ 0 → x + T ((x + δ) / δ) * (1 - T ((x - 1) / (L - 1))) * (1 - x) =
        x + T ((x + δ) / δ) * (1 - x) := fun x hx => by rw [hw0 x (by linarith)]; ring
    have hhi : ∀ x : ℝ, 0 ≤ x → x + T ((x + δ) / δ) * (1 - T ((x - 1) / (L - 1))) * (1 - x) =
        1 + T ((x - 1) / (L - 1)) * (x - 1) := fun x hx => by rw [hu1 x hx]; ring
    have hhi1 : ∀ x : ℝ, 0 ≤ x → 1 ≤ 1 + T ((x - 1) / (L - 1)) * (x - 1) := by
      intro x hx
      rcases le_total x 1 with h | h
      · rw [hw0 x h]; simp
      · linarith only [mul_nonneg (hT0 ((x - 1) / (L - 1))) (show (0 : ℝ) ≤ x - 1 by linarith)]
    refine ⟨fun x => x + T ((x + δ) / δ) * (1 - T ((x - 1) / (L - 1))) * (1 - x), by fun_prop,
      ?_, ?_, ?_, ?_⟩
    · intro x x' hxx'
      dsimp only
      rcases le_total x' 0 with h' | h'
      · rw [hlo x (by linarith), hlo x' h']
        have hm : T ((x + δ) / δ) ≤ T ((x' + δ) / δ) :=
          hTm (div_le_div_of_nonneg_right (by linarith) hδ0.le)
        linarith only [mul_nonneg (sub_nonneg.2 hxx') (sub_nonneg.2 (hT1 ((x' + δ) / δ))),
          mul_nonneg (sub_nonneg.2 hm) (show (0 : ℝ) ≤ 1 - x by linarith)]
      · rw [hhi x' h']
        rcases le_total x 0 with h | h
        · rw [hlo x h]
          have := hhi1 x' h'
          linarith only [this, mul_nonneg (sub_nonneg.2 (hT1 ((x + δ) / δ))) (show (0 : ℝ) ≤ 1 - x by linarith)]
        · rw [hhi x h]
          rcases le_total x 1 with h1 | h1
          · rw [hw0 x h1]; have := hhi1 x' h'; linarith
          · have hm : T ((x - 1) / (L - 1)) ≤ T ((x' - 1) / (L - 1)) :=
              hTm (div_le_div_of_nonneg_right (by linarith) (by linarith))
            linarith only [
              mul_le_mul hm (show x - 1 ≤ x' - 1 by linarith) (by linarith)
                (le_trans (hT0 _) hm)]
    · intro x hx
      dsimp only
      rw [hTz ((x + δ) / δ) (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)]; ring
    · intro x hx
      dsimp only
      rw [hTo ((x - 1) / (L - 1)) (by rw [le_div_iff₀ (by linarith)]; linarith)]; ring
    · dsimp only
      rw [hu1 0 le_rfl, hw0 0 (by norm_num)]; ring
  obtain ⟨χ, hχs, hχ0, hχ1, hχsupp, hχone, hχupd⟩ : ∃ χ : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ y, 0 ≤ χ y) ∧ (∀ y, χ y ≤ 1) ∧
      (∀ y, χ y ≠ 0 → y i₀ ^ 2 ≤ a ^ 2 ∧ ∀ i : Fin m, 2 ≤ (i : ℕ) → y i ^ 2 ≤ ε ^ 2) ∧
      (∀ y, y i₀ ^ 2 ≤ 1 → (∀ i : Fin m, 2 ≤ (i : ℕ) → y i = 0) → χ y = 1) ∧
      (∀ y r, χ (Function.update y i₁ r) = χ y) := by
    refine ⟨fun y => (1 - T ((y i₀ ^ 2 - 1) / (a ^ 2 - 1))) *
      ∏ i ∈ Finset.univ.filter (fun i : Fin m => 2 ≤ (i : ℕ)), (1 - T (y i ^ 2 / ε ^ 2)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ContDiff.mul (by fun_prop) (contDiff_prod fun i _ => by fun_prop)
    · intro y
      exact mul_nonneg (sub_nonneg.2 (hT1 _))
        (Finset.prod_nonneg fun i _ => sub_nonneg.2 (hT1 _))
    · intro y
      have hp0 := Finset.prod_nonneg (s := Finset.univ.filter (fun i : Fin m => 2 ≤ (i : ℕ)))
        fun i _ => sub_nonneg.2 (hT1 (y i ^ 2 / ε ^ 2))
      have hp1 := Finset.prod_le_one₀ (s := Finset.univ.filter (fun i : Fin m => 2 ≤ (i : ℕ)))
        (fun i _ => sub_nonneg.2 (hT1 (y i ^ 2 / ε ^ 2)))
        fun i _ => by linarith [hT0 (y i ^ 2 / ε ^ 2)]
      have hq0 := hT0 ((y i₀ ^ 2 - 1) / (a ^ 2 - 1))
      have hq1 := hT1 ((y i₀ ^ 2 - 1) / (a ^ 2 - 1))
      dsimp only
      linarith only [hp1, mul_le_mul_of_nonneg_right (show 1 - T ((y i₀ ^ 2 - 1) / (a ^ 2 - 1)) ≤ 1 by linarith) hp0]
    · intro y hy
      have hy' := mul_ne_zero_iff.1 hy
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        apply hy'.1
        rw [hTo _ (by rw [le_div_iff₀ (by nlinarith only [ha1])]; linarith)]; ring
      · intro i hi
        have := (Finset.prod_ne_zero_iff.1 hy'.2) i (by simp [hi])
        by_contra hlt
        push Not at hlt
        apply this
        rw [hTo _ (by rw [le_div_iff₀ (by positivity)]; linarith)]; ring
    · intro y hy hyi
      dsimp only
      rw [hTz _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith only [ha1])),
        Finset.prod_eq_one fun i hi => by
          rw [hyi i (Finset.mem_filter.1 hi).2]; simp [hTz 0 le_rfl]]
      ring
    · intro y r
      dsimp only
      rw [Function.update_of_ne h01]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi2 : 2 ≤ (i : ℕ) := (Finset.mem_filter.1 hi).2
      have hi' : i ≠ i₁ := by
        intro h; rw [h, hi₁] at hi2; omega
      rw [Function.update_of_ne hi']
  obtain ⟨Rf, hRs, hRpos, hRγ, hReq, hRupd⟩ : ∃ Rf : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ Rf ∧
      (∀ y, 0 < Rf y) ∧ (∀ y, Rf y ^ 2 ≤ γ) ∧
      (∀ y, y i₀ ^ 2 ≤ a ^ 2 → Rf y ^ 2 = γ - y i₀ ^ 2) ∧
      (∀ y r, Rf (Function.update y i₁ r) = Rf y) := by
    have hF : ∀ y : Fin m → ℝ,
        0 < γ - y i₀ ^ 2 * (1 - T ((y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2))) := by
      intro y
      have hden : 0 < a₂ ^ 2 - a ^ 2 := by nlinarith only [ha1, haa₂]
      by_cases hv : 1 ≤ (y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2)
      · rw [hTo _ hv]; nlinarith only [ha₂γ, sq_nonneg a₂]
      · push Not at hv
        rw [div_lt_one hden] at hv
        linarith only [hv, ha₂γ,
          mul_nonneg (sq_nonneg (y i₀)) (hT0 ((y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2)))]
    refine ⟨fun y => Real.sqrt (γ - y i₀ ^ 2 * (1 - T ((y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2)))),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact ContDiff.sqrt (by fun_prop) fun y => (hF y).ne'
    · intro y; exact Real.sqrt_pos.2 (hF y)
    · intro y
      dsimp only
      rw [Real.sq_sqrt (hF y).le]
      linarith only [mul_nonneg (sq_nonneg (y i₀)) (sub_nonneg.2 (hT1 ((y i₀ ^ 2 - a ^ 2) / (a₂ ^ 2 - a ^ 2))))]
    · intro y hy
      dsimp only
      rw [Real.sq_sqrt (hF y).le, hTz _ (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by nlinarith only [ha1, haa₂]))]
      ring
    · intro y r
      dsimp only
      rw [Function.update_of_ne h01]
  have hfix : ∀ k R r : ℝ, 0 < R → (r / R ≤ -δ ∨ L ≤ r / R) →
      (1 - k) * r + k * R * S (r / R) = r := by
    intro k R r hR hr
    have : S (r / R) = r / R := hr.elim (hSlo _) (hShi _)
    rw [this]; field_simp; ring
  have fib : ∀ k R : ℝ, 0 ≤ k → k ≤ c → 0 < R →
      StrictMono (fun r => (1 - k) * r + k * R * S (r / R)) ∧
      Function.Surjective (fun r => (1 - k) * r + k * R * S (r / R)) ∧
      ∀ r d, HasDerivAt (fun r => (1 - k) * r + k * R * S (r / R)) d r → 0 < d := by
    intro k R hk0 hkc hR
    have hmono : Monotone (fun r => k * R * S (r / R)) := by
      intro r r' hrr'
      exact mul_le_mul_of_nonneg_left (hSm (div_le_div_of_nonneg_right hrr' hR.le))
        (mul_nonneg hk0 hR.le)
    refine ⟨?_, ?_, ?_⟩
    · intro r r' hrr'
      have h1 := hmono hrr'.le
      dsimp only at h1 ⊢
      have : (1 - k) * r < (1 - k) * r' := mul_lt_mul_of_pos_left hrr' (by linarith)
      linarith
    · intro z
      by_cases hz : z / R ≤ -δ ∨ L ≤ z / R
      · exact ⟨z, hfix k R z hR hz⟩
      · push Not at hz
        have hcont : Continuous (fun r => (1 - k) * r + k * R * S (r / R)) := by
          have := hSs.continuous; fun_prop
        have hab : -δ * R ≤ L * R := by nlinarith only [hδ0, hL1, hR]
        have hlo : -δ * R / R = -δ := by field_simp
        have hhi : L * R / R = L := by field_simp
        obtain ⟨r, -, hr⟩ := intermediate_value_Icc hab hcont.continuousOn
          (show z ∈ Set.Icc _ _ from ⟨by
            rw [hfix k R _ hR (Or.inl hlo.le)]
            have := (lt_div_iff₀ hR).1 hz.1; linarith, by
            rw [hfix k R _ hR (Or.inr hhi.ge)]
            have := (div_lt_iff₀ hR).1 hz.2; linarith⟩)
        exact ⟨r, hr⟩
    · intro r d hd
      have hd' : HasDerivAt (fun r => k * R * S (r / R)) (d - (1 - k)) r := by
        have := hd.sub ((hasDerivAt_id r).const_mul (1 - k))
        convert this using 1
        · funext x; simp
        · simp
      have := hmono.deriv_nonneg (x := r)
      rw [hd'.deriv] at this
      linarith
  have hκ0 : ∀ t y, 0 ≤ T t * c * χ y := fun t y =>
    mul_nonneg (mul_nonneg (hT0 t) hc0'.le) (hχ0 y)
  have hκc : ∀ t y, T t * c * χ y ≤ c := fun t y => by
    have h1 : T t * χ y ≤ 1 := by
      calc T t * χ y ≤ 1 * χ y := mul_le_mul_of_nonneg_right (hT1 t) (hχ0 y)
        _ ≤ 1 := by linarith [hχ1 y]
    calc T t * c * χ y = c * (T t * χ y) := by ring
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left h1 hc0'.le
      _ = c := mul_one c
  obtain ⟨Hs, hHs⟩ : ∃ Hs : ℝ → (Fin m → ℝ) → (Fin m → ℝ), ∀ t y i, Hs t y i =
      if i = i₁ then (1 - T t * c * χ y) * y i₁ + T t * c * χ y * Rf y * S (y i₁ / Rf y)
      else y i := ⟨_, fun _ _ _ => rfl⟩
  have hsmooth : ContDiff ℝ ∞ (fun p : ℝ × (Fin m → ℝ) => Hs p.1 p.2) := by
    have heq : (fun p : ℝ × (Fin m → ℝ) => Hs p.1 p.2) = fun p i => if i = i₁ then
        (1 - T p.1 * c * χ p.2) * p.2 i₁ + T p.1 * c * χ p.2 * Rf p.2 * S (p.2 i₁ / Rf p.2)
        else p.2 i := by
      funext p i; exact hHs _ _ _
    rw [heq]
    refine contDiff_pi.2 fun i => ?_
    by_cases hi : i = i₁
    · simp only [hi, ite_true]
      fun_prop (disch := exact fun _ => (hRpos _).ne')
    · simp only [hi, ite_false]
      fun_prop
  have hline : ∀ t y r, Hs t (Function.update y i₁ r) i₁ =
      (1 - T t * c * χ y) * r + T t * c * χ y * Rf y * S (r / Rf y) := by
    intro t y r
    rw [hHs, ite_eq_left rfl, hχupd, hRupd, Function.update_self]
  have hoff : ∀ t y i, i ≠ i₁ → Hs t y i = y i := fun t y i hi => by rw [hHs, ite_eq_right hi]
  set K : Set (Fin m → ℝ) := {y | y i₀ ^ 2 ≤ a ^ 2 ∧ (∀ i : Fin m, 2 ≤ (i : ℕ) → y i ^ 2 ≤ ε ^ 2) ∧
    -δ * Rf y ≤ y i₁ ∧ y i₁ ≤ L * Rf y} with hK
  have hKy1 : ∀ y ∈ K, y i₁ ^ 2 ≤ L ^ 2 * γ := by
    rintro y ⟨-, -, h1, h2⟩
    have hR := hRpos y
    have hRg := hRγ y
    have h3 : -(L * Rf y) ≤ y i₁ := by
      linarith [mul_le_mul_of_nonneg_right (show δ ≤ L by linarith) hR.le]
    have : y i₁ ^ 2 ≤ (L * Rf y) ^ 2 := sq_le_sq' h3 h2
    have h4 : (L * Rf y) ^ 2 = L ^ 2 * Rf y ^ 2 := by ring
    have h5 : L ^ 2 * Rf y ^ 2 ≤ L ^ 2 * γ := mul_le_mul_of_nonneg_left hRg (sq_nonneg L)
    linarith
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hRc := hRs.continuous
      simp only [hK, Set.ofPred_and, Set.ofPred_forall]
      refine IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
        (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) (by fun_prop))
          (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
            (isClosed_le (by fun_prop) (by fun_prop))))
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨a + 1 + η + ε, fun y hy => ?_⟩
      have hM : 0 ≤ a + 1 + η + ε := by linarith
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hM]
      have hy1 := hKy1 y hy
      obtain ⟨hK0, hK2, -, -⟩ := hy
      intro i
      rw [Real.norm_eq_abs]
      refine abs_le_of_sq_le_sq ?_ hM
      by_cases h0 : i = i₀
      · rw [h0]
        have : a ^ 2 ≤ (a + 1 + η + ε) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith only [this, hK0]
      by_cases h1 : i = i₁
      · rw [h1]
        have : (1 + η) ^ 2 ≤ (a + 1 + η + ε) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith only [this, hy1, hLγ]
      · have := hK2 i (hge2 i h0 h1)
        have h2 : ε ^ 2 ≤ (a + 1 + η + ε) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        linarith only [this, h2]
  have hKdom : K ⊆ whitneyDom m η := by
    intro y hy
    have hR := hRpos y
    have hRe := hReq y hy.1
    have hy1 := hKy1 y hy
    refine ⟨?_, ?_, ?_⟩
    · rw [hc0, hc1]
      have h3 : -(L * Rf y) ≤ y i₁ := by
        linarith only [hy.2.2.1, mul_le_mul_of_nonneg_right (show δ ≤ L by linarith) hR.le]
      have : y i₁ ^ 2 ≤ (L * Rf y) ^ 2 := sq_le_sq' h3 hy.2.2.2
      have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL1]
      have hLR : (L * Rf y) ^ 2 = L ^ 2 * γ - L ^ 2 * y i₀ ^ 2 := by rw [mul_pow, hRe]; ring
      have h4 := mul_le_mul_of_nonneg_right hL2 (sq_nonneg (y i₀))
      linarith only [this, hLR, h4, hLγ]
    · rw [hc1]
      have hRg := hRγ y
      have : δ * Rf y < η := by
        by_contra hh
        push Not at hh
        have h5 : δ ^ 2 * Rf y ^ 2 ≤ δ ^ 2 * γ := mul_le_mul_of_nonneg_left hRg (sq_nonneg δ)
        have h6 := mul_le_mul hh hh hη.le (by positivity)
        have h7 : δ * Rf y * (δ * Rf y) = δ ^ 2 * Rf y ^ 2 := by ring
        linarith only [h5, h6, h7, hδγ]
      linarith [hy.2.2.1]
    · intro j hj
      unfold coordN
      split_ifs with hjm
      · have := hy.2.1 ⟨j, hjm⟩ hj
        exact abs_lt_of_sq_lt_sq (lt_of_le_of_lt this (pow_lt_pow_left₀ hεη hε0.le two_ne_zero)) hη.le
      · simpa using hη
  refine ⟨K, hKc, hKdom, Hs, hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_⟩
    · intro y y' h
      have hi : ∀ i, i ≠ i₁ → y i = y' i := fun i hi => by
        have := congrFun h i; rwa [hoff t y i hi, hoff t y' i hi] at this
      have hy' : y' = Function.update y i₁ (y' i₁) := by
        funext i
        by_cases hii : i = i₁
        · rw [hii]; simp
        · rw [Function.update_of_ne hii, hi i hii]
      have h1 := congrFun h i₁
      rw [hy', hline, ← Function.update_eq_self i₁ y, hline, Function.update_eq_self] at h1
      have := (fib (T t * c * χ y) (Rf y) (hκ0 t y) (hκc t y) (hRpos y)).1.injective h1
      rw [hy', ← this, Function.update_eq_self]
    · intro z
      obtain ⟨r, hr⟩ := (fib (T t * c * χ z) (Rf z) (hκ0 t z) (hκc t z) (hRpos z)).2.1 (z i₁)
      refine ⟨Function.update z i₁ r, funext fun i => ?_⟩
      by_cases hii : i = i₁
      · rw [hii, hline]; exact hr
      · rw [hoff t _ i hii, Function.update_of_ne hii]
  · intro t y
    have hsm_t : ContDiff ℝ ∞ (Hs t) := hsmooth.comp (contDiff_const.prodMk contDiff_id)
    have hD : HasFDerivAt (Hs t) (fderiv ℝ (Hs t) y) y :=
      ((hsm_t.differentiable (by simp)) y).hasFDerivAt
    set D := fderiv ℝ (Hs t) y with hDdef
    have hcomp : ∀ i, i ≠ i₁ → ∀ v, D v i = v i := by
      intro i hi v
      have h1 := (hasFDerivAt_pi'.1 hD) i
      have heq : (fun x => Hs t x i) = fun x => x i := funext fun x => hoff t x i hi
      rw [heq] at h1
      have := h1.unique (hasFDerivAt_apply i y)
      exact congrArg (fun φ : (Fin m → ℝ) →L[ℝ] ℝ => φ v) this
    have hD' : HasFDerivAt (Hs t) D (Function.update y i₁ (y i₁)) := by
      rwa [Function.update_eq_self]
    have hl := hD'.comp_hasDerivAt (y i₁) (hasDerivAt_update y i₁ (y i₁))
    have hl1 := (hasDerivAt_pi.1 hl) i₁
    have heq : (fun r => (Hs t ∘ Function.update y i₁) r i₁) =
        fun r => (1 - T t * c * χ y) * r + T t * c * χ y * Rf y * S (r / Rf y) :=
      funext fun r => hline t y r
    rw [heq] at hl1
    have hpos := (fib (T t * c * χ y) (Rf y) (hκ0 t y) (hκc t y) (hRpos y)).2.2 _ _ hl1
    have hinj : Function.Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      have hvi : ∀ i, i ≠ i₁ → v i = 0 := fun i hi => by
        rw [← hcomp i hi v, hv]; rfl
      have hvd : v = v i₁ • Pi.single i₁ 1 := by
        funext i
        by_cases hii : i = i₁
        · rw [hii]; simp
        · rw [hvi i hii]; simp [hii]
      have h2 : D v i₁ = v i₁ * D (Pi.single i₁ 1) i₁ := by
        conv_lhs => rw [hvd]
        simp
      rw [hv] at h2
      have h3 : v i₁ = 0 := by
        rcases mul_eq_zero.1 h2.symm with h | h
        · exact h
        · exact absurd h hpos.ne'
      rw [hvd, h3, zero_smul]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (D : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)))).1 hinj⟩
  · intro t y hy
    by_contra hne
    apply hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hii : i = i₁ := by
      by_contra hii; exact hi (hoff t y i hii)
    rw [hii, hHs, ite_eq_left rfl] at hi
    have hχne : χ y ≠ 0 := by
      intro h0; apply hi; rw [h0]; ring
    have hS : ¬ (y i₁ / Rf y ≤ -δ ∨ L ≤ y i₁ / Rf y) := fun hh => hi (hfix _ _ _ (hRpos y) hh)
    push Not at hS
    obtain ⟨h1, h2⟩ := hχsupp y hχne
    exact ⟨h1, h2, ((lt_div_iff₀ (hRpos y)).1 hS.1).le, ((div_lt_iff₀ (hRpos y)).1 hS.2).le⟩
  · intro t ht y
    funext i
    by_cases hii : i = i₁
    · rw [hii, hHs, ite_eq_left rfl, hTz t ht]; ring
    · exact hoff t y i hii
  · intro t ht y
    funext i
    rw [hHs, hHs, hTo t ht, hTo 1 le_rfl]
  · intro y hA _ hB
    obtain ⟨hA1, hA2⟩ := hA
    obtain ⟨hB1, hB2⟩ := hB
    have hy1 : y i₁ = 0 := by rw [← hc1 y]; exact hA1
    have hyi : ∀ i : Fin m, 2 ≤ (i : ℕ) → y i = 0 := by
      intro i hi
      have hne : i ≠ i₁ := by
        intro h; rw [h, hi₁] at hi; omega
      by_cases hir : (i : ℕ) ≤ r
      · have := hB2 i hi hir
        simp only [coordN, dite_eq_left i.isLt, Fin.eta] at this
        rwa [hoff 1 y i hne] at this
      · have := hA2 i (by omega)
        simpa [coordN, dite_eq_left i.isLt] using this
    rw [hc0, hc1, hoff 1 y i₀ h01, hHs, ite_eq_left rfl, hy1, hTo 1 le_rfl, zero_div, hS0] at hB1
    by_cases hy0 : y i₀ ^ 2 ≤ 1
    · rw [hχone y hy0 hyi] at hB1
      have hRe := hReq y (by nlinarith only [hy0, ha1])
      have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hc0', hc1']
      have hcR : (c * Rf y) ^ 2 = c ^ 2 * γ - c ^ 2 * y i₀ ^ 2 := by rw [mul_pow, hRe]; ring
      have h8 := mul_nonneg (sub_nonneg.2 hc2) (sq_nonneg (y i₀))
      have h9 : (1 - 1 * c * 1) * 0 + 1 * c * 1 * Rf y * 1 = c * Rf y := by ring
      rw [h9] at hB1
      linarith only [hB1, hcR, h8, hcγ]
    · push Not at hy0
      have h9 : (1 - 1 * c * χ y) * 0 + 1 * c * χ y * Rf y * 1 = c * χ y * Rf y := by ring
      rw [h9] at hB1
      linarith only [hB1, hy0, sq_nonneg (c * χ y * Rf y)]

end DifferentialGeometry.Topology
end
