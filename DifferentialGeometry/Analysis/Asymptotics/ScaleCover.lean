module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

def ScaleWindowCover (rho : ℕ → ℝ) (e : ℝ) : Prop :=
  ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
    ∃ j : ℕ, a ≤ rho j ∧ rho j < (1 + e) * a

theorem not_scaleWindowCover_geometric
    {c e : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (he : 0 < e)
    (hsep : 1 + e < 1 / c) :
    ¬ ScaleWindowCover (fun j : ℕ => c ^ j) e := by
  rintro ⟨a₀, ha₀, hcov⟩
  have he1 : 0 < 1 + e := add_pos_of_pos_of_nonneg zero_lt_one he.le
  have hlim : Tendsto (fun k : ℕ => c ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0.le hc1
  have hev : ∀ᶠ k : ℕ in atTop, c ^ k < (1 + e) * a₀ :=
    hlim.eventually (eventually_lt_nhds (mul_pos he1 ha₀))
  obtain ⟨k, hk⟩ := hev.exists
  set a : ℝ := c ^ k / (1 + e) with hadef
  have ha_pos : 0 < a := by
    rw [hadef]
    exact div_pos (pow_pos hc0 k) he1
  have ha_lt : a < a₀ := by
    rw [hadef, div_lt_iff₀ he1]
    exact lt_of_lt_of_eq hk (mul_comm (1 + e) a₀)
  obtain ⟨j, hlo, hhi⟩ := hcov a ha_pos ha_lt
  have hstep : c * (1 + e) < 1 := by
    have h := (lt_div_iff₀ hc0).mp hsep
    nlinarith
  have hjk : j ≤ k := by
    by_contra hcon
    have hkj : k + 1 ≤ j := Nat.succ_le_of_lt (Nat.lt_of_not_ge hcon)
    have hmono : c ^ j ≤ c ^ (k + 1) :=
      pow_le_pow_of_le_one hc0.le hc1.le hkj
    have hlt : c ^ (k + 1) < a := by
      rw [hadef, lt_div_iff₀ he1, pow_succ]
      have hp : 0 < c ^ k := pow_pos hc0 k
      have hm := mul_lt_mul_of_pos_left hstep hp
      nlinarith
    exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hlt hlo) hmono) (lt_irrefl _)
  have hle : c ^ k ≤ c ^ j :=
    pow_le_pow_of_le_one hc0.le hc1.le hjk
  have hcontr : c ^ j < c ^ k := by
    have h := hhi
    rw [hadef] at h
    rwa [mul_div_cancel₀ _ he1.ne'] at h
  exact absurd (lt_of_le_of_lt hle hcontr) (lt_irrefl _)


theorem scaleWindowCover_mono {rho : ℕ → ℝ} {e e' : ℝ} (hee : e ≤ e')
    (h : ScaleWindowCover rho e) : ScaleWindowCover rho e' := by
  obtain ⟨a₀, ha₀, hcov⟩ := h
  refine ⟨a₀, ha₀, fun a ha ha' => ?_⟩
  obtain ⟨j, hlo, hhi⟩ := hcov a ha ha'
  exact ⟨j, hlo, lt_of_lt_of_le hhi (mul_le_mul_of_nonneg_right (by simpa only [add_comm] using add_le_add_left hee 1) ha.le)⟩

theorem not_scaleWindowCover_one_div_eight {e : ℝ} (he : 0 < e) (he8 : 1 + e < 8) :
    ¬ ScaleWindowCover (fun j : ℕ => (1 / 8 : ℝ) ^ j) e := by
  exact not_scaleWindowCover_geometric
    (c := (1 / 8 : ℝ)) (e := e) (by norm_num) (by norm_num) he (by simpa using he8)

end DifferentialGeometry.Analysis
