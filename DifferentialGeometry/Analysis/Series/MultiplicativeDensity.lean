module

public import Mathlib.Data.Nat.Find
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped Topology

namespace DifferentialGeometry.Analysis

def RadialLevelDensity (rho : ℕ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → e < 1 / 10 → ∀ᶠ i in Filter.atTop, ∃ j : ℕ,
    (1 + e / 2) * rho i ≤ rho j ∧ rho j < (1 + e) * rho i

theorem radialLevelDensity_of_ratio_tendsto_one {rho : ℕ → ℝ} (hpos : ∀ i, 0 < rho i)
    (hanti : Antitone rho) (hzero : Filter.Tendsto rho Filter.atTop (nhds 0))
    (hratio : Filter.Tendsto (fun j : ℕ => rho j / rho (j + 1)) Filter.atTop (nhds 1)) :
    RadialLevelDensity rho := by
  intro e he _
  classical
  have hstep : (1 : ℝ) < 1 + e / (2 + e) := by
    have : 0 < e / (2 + e) := by positivity
    linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℕ,
      ∀ j : ℕ, J ≤ j → rho j / rho (j + 1) < 1 + e / (2 + e) := by
    simpa only [Filter.eventually_atTop] using hratio.eventually (eventually_lt_nhds hstep)
  have hJpos : 0 < rho J := hpos J
  have hbnd : 0 < rho J / (1 + e / 2) := div_pos hJpos (by linarith)
  filter_upwards [hzero.eventually (eventually_lt_nhds hbnd)] with i hi
  have hclo : 0 < (1 + e / 2) * rho i := mul_pos (by linarith) (hpos i)
  have hex : ∃ j : ℕ, rho j < (1 + e / 2) * rho i :=
    (hzero.eventually (eventually_lt_nhds hclo)).exists
  set k := Nat.find hex with hk
  have hspec : rho k < (1 + e / 2) * rho i := Nat.find_spec hex
  have hmin : ∀ j : ℕ, j < k → (1 + e / 2) * rho i ≤ rho j :=
    fun j hj => not_lt.mp (Nat.find_min hex (by rwa [hk] at hj))
  have hlt : (1 + e / 2) * rho i < rho J := by
    have h := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + e / 2)).mp hi
    rwa [mul_comm] at h
  have hJk : J < k := by
    by_contra hcon
    have hle : rho J ≤ rho k := hanti (not_lt.mp hcon)
    linarith
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le J) hJk
  refine ⟨k - 1, hmin (k - 1) (Nat.sub_one_lt hkpos.ne'), ?_⟩
  have hJn : J ≤ k - 1 := Nat.le_sub_one_of_lt hJk
  have hratio := hJ (k - 1) hJn
  rw [Nat.sub_add_cancel hkpos] at hratio
  have hprod : rho (k - 1) < (1 + e / (2 + e)) * rho k :=
    (div_lt_iff₀ (hpos k)).mp hratio
  have hmono : (1 + e / (2 + e)) * rho k < (1 + e / (2 + e)) * ((1 + e / 2) * rho i) :=
    mul_lt_mul_of_pos_left hspec (by linarith)
  have hcombine : (1 + e / (2 + e)) * (1 + e / 2) = 1 + e := by
    field_simp
    ring
  calc rho (k - 1) < (1 + e / (2 + e)) * rho k := hprod
    _ < (1 + e / (2 + e)) * ((1 + e / 2) * rho i) := hmono
    _ = ((1 + e / (2 + e)) * (1 + e / 2)) * rho i := by ring
    _ = (1 + e) * rho i := by rw [hcombine]

end DifferentialGeometry.Analysis
