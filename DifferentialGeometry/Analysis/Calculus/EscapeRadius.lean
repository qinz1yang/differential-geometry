module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

universe u

theorem abs_sub_lt_div_of_escape_radius_bounds {R d : ℝ} {k : ℕ} (hR : 0 < R)
    (hlo : R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤ d)
    (hhi : d < R * (((k : ℝ) + 2) / ((k : ℝ) + 1))) :
    |d - R| < R / ((k : ℝ) + 1) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hkey1 : R - R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) = R / ((k : ℝ) + 2) := by
    field_simp [hk2]
    ring
  have hkey2 : R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) - R = R / ((k : ℝ) + 1) := by
    field_simp
    ring
  have h1 : R - d ≤ R / ((k : ℝ) + 2) := by linarith
  have h2 : d - R < R / ((k : ℝ) + 1) := by linarith
  have h3 : R / ((k : ℝ) + 2) < R / ((k : ℝ) + 1) :=
    div_lt_div_of_pos_left hR (by positivity) (by linarith)
  rw [abs_lt]
  constructor <;> linarith

theorem exists_subsequence_tendsto_distance_curvature_atTop {M : ℕ → Type u}
    (distance curvature : ∀ i : ℕ, M i → ℝ) {R : ℝ} (hR : 0 < R)
    (hinner : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ, ∀ i : ℕ, ∀ y : M i,
      distance i y < r → curvature i y ≤ C)
    (houter : ∀ r : ℝ, R < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : M i,
      distance i y < r ∧ C < curvature i y)
    (hprefix : ∀ N : ℕ, ∃ C : ℝ, ∀ i : ℕ, i < N → ∀ y : M i,
      curvature i y ≤ C) :
    ∃ (subseq : ℕ → ℕ), StrictMono subseq ∧ ∃ points : ∀ k : ℕ, M (subseq k),
      Tendsto (fun k : ℕ => distance (subseq k) (points k))
        atTop (nhds R) ∧
      Tendsto (fun k : ℕ => curvature (subseq k) (points k))
        atTop atTop := by
  have hRin_pos : ∀ k : ℕ, 0 < R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
    intro k
    have hk : 0 < ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
    positivity
  have hRin_lt : ∀ k : ℕ, R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) < R := by
    intro k
    have hk : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith
  have hRout_gt : ∀ k : ℕ, R < R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
    intro k
    have hk : 1 < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    nlinarith
  have hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ i : ℕ, ∀ y : M i,
      distance i y <
        R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) →
      curvature i y ≤ C :=
    fun k => hinner _ (hRin_pos k) (hRin_lt k)
  let Cb : ℕ → ℝ := fun k => Classical.choose (hbound k)
  have hCb : ∀ (k : ℕ) (i : ℕ) (y : M i),
      distance i y <
        R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) →
      curvature i y ≤ Cb k :=
    fun k => Classical.choose_spec (hbound k)
  let T : ℕ → ℝ := fun k => max ((k : ℝ) + 1) (Cb k)
  have hgood : ∀ k N : ℕ, ∃ i : ℕ, N ≤ i ∧ ∃ y : M i,
      R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          distance i y ∧
      distance i y <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ∧
      (k : ℝ) < curvature i y := by
    intro k N
    by_contra hcon
    have hcon' : ∀ i : ℕ, N ≤ i → ∀ y : M i,
        distance i y <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) →
        curvature i y ≤ T k := by
      intro i hi y hy
      by_cases hlo : R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          distance i y
      · by_contra hge
        have hgt : (k : ℝ) < curvature i y := by
          have hk : (k : ℝ) ≤ T k :=
            le_trans (by linarith) (le_max_left ((k : ℝ) + 1) (Cb k))
          linarith [lt_of_not_ge hge]
        exact hcon ⟨i, hi, ⟨y, hlo, hy, hgt⟩⟩
      · have hlt : distance i y <
            R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) := lt_of_not_ge hlo
        exact le_trans (hCb k i y hlt) (le_max_right ((k : ℝ) + 1) (Cb k))
    obtain ⟨B, hB⟩ := hprefix N
    have hbdd : ∀ (i : ℕ) (y : M i),
        distance i y <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) →
        curvature i y ≤ max B (T k) := by
      intro i y hy
      by_cases hi : i < N
      · exact le_trans (hB i hi y) (le_max_left B (T k))
      · exact le_trans (hcon' i (le_of_not_gt hi) y hy) (le_max_right B (T k))
    obtain ⟨i, y, hy, hcy⟩ :=
      houter (R * (((k : ℝ) + 2) / ((k : ℝ) + 1))) (hRout_gt k) (max B (T k))
    exact absurd (hbdd i y hy) (not_le.mpr hcy)
  let base : ℕ := Classical.choose (hgood 0 0)
  let step : ℕ → ℕ → ℕ := fun k prev => Classical.choose (hgood (k + 1) (prev + 1))
  let I : ℕ → ℕ := fun k => Nat.rec base step k
  have hI_lt : ∀ k : ℕ, I k < I (k + 1) := by
    intro k
    have h := (Classical.choose_spec (hgood (k + 1) (I k + 1))).1
    exact Nat.lt_of_succ_le h
  have hpoint : ∀ k : ℕ, ∃ y : M (I k),
      R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          distance (I k) y ∧
      distance (I k) y <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ∧
      (k : ℝ) < curvature (I k) y := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hgood 0 0)).2
    | succ k => exact (Classical.choose_spec (hgood (k + 1) (I k + 1))).2
  let pts : ∀ k : ℕ, M (I k) := fun k => Classical.choose (hpoint k)
  have hpts : ∀ k : ℕ,
      R * (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          distance (I k) (pts k) ∧
      distance (I k) (pts k) <
          R * (((k : ℝ) + 2) / ((k : ℝ) + 1)) ∧
      (k : ℝ) < curvature (I k) (pts k) :=
    fun k => Classical.choose_spec (hpoint k)
  have hpts_abs : ∀ k : ℕ,
      |distance (I k) (pts k) - R| <
        R / ((k : ℝ) + 1) :=
    fun k => abs_sub_lt_div_of_escape_radius_bounds hR (hpts k).1 (hpts k).2.1
  have hlim : Tendsto (fun k : ℕ => R / ((k : ℝ) + 1)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv, one_div, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  have habs : Tendsto (fun k : ℕ =>
      |distance (I k) (pts k) - R|)
      atTop (nhds 0) :=
    squeeze_zero (fun k => abs_nonneg _) (fun k => (hpts_abs k).le) hlim
  refine ⟨I, strictMono_nat_of_lt_succ hI_lt, pts, ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr (fun eps heps => ?_)
    filter_upwards [habs.eventually (eventually_lt_nhds heps)] with k hk
    rwa [Real.dist_eq]
  · refine tendsto_atTop_atTop.mpr (fun b => ⟨Nat.ceil b, fun k hk => ?_⟩)
    exact le_trans (Nat.le_ceil b) (le_trans (by exact_mod_cast hk) (le_of_lt (hpts k).2.2))

private theorem nonneg_of_unbounded_beyond {M : ℕ → Type u}
    (distance curvature : ∀ i, M i → ℝ) (hdist_nonneg : ∀ i y, 0 ≤ distance i y)
    {radius : ℝ}
    (h : ∀ r : ℝ, radius < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : M i,
      distance i y < r ∧ C < curvature i y) : 0 ≤ radius := by
  by_contra hcon
  have hlt : radius < 0 := lt_of_not_ge hcon
  obtain ⟨i, y, hy, _⟩ := h (radius / 2) (by linarith) 0
  have h0 : 0 ≤ distance i y := hdist_nonneg i y
  linarith

theorem exists_escapeRadius_of_unbounded_at_distance
    {M : ℕ → Type u} (distance curvature : ∀ i, M i → ℝ)
    (hdist_nonneg : ∀ i y, 0 ≤ distance i y) {rho : ℝ}
    (hnot : ∀ C : ℝ, ∃ i : ℕ, ∃ y : M i, distance i y ≤ rho ∧ C < curvature i y) :
    ∃ R : ℝ, 0 ≤ R ∧
      (∀ r, 0 < r → r < R → ∃ C, ∀ i y, distance i y < r → curvature i y ≤ C) ∧
      (∀ r, R < r → ∀ C, ∃ i y, distance i y < r ∧ C < curvature i y) := by
  classical
  let S : Set ℝ := {r : ℝ | ∃ C : ℝ, ∀ i : ℕ, ∀ y : M i,
    distance i y < r → curvature i y ≤ C}
  have hS0 : (0 : ℝ) ∈ S := by
    refine ⟨0, fun i y hy => ?_⟩
    have h0 : 0 ≤ distance i y := hdist_nonneg i y
    linarith
  have hSne : S.Nonempty := ⟨0, hS0⟩
  have hSbdd : BddAbove S := by
    refine ⟨rho, fun r hr => le_of_not_gt fun hlt => ?_⟩
    obtain ⟨C, hC⟩ := hr
    obtain ⟨i, y, hd, hcs⟩ := hnot C
    exact absurd (hC i y (lt_of_le_of_lt hd hlt)) (not_le.mpr hcs)
  let R : ℝ := sSup S
  have hinner : ∀ r, 0 < r → r < R → ∃ C, ∀ i y, distance i y < r → curvature i y ≤ C := by
    intro r _ hlt
    obtain ⟨s, hs, hrs⟩ := (lt_csSup_iff hSbdd hSne).mp hlt
    obtain ⟨C, hC⟩ := hs
    exact ⟨C, fun i y hy => hC i y (lt_trans hy hrs)⟩
  have houter : ∀ r, R < r → ∀ C, ∃ i y, distance i y < r ∧ C < curvature i y := by
    intro r hlt C
    by_contra hcon
    have hmem : r ∈ S := by
      refine ⟨C, fun i y hy => ?_⟩
      by_contra hgt
      exact hcon ⟨i, y, hy, lt_of_not_ge hgt⟩
    exact absurd (le_csSup hSbdd hmem) (not_le.mpr hlt)
  exact ⟨R, nonneg_of_unbounded_beyond distance curvature hdist_nonneg houter,
    hinner, houter⟩

theorem exists_subsequence_escape_points {M : ℕ → Type u}
    (distance curvature : ∀ i : ℕ, M i → ℝ) {R : ℝ} (hR : 0 < R)
    (hinner : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ, ∀ i : ℕ, ∀ y : M i,
      distance i y < r → curvature i y ≤ C)
    (houter : ∀ r : ℝ, R < r → ∀ C : ℝ, ∃ i : ℕ, ∃ y : M i,
      distance i y < r ∧ C < curvature i y)
    (hprefix : ∀ N : ℕ, ∃ C : ℝ, ∀ i : ℕ, i < N → ∀ y : M i,
      curvature i y ≤ C) :
    ∃ (subseq : ℕ → ℕ), StrictMono subseq ∧ ∃ points : ∀ k : ℕ, M (subseq k),
      Tendsto (fun k : ℕ => distance (subseq k) (points k))
        atTop (nhds R) ∧
      Tendsto (fun k : ℕ => curvature (subseq k) (points k))
        atTop atTop :=
  exists_subsequence_tendsto_distance_curvature_atTop distance curvature hR hinner houter hprefix

end DifferentialGeometry.Analysis
