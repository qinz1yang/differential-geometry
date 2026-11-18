module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded
public import DifferentialGeometry.Geometry.Metric.FlatTorus.RiemannianMetric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped BigOperators ENNReal

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [local instance] torusMetricSpace

variable {ι : Type*} [Fintype ι]

theorem norm_le_sum_of_abs_coord_le {x : EuclideanSpace ℝ ι} {L : ι → ℝ}
    (hL : ∀ i, 0 ≤ L i) (hx : ∀ i, |x i| ≤ L i) :
    ‖x‖ ≤ ∑ i, L i := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ => hL i, ?_⟩
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, L i ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ ≤ (∑ i, L i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hL i

theorem diam_le_sum_periods {X : Type*} [MetricSpace X] {L : ι → ℝ}
    (hL : ∀ i, 0 < L i) (π : EuclideanSpace ℝ ι → X)
    (hπ1 : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (hbox : ∀ x, ∃ y, ‖y‖ ≤ ∑ i, L i ∧ π y = x) :
    Metric.diam (univ : Set X) ≤ 2 * ∑ i, L i := by
  have hLsum : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ => (hL i).le
  refine Metric.diam_le_of_forall_dist_le (by linarith) fun x _ y _ => ?_
  obtain ⟨x', hx', hx'x⟩ := hbox x
  obtain ⟨y', hy', hy'y⟩ := hbox y
  rw [← hx'x, ← hy'y]
  refine (hπ1 x' y').trans ?_
  rw [dist_eq_norm]
  calc ‖x' - y'‖ ≤ ‖x'‖ + ‖y'‖ := norm_sub_le _ _
    _ ≤ ∑ i, L i + ∑ i, L i := add_le_add hx' hy'
    _ = 2 * ∑ i, L i := by ring

theorem torDiam_le (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    Metric.diam (univ : Set (DifferentialGeometry.FlatTorus.Tor Λ)) ≤ 2 * (Λ.L 0 + Λ.L 1 + Λ.L 2) := by
  have h := DifferentialGeometry.FlatTorus.diam_le_sum_periods
    (ι := Fin 3) (X := DifferentialGeometry.FlatTorus.Tor Λ) (L := Λ.L) Λ.pos (DifferentialGeometry.FlatTorus.torPi Λ)
    (fun x y => DifferentialGeometry.FlatTorus.dist_le_of_edist_le Λ _ _ ‖x - y‖ (norm_nonneg _)
      (DifferentialGeometry.FlatTorus.edist_torPi_le Λ x y))
    (fun x => by
      obtain ⟨a, rfl⟩ := DifferentialGeometry.FlatTorus.torPi_surjective Λ x
      obtain ⟨y, hy, hya⟩ := DifferentialGeometry.FlatTorus.exists_mem_closedBall_torPi_eq Λ a
      exact ⟨y, by simpa [mem_closedBall, Fin.sum_univ_three] using hy, hya⟩)
  simpa [Fin.sum_univ_three] using h


theorem latticeVec_norm_ge (Λ : LatticePeriods) {f : ℝ} (hf0 : 0 < f)
    (hf : ∀ i, f ≤ Λ.L i) (n : TorusGroup Λ) (hn : n ≠ 1) :
    f ≤ ‖LatticePeriods.latticeVec Λ n‖ := by
  by_contra hlt0
  have hlt := not_le.mp hlt0
  apply hn
  apply LatticePeriods.latticeVec_injective Λ
  rw [LatticePeriods.latticeVec_one]
  ext i
  have h1 := abs_toInts_mul_le_norm Λ n i
  by_contra hne
  have hz : (n.toInts i : ℤ) ≠ 0 := by
    intro h0
    apply hne
    simp [LatticePeriods.latticeVec_apply, h0]
  have h2 : (1 : ℝ) ≤ |((n.toInts i : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  have h3 := hf i
  nlinarith [Λ.pos i]

theorem dist_torPi_eq (Λ : LatticePeriods) {f : ℝ} (hf0 : 0 < f) (hf : ∀ i, f ≤ Λ.L i)
    {y y' : E3} (h : ‖y - y'‖ < f / 2) :
    dist (torPi Λ y) (torPi Λ y') = ‖y - y'‖ := by
  refine le_antisymm (dist_le_of_edist_le Λ _ _ _ (norm_nonneg _)
    (edist_torPi_le Λ y y')) ?_
  refine le_dist_of_ofReal_le Λ _ _ _ (le_edist_torPi Λ y y' _ fun n => ?_)
  by_cases h1 : n = 1
  · subst h1
    rw [LatticePeriods.latticeVec_one, add_zero]
  · have h2 := latticeVec_norm_ge Λ hf0 hf n h1
    have e : LatticePeriods.latticeVec Λ n =
        (y - y') - (y - (y' + LatticePeriods.latticeVec Λ n)) := by abel
    have h3 := norm_sub_le (y - y') (y - (y' + LatticePeriods.latticeVec Λ n))
    rw [← e] at h3
    linarith

theorem norm_le_norm_planeL_add (x : E3) : ‖x‖ ≤ ‖planeL x‖ + |x 2| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq_planeL x]
  nlinarith [norm_nonneg (planeL x), abs_nonneg (x 2), sq_abs (x 2)]

def planePeriod (Λ : LatticePeriods) : ℝ := min (Λ.L 0) (Λ.L 1)

theorem planePeriod_pos (Λ : LatticePeriods) : 0 < planePeriod Λ :=
  lt_min (Λ.pos 0) (Λ.pos 1)

theorem planeL_latticeVec_eq_zero (Λ : LatticePeriods) (n : TorusGroup Λ)
    (h0 : n.toInts 0 = 0) (h1 : n.toInts 1 = 0) :
    planeL (LatticePeriods.latticeVec Λ n) = 0 := by
  ext i
  fin_cases i
  · simp [LatticePeriods.latticeVec_apply, h0]
  · simp only [planeL_apply]
    change LatticePeriods.latticeVec Λ n 1 = _
    simp [LatticePeriods.latticeVec_apply, h1]

theorem planePeriod_le_norm_planeL_latticeVec (Λ : LatticePeriods)
    (n : TorusGroup Λ) (h : n.toInts 0 ≠ 0 ∨ n.toInts 1 ≠ 0) :
    planePeriod Λ ≤ ‖planeL (LatticePeriods.latticeVec Λ n)‖ := by
  rcases h with h | h
  · have h1 : (1 : ℝ) ≤ |((n.toInts 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 := PiLp.norm_apply_le (planeL (LatticePeriods.latticeVec Λ n)) 0
    simp only [planeL_apply] at h2
    change ‖LatticePeriods.latticeVec Λ n 0‖ ≤ _ at h2
    rw [LatticePeriods.latticeVec_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Λ.pos 0)] at h2
    have h3 := Λ.pos 0
    exact (min_le_left _ _).trans (by nlinarith)
  · have h1 : (1 : ℝ) ≤ |((n.toInts 1 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 := PiLp.norm_apply_le (planeL (LatticePeriods.latticeVec Λ n)) 1
    simp only [planeL_apply] at h2
    change ‖LatticePeriods.latticeVec Λ n 1‖ ≤ _ at h2
    rw [LatticePeriods.latticeVec_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Λ.pos 1)] at h2
    have h3 := Λ.pos 1
    exact (min_le_right _ _).trans (by nlinarith)

theorem norm_planeL_le_dist_torPi (Λ : LatticePeriods) (x y : E3)
    (h : ‖planeL (x - y)‖ ≤ planePeriod Λ / 2) :
    ‖planeL (x - y)‖ ≤ dist (torPi Λ x) (torPi Λ y) := by
  refine le_dist_of_ofReal_le Λ _ _ _ (le_edist_torPi Λ x y _ fun n => ?_)
  have hsplit : planeL (x - (y + LatticePeriods.latticeVec Λ n)) =
      planeL (x - y) - planeL (LatticePeriods.latticeVec Λ n) := by
    rw [← map_sub]; congr 1; abel
  by_cases hn : n.toInts 0 = 0 ∧ n.toInts 1 = 0
  · have h0 := planeL_latticeVec_eq_zero Λ n hn.1 hn.2
    calc ‖planeL (x - y)‖ = ‖planeL (x - (y + LatticePeriods.latticeVec Λ n))‖ := by
          rw [hsplit, h0, sub_zero]
      _ ≤ ‖x - (y + LatticePeriods.latticeVec Λ n)‖ := norm_planeL_le _
  · have hp := planePeriod_le_norm_planeL_latticeVec Λ n (by tauto)
    have h1 : ‖planeL (LatticePeriods.latticeVec Λ n)‖ ≤
        ‖planeL (x - y)‖ + ‖planeL (x - (y + LatticePeriods.latticeVec Λ n))‖ := by
      have e : planeL (LatticePeriods.latticeVec Λ n) = planeL (x - y) -
          planeL (x - (y + LatticePeriods.latticeVec Λ n)) := by rw [hsplit]; abel
      rw [e]
      exact norm_sub_le _ _
    have h2 := norm_planeL_le (x - (y + LatticePeriods.latticeVec Λ n))
    linarith

theorem dist_torPi_le (Λ : LatticePeriods) (x y : E3) :
    dist (torPi Λ x) (torPi Λ y) ≤ ‖planeL (x - y)‖ + Λ.L 2 / 2 := by
  let k : ℤ := ⌊(x 2 - y 2) / Λ.L 2 + 1 / 2⌋
  let n : TorusGroup Λ := TorusGroup.ofInts Λ fun i => if i = 2 then k else 0
  have hn0 : n.toInts 0 = 0 := by simp [n, TorusGroup.toInts, TorusGroup.ofInts]
  have hn1 : n.toInts 1 = 0 := by simp [n, TorusGroup.toInts, TorusGroup.ofInts]
  have hn2 : n.toInts 2 = k := by simp [n, TorusGroup.toInts, TorusGroup.ofInts]
  have hπ : torPi Λ (y + LatticePeriods.latticeVec Λ n) = torPi Λ y :=
    (torPi_eq_iff.mpr ⟨n, rfl⟩).symm
  have hpl : planeL (x - (y + LatticePeriods.latticeVec Λ n)) = planeL (x - y) := by
    have e : x - (y + LatticePeriods.latticeVec Λ n) = (x - y) - LatticePeriods.latticeVec Λ n := by
      abel
    rw [e, map_sub, planeL_latticeVec_eq_zero Λ n hn0 hn1, sub_zero]
  have h3 : |(x - (y + LatticePeriods.latticeVec Λ n)) 2| ≤ Λ.L 2 / 2 := by
    have hL := Λ.pos 2
    have hk1 := Int.floor_le ((x 2 - y 2) / Λ.L 2 + 1 / 2)
    have hk2 := Int.lt_floor_add_one ((x 2 - y 2) / Λ.L 2 + 1 / 2)
    have hv : (x - (y + LatticePeriods.latticeVec Λ n)) 2 = x 2 - y 2 - (k : ℝ) * Λ.L 2 := by
      simp [LatticePeriods.latticeVec_apply, hn2]
      ring
    rw [hv, abs_le]
    have e1 : (k : ℝ) ≤ (x 2 - y 2) / Λ.L 2 + 1 / 2 := hk1
    have e2 : (x 2 - y 2) / Λ.L 2 + 1 / 2 < (k : ℝ) + 1 := hk2
    have hdiv : (x 2 - y 2) / Λ.L 2 * Λ.L 2 = x 2 - y 2 := div_mul_cancel₀ _ hL.ne'
    constructor <;> nlinarith
  have h4 := edist_torPi_le Λ x (y + LatticePeriods.latticeVec Λ n)
  rw [hπ] at h4
  refine (dist_le_of_edist_le Λ _ _ _ (norm_nonneg _) h4).trans ?_
  calc ‖x - (y + LatticePeriods.latticeVec Λ n)‖
      ≤ ‖planeL (x - (y + LatticePeriods.latticeVec Λ n))‖ +
          |(x - (y + LatticePeriods.latticeVec Λ n)) 2| :=
        norm_le_norm_planeL_add _
    _ ≤ ‖planeL (x - y)‖ + Λ.L 2 / 2 := by rw [hpl]; linarith

end DifferentialGeometry.FlatTorus
