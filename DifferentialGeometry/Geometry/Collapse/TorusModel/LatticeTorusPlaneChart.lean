module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

def planeL : E3 →L[ℝ] ℝ² :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i : Fin 2 => x (Fin.castSucc i)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun c x => by ext i; simp }

private theorem planeL_eq_general : planeL = DifferentialGeometry.FlatTorus.planeL := rfl

@[simp] theorem planeL_apply (x : E3) (i : Fin 2) :
    planeL x i = x (Fin.castSucc i) := by
  simpa only [planeL_eq_general] using DifferentialGeometry.FlatTorus.planeL_apply x i

theorem norm_sq_planeL (x : E3) : ‖x‖ ^ 2 = ‖planeL x‖ ^ 2 + (x 2) ^ 2 := by
  simpa only [planeL_eq_general] using DifferentialGeometry.FlatTorus.norm_sq_planeL x

theorem norm_planeL_le (x : E3) : ‖planeL x‖ ≤ ‖x‖ := by
  simpa only [planeL_eq_general] using DifferentialGeometry.FlatTorus.norm_planeL_le x

theorem norm_le_norm_planeL_add (x : E3) : ‖x‖ ≤ ‖planeL x‖ + |x 2| := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq_planeL x]
  nlinarith [norm_nonneg (planeL x), abs_nonneg (x 2), sq_abs (x 2)]

def planePeriod (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) : ℝ := min (Λ.L 0) (Λ.L 1)

theorem planePeriod_pos (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) : 0 < planePeriod Λ :=
  lt_min (Λ.pos 0) (Λ.pos 1)

theorem planeL_latticeVec_eq_zero (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (n : DifferentialGeometry.FlatTorus.TorusGroup Λ)
    (h0 : n.toInts 0 = 0) (h1 : n.toInts 1 = 0) : planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) = 0 := by
  ext i
  fin_cases i
  · simp [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply, h0]
  · simp only [planeL_apply]
    change DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n 1 = _
    simp [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply, h1]

theorem planePeriod_le_norm_planeL_latticeVec (Λ : DifferentialGeometry.FlatTorus.LatticePeriods)
    (n : DifferentialGeometry.FlatTorus.TorusGroup Λ) (h : n.toInts 0 ≠ 0 ∨ n.toInts 1 ≠ 0) :
    planePeriod Λ ≤ ‖planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)‖ := by
  rcases h with h | h
  · have h1 : (1 : ℝ) ≤ |((n.toInts 0 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 := PiLp.norm_apply_le (planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)) 0
    simp only [planeL_apply] at h2
    change ‖DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n 0‖ ≤ _ at h2
    rw [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Λ.pos 0)] at h2
    have h3 := Λ.pos 0
    exact (min_le_left _ _).trans (by nlinarith)
  · have h1 : (1 : ℝ) ≤ |((n.toInts 1 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h
    have h2 := PiLp.norm_apply_le (planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)) 1
    simp only [planeL_apply] at h2
    change ‖DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n 1‖ ≤ _ at h2
    rw [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Λ.pos 1)] at h2
    have h3 := Λ.pos 1
    exact (min_le_right _ _).trans (by nlinarith)

theorem norm_planeL_le_dist_torPi (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (x y : E3)
    (h : ‖planeL (x - y)‖ ≤ planePeriod Λ / 2) :
    ‖planeL (x - y)‖ ≤ dist (DifferentialGeometry.FlatTorus.torPi Λ x) (DifferentialGeometry.FlatTorus.torPi Λ y) := by
  refine DifferentialGeometry.FlatTorus.le_dist_of_ofReal_le Λ _ _ _ (DifferentialGeometry.FlatTorus.le_edist_torPi Λ x y _ fun n => ?_)
  have hsplit : planeL (x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)) =
      planeL (x - y) - planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) := by
    rw [← map_sub]; congr 1; abel
  by_cases hn : n.toInts 0 = 0 ∧ n.toInts 1 = 0
  · have h0 := planeL_latticeVec_eq_zero Λ n hn.1 hn.2
    calc ‖planeL (x - y)‖ = ‖planeL (x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n))‖ := by
          rw [hsplit, h0, sub_zero]
      _ ≤ ‖x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)‖ := norm_planeL_le _
  · have hp := planePeriod_le_norm_planeL_latticeVec Λ n (by tauto)
    have h1 : ‖planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)‖ ≤
        ‖planeL (x - y)‖ + ‖planeL (x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n))‖ := by
      have e : planeL (DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) = planeL (x - y) -
          planeL (x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)) := by rw [hsplit]; abel
      rw [e]
      exact norm_sub_le _ _
    have h2 := norm_planeL_le (x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n))
    linarith

theorem dist_torPi_le (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (x y : E3) :
    dist (DifferentialGeometry.FlatTorus.torPi Λ x) (DifferentialGeometry.FlatTorus.torPi Λ y) ≤ ‖planeL (x - y)‖ + Λ.L 2 / 2 := by
  let k : ℤ := ⌊(x 2 - y 2) / Λ.L 2 + 1 / 2⌋
  let n : DifferentialGeometry.FlatTorus.TorusGroup Λ := DifferentialGeometry.FlatTorus.TorusGroup.ofInts Λ fun i => if i = 2 then k else 0
  have hn0 : n.toInts 0 = 0 := by simp [n, DifferentialGeometry.FlatTorus.TorusGroup.toInts, DifferentialGeometry.FlatTorus.TorusGroup.ofInts]
  have hn1 : n.toInts 1 = 0 := by simp [n, DifferentialGeometry.FlatTorus.TorusGroup.toInts, DifferentialGeometry.FlatTorus.TorusGroup.ofInts]
  have hn2 : n.toInts 2 = k := by simp [n, DifferentialGeometry.FlatTorus.TorusGroup.toInts, DifferentialGeometry.FlatTorus.TorusGroup.ofInts]
  have hπ : DifferentialGeometry.FlatTorus.torPi Λ (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) = DifferentialGeometry.FlatTorus.torPi Λ y :=
    (DifferentialGeometry.FlatTorus.torPi_eq_iff.mpr ⟨n, rfl⟩).symm
  have hpl : planeL (x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)) = planeL (x - y) := by
    have e : x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n) = (x - y) - DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n := by abel
    rw [e, map_sub, planeL_latticeVec_eq_zero Λ n hn0 hn1, sub_zero]
  have h3 : |(x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)) 2| ≤ Λ.L 2 / 2 := by
    have hL := Λ.pos 2
    have hk1 := Int.floor_le ((x 2 - y 2) / Λ.L 2 + 1 / 2)
    have hk2 := Int.lt_floor_add_one ((x 2 - y 2) / Λ.L 2 + 1 / 2)
    have hv : (x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)) 2 = x 2 - y 2 - (k : ℝ) * Λ.L 2 := by
      simp [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply, hn2]
      ring
    rw [hv, abs_le]
    have e1 : (k : ℝ) ≤ (x 2 - y 2) / Λ.L 2 + 1 / 2 := hk1
    have e2 : (x 2 - y 2) / Λ.L 2 + 1 / 2 < (k : ℝ) + 1 := hk2
    have hdiv : (x 2 - y 2) / Λ.L 2 * Λ.L 2 = x 2 - y 2 := div_mul_cancel₀ _ hL.ne'
    constructor <;> nlinarith
  have h4 := DifferentialGeometry.FlatTorus.edist_torPi_le Λ x (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)
  rw [hπ] at h4
  refine (DifferentialGeometry.FlatTorus.dist_le_of_edist_le Λ _ _ _ (norm_nonneg _) h4).trans ?_
  calc ‖x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)‖
      ≤ ‖planeL (x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n))‖ + |(x - (y + DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ n)) 2| :=
        norm_le_norm_planeL_add _
    _ ≤ ‖planeL (x - y)‖ + Λ.L 2 / 2 := by rw [hpl]; linarith

end DifferentialGeometry.Geometry.Collapse
