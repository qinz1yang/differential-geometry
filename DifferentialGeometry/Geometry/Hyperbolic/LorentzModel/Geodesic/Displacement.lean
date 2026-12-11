module

public import DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic.Interpolation

public section

noncomputable section

open DifferentialGeometry.Geometry.LieGroup.ProjectiveOrthogonal

namespace DifferentialGeometry.Geometry.Hyperbolic

open _root_.DifferentialGeometry.Hyperbolic DifferentialGeometry.Geometry.Hyperbolic.LorentzModel DifferentialGeometry.Geometry.Hyperbolic.LorentzModel.Geodesic

variable {n : ℕ}

theorem cosh_dist_smul_geodFromTo_sub_one (hn : 1 ≤ n) (g : PO n 1) (p y : HUpper n) (hpy : p ≠ y)
    (hfix : (poMulAction hn).smul g p = p) (t : ℝ) :
    Real.cosh (dist ((poMulAction hn).smul g (geodFromTo p y hpy t))
      (geodFromTo p y hpy t)) - 1 =
        (Real.sinh t / Real.sinh (dist p y)) ^ 2 *
          (Real.cosh (dist ((poMulAction hn).smul g y) y) - 1) := by
  let := poMulAction hn
  change g • p = p at hfix
  let q := geodFromTo p y hpy
  have hs : Real.sinh (dist p y) ≠ 0 := (Real.sinh_pos_iff.mpr (dist_pos.mpr hpy)).ne'
  have hnear : Real.cosh (dist (g • q t) p) = Real.cosh t := by
    have hd : dist (q t) p = |t| := by
      simpa only [geodFromTo_zero, sub_zero] using dist_geodFromTo hpy t 0
    calc
      Real.cosh (dist (g • q t) p) = Real.cosh (dist (g • q t) (g • p)) := by rw [hfix]
      _ = Real.cosh (dist (q t) p) := by rw [po_dist_smul hn]
      _ = Real.cosh t := by rw [hd, Real.cosh_abs]
  have hinvp : dist (g⁻¹ • y) p = dist p y := by
    calc
      dist (g⁻¹ • y) p = dist (g • (g⁻¹ • y)) (g • p) := (po_dist_smul hn g _ _).symm
      _ = dist p y := by rw [smul_inv_smul, hfix, dist_comm]
  have hinvy : dist (g⁻¹ • y) y = dist (g • y) y := by
    calc
      dist (g⁻¹ • y) y = dist (g • (g⁻¹ • y)) (g • y) := (po_dist_smul hn g _ _).symm
      _ = dist (g • y) y := by rw [smul_inv_smul, dist_comm]
  have hmove : dist (g • q t) y = dist (g⁻¹ • y) (q t) := by
    calc
      dist (g • q t) y = dist (g • q t) (g • (g⁻¹ • y)) := by rw [smul_inv_smul]
      _ = dist (g⁻¹ • y) (q t) := by rw [po_dist_smul hn, dist_comm]
  have hcross : Real.cosh (dist (g • q t) y) =
      Real.cosh t * Real.cosh (dist p y) +
        Real.sinh t * ((Real.cosh (dist (g • y) y) -
          Real.cosh (dist p y) ^ 2) / Real.sinh (dist p y)) := by
    rw [hmove, cosh_dist_geodFromTo hpy, hinvp, hinvy, pow_two]
  have he := cosh_dist_geodFromTo hpy (g • q t) t
  change Real.cosh (dist (g • q t) (q t)) =
    Real.cosh t * Real.cosh (dist (g • q t) p) +
      Real.sinh t * ((Real.cosh (dist (g • q t) y) -
        Real.cosh (dist p y) * Real.cosh (dist (g • q t) p)) /
          Real.sinh (dist p y)) at he
  rw [hnear, hcross] at he
  change Real.cosh (dist (g • q t) (q t)) - 1 = _
  rw [he]
  field_simp
  linear_combination (Real.sinh (dist p y)) ^ 2 * Real.cosh_sq_sub_sinh_sq t -
    (Real.sinh t) ^ 2 * Real.cosh_sq_sub_sinh_sq (dist p y)

end DifferentialGeometry.Geometry.Hyperbolic
