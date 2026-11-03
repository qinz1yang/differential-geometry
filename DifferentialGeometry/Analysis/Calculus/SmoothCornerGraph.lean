module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import DifferentialGeometry.Analysis.Calculus.SmoothCorner

@[expose] public section

open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace smoothCorner

theorem affine_apply (e : E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) {a p b : E} {r d h σ : ℝ}
    (ha : e a = !₂[-1, 0]) (hp : e p = 0) (hb : e b = !₂[r, d * r]) (t : ℝ) :
    e (smoothCorner σ p (h⁻¹ • (p - a)) (h⁻¹ • (b - p)) t) =
      !₂[(t + (r - 1) * Real.smoothMax σ t 0) / h,
        d * r * Real.smoothMax σ t 0 / h] := by
  change e.toAffineMap (smoothCorner σ p _ _ t) = _
  rw [smoothCorner.map_affine]
  have he (x y : E) : e.linear (x - y) = e x - e y :=
    e.toAffineMap.linearMap_vsub x y
  have hv : e.linear (h⁻¹ • (p - a)) = h⁻¹ • !₂[1, 0] := by
    rw [map_smul, he, hp, ha]
    congr 1
    ext i
    fin_cases i <;> norm_num
  have hw : e.linear (h⁻¹ • (b - p)) = h⁻¹ • !₂[r, d * r] := by
    rw [map_smul, he, hp, hb, sub_zero]
  change smoothCorner σ (e p) (e.linear _) (e.linear _) t = _
  rw [hp, hv, hw]
  ext i
  fin_cases i <;> simp [smoothCorner, div_eq_mul_inv] <;> ring

theorem affine_image_Icc (e : E ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) {a p b : E}
    {r d h σ : ℝ} (ha : e a = !₂[-1, 0]) (hp : e p = 0) (hb : e b = !₂[r, d * r])
    (hr : 0 < r) (hd : d = 0 ∨ d = 1) (hunit : d = 1 → r = 1)
    (hh : 0 < h) (hσ : 0 < σ) (hσh : σ < h / 2) :
    e '' (smoothCorner σ p (h⁻¹ • (p - a)) (h⁻¹ • (b - p)) '' Icc (-h / 2) (h / 2)) =
      {q : EuclideanSpace ℝ (Fin 2) | q 0 ∈ Icc (-(1 / 2 : ℝ)) (r / 2) ∧
        q 1 = d * Real.smoothMax (σ / h) (q 0) 0} := by
  let c := smoothCorner σ p (h⁻¹ • (p - a)) (h⁻¹ • (b - p))
  let f := smoothCorner σ (0 : ℝ) h⁻¹ (h⁻¹ * r)
  have hx (t : ℝ) : (e (c t)) 0 = f t := by
    rw [affine_apply (r := r) (d := d) e ha hp hb]
    dsimp [c, f, smoothCorner]
    ring
  have hy (t : ℝ) : (e (c t)) 1 = d * Real.smoothMax (σ / h) (f t) 0 := by
    rcases hd with rfl | rfl
    · rw [affine_apply (r := r) (d := 0) e ha hp hb]
      simp
    · have hr1 := hunit rfl
      have hb1 : e b = !₂[1, 1 * 1] := by simpa only [hr1] using hb
      have he := affine_apply (r := 1) (d := 1) (h := h) (σ := σ) e ha hp hb1 t
      have hx1 : f t = t / h := by
        rw [← hx t, he]
        simp
      rw [hx1]
      have hy1 : (e (c t)) 1 = 1 * 1 * Real.smoothMax σ t 0 / h := by
        dsimp only [c]
        rw [he]
        simp
      rw [hy1]
      simp only [one_mul]
      rw [← Real.smoothMax.div]
      simp
  have hfc : Continuous f := (smoothCorner.contDiff σ (0 : ℝ) h⁻¹ (h⁻¹ * r)).continuous
  have hfm : StrictMono f := by
    simpa only [ContinuousLinearMap.id_apply] using
      smoothCorner.strictMono_comp σ (0 : ℝ) h⁻¹ (h⁻¹ * r)
        (ContinuousLinearMap.id ℝ ℝ) (inv_pos.mpr hh) (mul_pos (inv_pos.mpr hh) hr)
  have hleft : f (-h / 2) = -(1 / 2 : ℝ) := by
    dsimp only [f]
    rw [smoothCorner.eq_left hσ (by linarith)]
    dsimp
    field_simp [hh.ne']
    ring
  have hright : f (h / 2) = r / 2 := by
    dsimp only [f]
    rw [smoothCorner.eq_right hσ hσh.le]
    dsimp
    field_simp [hh.ne']
    ring
  have him : f '' Icc (-h / 2) (h / 2) = Icc (-(1 / 2 : ℝ)) (r / 2) := by
    rw [hfc.image_Icc_of_strictMono hfm, hleft, hright]
  ext q
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    change (e (c t)) 0 ∈ Icc (-(1 / 2 : ℝ)) (r / 2) ∧ _
    rw [hx, hy]
    exact ⟨him ▸ mem_image_of_mem f ht, rfl⟩
  · intro hq
    obtain ⟨t, ht, heq⟩ := him.symm ▸ hq.1
    refine ⟨c t, ⟨t, ht, rfl⟩, ?_⟩
    ext i
    fin_cases i
    · exact (hx t).trans heq
    · exact (hy t).trans (by rw [heq]; exact hq.2.symm)

end smoothCorner
end DifferentialGeometry.Analysis
