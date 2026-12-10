module

public import DifferentialGeometry.Geometry.Metric.CloudManifoldMarkedPoint
public import DifferentialGeometry.Geometry.Collapse.Fibration.GenericMarkedPatchChart
public import DifferentialGeometry.Geometry.Metric.CloudManifold

public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter

namespace DifferentialGeometry.Geometry.Collapse.Fibration

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem exists_marked_witness {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k K : ℕ}
    {ε cw Sg : ℝ} {S T : Set H} {sel : H → M} {ρM : M → ℝ} {P : H → Submodule ℝ H}
    (O : DifferentialGeometry.Geometry.Metric.CloudManifold k K ε cw S T (fun x => Sg * ρM (sel x)) P)
    (F' : M → H) (At : Set M) (u : H →L[ℝ] E) (hu : ‖u‖ ≤ 1) (v : H →L[ℝ] ℝ) (hv : ‖v‖ ≤ 1)
    (η : M → E) (ζ : M → ℝ) {R ℓ : ℝ} (hR : 0 < R) (hℓ : 1 ≤ ℓ) (hSg : 0 < Sg)
    (hSgε : Sg ≤ ε / 640) (hρpos : ∀ q, 0 < ρM q)
    (hblock : ∀ q, u (F' q) = (R * ζ q) • η q ∧ v (F' q) = R * ζ q)
    (hscale : ∀ q, ζ q ≠ 0 → ρM q ≤ 5 / 4 * R)
    (hT : ∀ z ∈ T, ∃ q ∈ At, F' q = z)
    (hratioT : ∀ z ∈ T, ∀ q ∈ At, F' q = z → ρM (sel z) ≤ 5 / 3 * ρM q)
    (hmcb : ∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * ε⁻¹ * max (Sg * ρM (sel y)) (Sg * ρM (sel x)) →
      Sg * ρM (sel y) ≤ 5 / 3 * (Sg * ρM (sel x)))
    (hST : S ⊆ T)
    (hvanish : ∀ i ∈ S, 25 / 3 * R < ρM (sel i) →
      v i = 0 ∧ P i ≤ LinearMap.ker (v : H →ₗ[ℝ] ℝ)) :
    ∀ w ∈ markedPatch O.zeroSet u v R ℓ, ∃ q ∈ At, 899 / 1000 < ζ q ∧ ‖η q‖ < 31 / 5 * ℓ ∧
      ‖w - F' q‖ < 25 / 12 * ε * Sg * R := by
  intro w hw
  obtain ⟨hwZ, hvw, huw⟩ := hw
  have hε := O.eps_pos
  have hε1 := O.eps_le
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  obtain ⟨y, hyI, hwy⟩ := DifferentialGeometry.Geometry.Metric.exists_selected_mem_ball O hwZ
  have hy : ρM (sel y) ≤ 125 / 9 * R := by
    by_contra hcon
    have hlt : 5 / 3 * (Sg * (25 / 3 * R)) < Sg * ρM (sel y) := by
      have : 125 / 9 * R < ρM (sel y) := lt_of_not_ge hcon
      nlinarith
    have h0 := DifferentialGeometry.Geometry.Metric.marker_eq_zero_on_zeroSet O v hST hmcb (τ := Sg * (25 / 3 * R))
      (fun i hi hri => hvanish i hi (by
        have : Sg * (25 / 3 * R) < Sg * ρM (sel i) := hri
        exact lt_of_mul_lt_mul_left this hSg.le)) hyI hlt hwZ hwy
    linarith
  have hnear := O.near_cloud hwZ
  obtain ⟨z, hzT, hwz⟩ := mem_iUnion₂.mp hnear
  have hwz' : dist w z < ε * (Sg * ρM (sel z)) := hwz
  have hyT : y ∈ T := hST (O.I_subset hyI)
  have hrz := hρpos (sel z)
  have hry := hρpos (sel y)
  have hdist : dist z y ≤ 128 * ε⁻¹ * max (Sg * ρM (sel z)) (Sg * ρM (sel y)) := by
    have h1 : dist z y ≤ dist w z + dist w y := by
      have := dist_triangle z w y
      rw [dist_comm z w] at this
      exact this
    have h2 : dist w y < 20 * ε⁻¹ * (Sg * ρM (sel y)) := hwy
    have hm1 : Sg * ρM (sel z) ≤ max (Sg * ρM (sel z)) (Sg * ρM (sel y)) := le_max_left _ _
    have hm2 : Sg * ρM (sel y) ≤ max (Sg * ρM (sel z)) (Sg * ρM (sel y)) := le_max_right _ _
    have hmpos : 0 < max (Sg * ρM (sel z)) (Sg * ρM (sel y)) :=
      lt_of_lt_of_le (mul_pos hSg hrz) hm1
    have hεε : ε ≤ 108 * ε⁻¹ := by
      rw [le_mul_inv_iff₀ hε]
      nlinarith
    have h3 : ε * (Sg * ρM (sel z)) ≤ 108 * ε⁻¹ * max (Sg * ρM (sel z)) (Sg * ρM (sel y)) :=
      mul_le_mul hεε hm1 (mul_pos hSg hrz).le (by positivity)
    have h4 : 20 * ε⁻¹ * (Sg * ρM (sel y)) ≤
        20 * ε⁻¹ * max (Sg * ρM (sel z)) (Sg * ρM (sel y)) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    linarith
  have hcmp := hmcb y hyT z hzT hdist
  have hz1 : ρM (sel z) ≤ 625 / 27 * R := by
    have : Sg * ρM (sel z) ≤ Sg * (5 / 3 * ρM (sel y)) := by linarith
    have h' := le_of_mul_le_mul_left this hSg
    linarith
  have hd1 : ‖w - z‖ < R / 1000 := by
    rw [← dist_eq_norm]
    have h1 : ε * (Sg * ρM (sel z)) ≤ ε * ((ε / 640) * (625 / 27 * R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hSgε hz1 hrz.le (by positivity)) hε.le
    have h2 : ε * ε ≤ 1 / 10 * (1 / 10) := mul_le_mul hε1 hε1 hε.le (by norm_num)
    have h3 : ε * ((ε / 640) * (625 / 27 * R)) = ε * ε * (625 / 17280 * R) := by ring
    have h4 : ε * ε * (625 / 17280 * R) ≤ 1 / 10 * (1 / 10) * (625 / 17280 * R) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  obtain ⟨q, hqA, hqz⟩ := hT z hzT
  have hblk := hblock q
  rw [hqz] at hblk
  have hvclose : |R * ζ q - v w| ≤ ‖w - z‖ := by
    have h1 : |v z - v w| = ‖v (z - w)‖ := by rw [map_sub, Real.norm_eq_abs]
    rw [← hblk.2, h1]
    calc ‖v (z - w)‖ ≤ ‖v‖ * ‖z - w‖ := v.le_opNorm _
      _ ≤ 1 * ‖z - w‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = ‖w - z‖ := by rw [one_mul, norm_sub_rev]
  have huclose : ‖(R * ζ q) • η q - u w‖ ≤ ‖w - z‖ := by
    rw [← hblk.1, ← map_sub]
    calc ‖u (z - w)‖ ≤ ‖u‖ * ‖z - w‖ := u.le_opNorm _
      _ ≤ 1 * ‖z - w‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ = ‖w - z‖ := by rw [one_mul, norm_sub_rev]
  obtain ⟨hζ, hη⟩ := DifferentialGeometry.Geometry.Metric.marker_vector_of_close_block_norm hR hℓ huclose hvclose hd1 hvw huw
  refine ⟨q, hqA, hζ, hη, ?_⟩
  have hq := hscale q (by linarith)
  have hsz := hratioT z hzT q hqA hqz
  have hz2 : ρM (sel z) ≤ 25 / 12 * R := by linarith
  rw [hqz, ← dist_eq_norm]
  have h1 : ε * (Sg * ρM (sel z)) ≤ ε * (Sg * (25 / 12 * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz2 hSg.le) hε.le
  nlinarith

end DifferentialGeometry.Geometry.Collapse.Fibration

namespace DifferentialGeometry.Geometry.Collapse.Fibration

end DifferentialGeometry.Geometry.Collapse.Fibration
