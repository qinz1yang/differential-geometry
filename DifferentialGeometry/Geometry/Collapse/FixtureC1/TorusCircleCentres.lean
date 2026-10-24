import DifferentialGeometry.Geometry.Collapse.FixtureC1.LatticeTorusPlaneChart

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] torMS

def torNode (R : ℝ) (a b : ℤ) : E3 :=
  WithLp.toLp 2 fun i : Fin 3 => if i = 0 then R * a else if i = 1 then R * b else 0

@[simp] theorem torNode_zero (R : ℝ) (a b : ℤ) : torNode R a b 0 = R * a := by
  simp [torNode]

@[simp] theorem torNode_one (R : ℝ) (a b : ℤ) : torNode R a b 1 = R * b := by
  simp [torNode]

@[simp] theorem torNode_two (R : ℝ) (a b : ℤ) : torNode R a b 2 = 0 := by
  simp [torNode]

def planarShift (Λ : TorusPeriods) (k₀ k₁ : ℤ) : TorusGroup Λ :=
  TorusGroup.ofInts Λ fun i : Fin 3 => if i = 0 then k₀ else if i = 1 then k₁ else 0

theorem latticeVec_planarShift_zero (Λ : TorusPeriods) (k₀ k₁ : ℤ) :
    latticeVec Λ (planarShift Λ k₀ k₁) 0 = k₀ * Λ.L 0 := by
  rw [latticeVec_apply]
  simp [planarShift, toInts_ofInts]

theorem latticeVec_planarShift_one (Λ : TorusPeriods) (k₀ k₁ : ℤ) :
    latticeVec Λ (planarShift Λ k₀ k₁) 1 = k₁ * Λ.L 1 := by
  rw [latticeVec_apply]
  simp [planarShift, toInts_ofInts]

theorem latticeVec_planarShift_two (Λ : TorusPeriods) (k₀ k₁ : ℤ) :
    latticeVec Λ (planarShift Λ k₀ k₁) 2 = 0 := by
  rw [latticeVec_apply]
  simp [planarShift, toInts_ofInts]

section Net

variable (Λ : TorusPeriods) {R : ℝ} (N : ℕ)
  (hL0 : Λ.L 0 = N * R) (hL1 : Λ.L 1 = N * R)

include hL0 hL1 in
theorem torPi_node_shift (a b k₀ k₁ : ℤ) :
    torPi Λ (torNode R (a + N * k₀) (b + N * k₁)) =
      torPi Λ (torNode R a b) := by
  refine (torPi_eq_iff_FXC1.mpr ⟨planarShift Λ k₀ k₁, ?_⟩).symm
  ext i
  fin_cases i
  · change _ = torNode R a b 0 + latticeVec Λ (planarShift Λ k₀ k₁) 0
    rw [latticeVec_planarShift_zero, hL0]
    simp
    ring
  · change _ = torNode R a b 1 + latticeVec Λ (planarShift Λ k₀ k₁) 1
    rw [latticeVec_planarShift_one, hL1]
    simp
    ring
  · change _ = torNode R a b 2 + latticeVec Λ (planarShift Λ k₀ k₁) 2
    rw [latticeVec_planarShift_two]
    simp

def torCentres (R : ℝ) (N : ℕ) : Set (Tor Λ) :=
  (fun m : ℤ × ℤ => torPi Λ (torNode R m.1 m.2)) '' (Ico (0 : ℤ) N ×ˢ Ico (0 : ℤ) N)

theorem torCentres_finite (R : ℝ) : (torCentres Λ R N).Finite :=
  ((Set.finite_Ico _ _).prod (Set.finite_Ico _ _)).image _

include hL0 hL1 in
theorem torCentres_cover (hR : 0 < R) (hN : 0 < N) (hL2 : Λ.L 2 ≤ R / 2)
    (p : Tor Λ) : ∃ j ∈ torCentres Λ R N, dist p j ≤ R := by
  obtain ⟨y, rfl⟩ := torPi_surjective Λ p
  let z₀ : ℤ := round (y 0 / R)
  let z₁ : ℤ := round (y 1 / R)
  have hz₀ : |y 0 / R - z₀| ≤ 1 / 2 := abs_sub_round _
  have hz₁ : |y 1 / R - z₁| ≤ 1 / 2 := abs_sub_round _
  have hNZ : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨torPi Λ (torNode R (z₀ % N) (z₁ % N)), ⟨(z₀ % N, z₁ % N), ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · exact ⟨Int.emod_nonneg _ hNZ.ne', Int.emod_lt_of_pos _ hNZ⟩
  · exact ⟨Int.emod_nonneg _ hNZ.ne', Int.emod_lt_of_pos _ hNZ⟩
  · have hshift := torPi_node_shift Λ N hL0 hL1 (z₀ % N) (z₁ % N) (z₀ / N) (z₁ / N)
    rw [Int.emod_add_mul_ediv, Int.emod_add_mul_ediv] at hshift
    rw [← hshift]
    refine (dist_torPi_le Λ y (torNode R z₀ z₁)).trans ?_
    have e0 : (y - torNode R z₀ z₁) 0 = R * (y 0 / R - z₀) := by
      simp only [PiLp.sub_apply, torNode_zero]
      field_simp
    have e1 : (y - torNode R z₀ z₁) 1 = R * (y 1 / R - z₁) := by
      simp only [PiLp.sub_apply, torNode_one]
      field_simp
    have h0 : |(y - torNode R z₀ z₁) 0| ≤ R / 2 := by
      rw [e0, abs_mul, abs_of_pos hR]; nlinarith
    have h1 : |(y - torNode R z₀ z₁) 1| ≤ R / 2 := by
      rw [e1, abs_mul, abs_of_pos hR]; nlinarith
    have hn : ‖planeL (y - torNode R z₀ z₁)‖ ≤ 3 * R / 4 := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, planeL_apply]
      have a0 := sq_le_sq' (abs_le.mp h0).1 (abs_le.mp h0).2
      have a1 := sq_le_sq' (abs_le.mp h1).1 (abs_le.mp h1).2
      change (y - torNode R z₀ z₁) 0 ^ 2 + (y - torNode R z₀ z₁) 1 ^ 2 ≤ _
      nlinarith
    linarith

include hL0 hL1 in
theorem torCentres_sep (hR : 0 < R) {a b a' b' : ℤ} (ha : a ∈ Ico (0 : ℤ) N)
    (hb : b ∈ Ico (0 : ℤ) N) (ha' : a' ∈ Ico (0 : ℤ) N) (hb' : b' ∈ Ico (0 : ℤ) N)
    (hne : ¬ (a = a' ∧ b = b')) :
    R ≤ dist (torPi Λ (torNode R a b)) (torPi Λ (torNode R a' b')) := by
  refine le_dist_of_ofReal_le Λ _ _ R (le_edist_torPi Λ _ _ R fun n => ?_)
  have hc0 : (torNode R a b - (torNode R a' b' + latticeVec Λ n)) 0 =
      R * ((a - a' - N * n.toInts 0 : ℤ) : ℝ) := by
    simp only [PiLp.sub_apply, PiLp.add_apply, torNode_zero, latticeVec_apply, hL0]
    push_cast
    ring
  have hc1 : (torNode R a b - (torNode R a' b' + latticeVec Λ n)) 1 =
      R * ((b - b' - N * n.toInts 1 : ℤ) : ℝ) := by
    simp only [PiLp.sub_apply, PiLp.add_apply, torNode_one, latticeVec_apply, hL1]
    push_cast
    ring
  have hbig : ∀ (i : Fin 3) (k : ℤ), k ≠ 0 →
      (torNode R a b - (torNode R a' b' + latticeVec Λ n)) i = R * (k : ℝ) →
      R ≤ ‖torNode R a b - (torNode R a' b' + latticeVec Λ n)‖ := by
    intro i k hk hik
    have h1 := PiLp.norm_apply_le
      (torNode R a b - (torNode R a' b' + latticeVec Λ n)) i
    rw [hik, Real.norm_eq_abs, abs_mul, abs_of_pos hR] at h1
    have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    nlinarith
  have hNZ : (0 : ℤ) < N := lt_of_le_of_lt ha.1 ha.2
  by_cases hA : a - a' - N * n.toInts 0 = 0
  · by_cases hB : b - b' - N * n.toInts 1 = 0
    · exfalso
      refine hne ⟨?_, ?_⟩
      · have h := Int.eq_zero_of_abs_lt_dvd (m := N) (x := a - a')
          ⟨n.toInts 0, by linarith⟩ (by
            rw [abs_lt]
            constructor <;> linarith [ha.1, ha.2, ha'.1, ha'.2])
        linarith
      · have h := Int.eq_zero_of_abs_lt_dvd (m := N) (x := b - b')
          ⟨n.toInts 1, by linarith⟩ (by
            rw [abs_lt]
            constructor <;> linarith [hb.1, hb.2, hb'.1, hb'.2])
        linarith
    · exact hbig 1 _ hB hc1
  · exact hbig 0 _ hA hc0

end Net

end DifferentialGeometry.Geometry.Collapse
