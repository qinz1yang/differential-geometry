module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Metric.FlatTorus.Net

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.FlatTorus

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace





def planarShift (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (k₀ k₁ : ℤ) : DifferentialGeometry.FlatTorus.TorusGroup Λ :=
  DifferentialGeometry.FlatTorus.TorusGroup.ofInts Λ fun i : Fin 3 => if i = 0 then k₀ else if i = 1 then k₁ else 0

theorem latticeVec_planarShift_zero (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (k₀ k₁ : ℤ) :
    DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ (planarShift Λ k₀ k₁) 0 = k₀ * Λ.L 0 := by
  rw [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply]
  simp [planarShift, DifferentialGeometry.FlatTorus.toInts_ofInts]

theorem latticeVec_planarShift_one (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (k₀ k₁ : ℤ) :
    DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ (planarShift Λ k₀ k₁) 1 = k₁ * Λ.L 1 := by
  rw [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply]
  simp [planarShift, DifferentialGeometry.FlatTorus.toInts_ofInts]

theorem latticeVec_planarShift_two (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (k₀ k₁ : ℤ) :
    DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec Λ (planarShift Λ k₀ k₁) 2 = 0 := by
  rw [DifferentialGeometry.FlatTorus.LatticePeriods.latticeVec_apply]
  simp [planarShift, DifferentialGeometry.FlatTorus.toInts_ofInts]

section Net

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (N : ℕ)

def torCentres (R : ℝ) (N : ℕ) : Set (DifferentialGeometry.FlatTorus.Tor Λ) :=
  (fun m : ℤ × ℤ => DifferentialGeometry.FlatTorus.torPi Λ (DifferentialGeometry.FlatTorus.torNode R m.1 m.2)) '' (Ico (0 : ℤ) N ×ˢ Ico (0 : ℤ) N)


def toFlatTorusPeriods (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) :
    DifferentialGeometry.FlatTorus.TorusPeriods where
  L := Λ.L
  pos := Λ.pos
  X := DifferentialGeometry.FlatTorus.Tor Λ
  metric := DifferentialGeometry.FlatTorus.torusMetricSpace Λ
  π := DifferentialGeometry.FlatTorus.torPi Λ
  surj := DifferentialGeometry.FlatTorus.torPi_surjective Λ
  period := by
    intro x n
    refine (DifferentialGeometry.FlatTorus.torPi_eq_iff.mpr ⟨DifferentialGeometry.FlatTorus.TorusGroup.ofInts Λ n, ?_⟩).symm
    rfl
  fiber := by
    intro x y
    rw [DifferentialGeometry.FlatTorus.torPi_eq_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n.toInts, hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨DifferentialGeometry.FlatTorus.TorusGroup.ofInts Λ n, hn⟩
  dist_le := by
    intro x y
    simpa only [DifferentialGeometry.FlatTorus.TorusPeriods.dist] using
      DifferentialGeometry.FlatTorus.dist_torPi_le Λ x y
  dist_ge := by
    intro x y r _ h
    refine DifferentialGeometry.FlatTorus.le_dist_of_ofReal_le Λ _ _ r (DifferentialGeometry.FlatTorus.le_edist_torPi Λ x y r ?_)
    intro n
    exact h n.toInts

theorem torCentres_eq_image (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (R : ℝ) (N : ℕ) :
    DifferentialGeometry.FlatTorus.torPi Λ '' ((fun m : ℤ × ℤ => DifferentialGeometry.FlatTorus.torNode R m.1 m.2) ''
      (Ico (0 : ℤ) N ×ˢ Ico (0 : ℤ) N)) = torCentres Λ R N := by
  rw [Set.image_image]
  rfl

theorem torCentres_finite (R : ℝ) : (torCentres Λ R N).Finite :=
  ((Set.finite_Ico _ _).prod (Set.finite_Ico _ _)).image _

end Net

section Count

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (N : ℕ)
  (hL0 : Λ.L 0 = N * R) (hL1 : Λ.L 1 = N * R)

include hL0 hL1 in
theorem torCentres_ncard_le (hR : 0 < R) (x : DifferentialGeometry.FlatTorus.Tor Λ) :
    (DifferentialGeometry.FlatTorus.torCentres Λ R N ∩ {j | dist x j < 200 * R}).ncard ≤ 401 * 401 := by
  have h := DifferentialGeometry.FlatTorus.TorusPeriods.ncard_le
    (DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ) hR N hL0 hL1 x
  dsimp only [DifferentialGeometry.FlatTorus.toFlatTorusPeriods, DifferentialGeometry.FlatTorus.TorusPeriods.centres,
    DifferentialGeometry.FlatTorus.TorusPeriods.dist] at h ⊢
  rw [DifferentialGeometry.FlatTorus.torCentres_eq_image Λ R N] at h
  change (DifferentialGeometry.FlatTorus.torCentres Λ R N ∩ {j | dist x j < 200 * R}).ncard ≤ 401 ^ 2 at h
  simpa only [pow_two] using h

include hL0 hL1 in
theorem torCentres_dist_ge (hR : 0 < R) {j j' : DifferentialGeometry.FlatTorus.Tor Λ} (hj : j ∈ DifferentialGeometry.FlatTorus.torCentres Λ R N)
    (hj' : j' ∈ DifferentialGeometry.FlatTorus.torCentres Λ R N) (hne : j ≠ j') : R ≤ dist j j' := by
  rcases hj with ⟨⟨a, b⟩, ⟨ha, hb⟩, hj⟩
  rcases hj' with ⟨⟨a', b'⟩, ⟨ha', hb'⟩, hj'⟩
  have hab : ¬ (a = a' ∧ b = b') := by
    rintro ⟨rfl, rfl⟩
    exact hne (hj.symm.trans hj')
  rw [← hj, ← hj']
  exact DifferentialGeometry.FlatTorus.TorusPeriods.exists_sep
    (DifferentialGeometry.FlatTorus.toFlatTorusPeriods Λ) hR N hL0 hL1 ha hb ha' hb' hab

end Count

end DifferentialGeometry.FlatTorus
