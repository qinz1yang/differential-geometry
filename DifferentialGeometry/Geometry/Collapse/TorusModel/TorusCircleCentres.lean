module

public import DifferentialGeometry.Geometry.Metric.FlatTorus.Metric
public import DifferentialGeometry.Geometry.Collapse.TorusModel.LatticeTorusPlaneChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function _root_.Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] DifferentialGeometry.FlatTorus.torusMetricSpace

def torNode (R : ℝ) (a b : ℤ) : E3 :=
  WithLp.toLp 2 fun i : Fin 3 => if i = 0 then R * a else if i = 1 then R * b else 0

private theorem torNode_eq_general (R : ℝ) (a b : ℤ) :
    torNode R a b = DifferentialGeometry.FlatTorus.torNode R a b := rfl

@[simp] theorem torNode_zero (R : ℝ) (a b : ℤ) : torNode R a b 0 = R * a := by
  simpa only [torNode_eq_general] using DifferentialGeometry.FlatTorus.torNode_zero R a b

@[simp] theorem torNode_one (R : ℝ) (a b : ℤ) : torNode R a b 1 = R * b := by
  simpa only [torNode_eq_general] using DifferentialGeometry.FlatTorus.torNode_one R a b

@[simp] theorem torNode_two (R : ℝ) (a b : ℤ) : torNode R a b 2 = 0 := by
  simpa only [torNode_eq_general] using DifferentialGeometry.FlatTorus.torNode_two R a b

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

variable (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) {R : ℝ} (N : ℕ)
  (hL0 : Λ.L 0 = N * R) (hL1 : Λ.L 1 = N * R)

def torCentres (R : ℝ) (N : ℕ) : Set (DifferentialGeometry.FlatTorus.Tor Λ) :=
  (fun m : ℤ × ℤ => DifferentialGeometry.FlatTorus.torPi Λ (torNode R m.1 m.2)) '' (Ico (0 : ℤ) N ×ˢ Ico (0 : ℤ) N)


theorem flatTorus_torNode_eq (R : ℝ) (a b : ℤ) :
    DifferentialGeometry.FlatTorus.torNode R a b = torNode R a b := by
  ext i
  fin_cases i <;> rfl

theorem flatTorus_planeL_eq : DifferentialGeometry.FlatTorus.planeL = planeL := by
  ext x i
  rfl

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
    simpa only [DifferentialGeometry.FlatTorus.TorusPeriods.dist, flatTorus_planeL_eq] using
      dist_torPi_le Λ x y
  dist_ge := by
    intro x y r _ h
    refine DifferentialGeometry.FlatTorus.le_dist_of_ofReal_le Λ _ _ r (DifferentialGeometry.FlatTorus.le_edist_torPi Λ x y r ?_)
    intro n
    exact h n.toInts

include hL0 hL1 in
theorem torPi_node_shift (a b k₀ k₁ : ℤ) :
    DifferentialGeometry.FlatTorus.torPi Λ (torNode R (a + N * k₀) (b + N * k₁)) =
      DifferentialGeometry.FlatTorus.torPi Λ (torNode R a b) := by
  simpa only [toFlatTorusPeriods, torNode_eq_general] using
    DifferentialGeometry.FlatTorus.TorusPeriods.torPi_node_shift
      (T := toFlatTorusPeriods Λ) hL0 hL1 a b k₀ k₁

theorem torCentres_eq_image (Λ : DifferentialGeometry.FlatTorus.LatticePeriods) (R : ℝ) (N : ℕ) :
    DifferentialGeometry.FlatTorus.torPi Λ '' ((fun m : ℤ × ℤ => DifferentialGeometry.FlatTorus.torNode R m.1 m.2) ''
      (Ico (0 : ℤ) N ×ˢ Ico (0 : ℤ) N)) = torCentres Λ R N := by
  rw [Set.image_image]
  rfl

theorem torCentres_finite (R : ℝ) : (torCentres Λ R N).Finite :=
  ((Set.finite_Ico _ _).prod (Set.finite_Ico _ _)).image _

include hL0 hL1 in
theorem torCentres_cover (hR : 0 < R) (hN : 0 < N) (hL2 : Λ.L 2 ≤ R / 2)
    (p : DifferentialGeometry.FlatTorus.Tor Λ) : ∃ j ∈ torCentres Λ R N, dist p j ≤ R := by
  have hres : ∃ j ∈ torCentres Λ R N, dist p j ≤ R := by
    have h := (DifferentialGeometry.FlatTorus.TorusPeriods.exists_separated_net
      (toFlatTorusPeriods Λ) hR N hL0 hL1 hL2).2.1
    dsimp only [toFlatTorusPeriods, DifferentialGeometry.FlatTorus.TorusPeriods.centres,
      DifferentialGeometry.FlatTorus.TorusPeriods.dist] at h ⊢
    rw [torCentres_eq_image Λ R N] at h
    obtain ⟨j, hj, hd⟩ := h p
    exact ⟨j, hj, hd⟩
  exact (fun _ : 0 < N => hres) hN

include hL0 hL1 in
theorem torCentres_sep (hR : 0 < R) {a b a' b' : ℤ} (ha : a ∈ Ico (0 : ℤ) N)
    (hb : b ∈ Ico (0 : ℤ) N) (ha' : a' ∈ Ico (0 : ℤ) N) (hb' : b' ∈ Ico (0 : ℤ) N)
    (hne : ¬ (a = a' ∧ b = b')) :
    R ≤ dist (DifferentialGeometry.FlatTorus.torPi Λ (torNode R a b)) (DifferentialGeometry.FlatTorus.torPi Λ (torNode R a' b')) := by
  have h := DifferentialGeometry.FlatTorus.TorusPeriods.exists_sep (toFlatTorusPeriods Λ)
    hR N hL0 hL1 ha hb ha' hb' hne
  dsimp only [toFlatTorusPeriods, DifferentialGeometry.FlatTorus.TorusPeriods.dist] at h ⊢
  rw [← flatTorus_torNode_eq R a b, ← flatTorus_torNode_eq R a' b']
  exact h

end Net

end DifferentialGeometry.Geometry.Collapse
