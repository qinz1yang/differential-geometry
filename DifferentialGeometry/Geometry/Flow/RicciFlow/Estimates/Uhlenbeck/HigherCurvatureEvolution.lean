module

public import DifferentialGeometry.Analysis.Heat.MultiNormHeat
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Curvature.NormHeatEquation
public import DifferentialGeometry.Geometry.Connection.Laplacian.HeatCommutator
public import DifferentialGeometry.Analysis.Parabolic.HigherCurvatureContraction

@[expose] public section

open DifferentialGeometry.Analysis.Heat DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open scoped BigOperators

variable {Idx : Type*}

def curvatureSquarePair [Fintype Idx]
    (P S : SlotArray Idx) (a b c d : Idx) : Real :=
  (1 / 2 : Real) * ∑ e : Idx, ∑ f : Idx,
    (P (slotIndexArray a e b f) * S (slotIndexArray c e d f) +
      S (slotIndexArray a e b f) * P (slotIndexArray c e d f))

def curvatureReactionPair [Fintype Idx] : ContractionMap Idx :=
  fun P S s =>
    2 * (curvatureSquarePair P S (s 0) (s 1) (s 2) (s 3) -
        curvatureSquarePair P S (s 0) (s 1) (s 3) (s 2) +
        curvatureSquarePair P S (s 0) (s 2) (s 1) (s 3) -
        curvatureSquarePair P S (s 0) (s 3) (s 1) (s 2))

theorem curvatureSquarePair_self_eq_bTensorDown [Fintype Idx]
    (R : Idx → Idx → Idx → Idx → Real) (P : SlotArray Idx)
    (hP : ∀ σ : ℕ → Idx, P σ = R (σ 0) (σ 1) (σ 2) (σ 3))
    (a b c d : Idx) :
    curvatureSquarePair P P a b c d = Geometry.Curvature.bTensorDown R a b c d := by
  unfold curvatureSquarePair Geometry.Curvature.bTensorDown
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hP, hP]
  simp only [slotIndexArray]
  ring

theorem curvatureReactionPair_self_eq [Fintype Idx]
    (R : Idx → Idx → Idx → Idx → Real) (P : SlotArray Idx)
    (hP : ∀ σ : ℕ → Idx, P σ = R (σ 0) (σ 1) (σ 2) (σ 3))
    (s : ℕ → Idx) :
    curvatureReactionPair P P s =
      2 * (Geometry.Curvature.bTensorDown R (s 0) (s 1) (s 2) (s 3) -
          Geometry.Curvature.bTensorDown R (s 0) (s 1) (s 3) (s 2) +
          Geometry.Curvature.bTensorDown R (s 0) (s 2) (s 1) (s 3) -
          Geometry.Curvature.bTensorDown R (s 0) (s 3) (s 1) (s 2)) := by
  unfold curvatureReactionPair
  rw [curvatureSquarePair_self_eq_bTensorDown R P hP,
    curvatureSquarePair_self_eq_bTensorDown R P hP,
    curvatureSquarePair_self_eq_bTensorDown R P hP,
    curvatureSquarePair_self_eq_bTensorDown R P hP]

theorem abs_curvatureSquarePair_le [Fintype Idx]
    (X Y : SlotArray Idx) (p r : Real)
    (hX : ∀ s : ℕ → Idx, |X s| ≤ p) (hY : ∀ s : ℕ → Idx, |Y s| ≤ r)
    (a b c d : Idx) :
    |curvatureSquarePair X Y a b c d| ≤ (Fintype.card Idx : Real) ^ 2 * (p * r) := by
  classical
  have hp : (0 : Real) ≤ p := le_trans (abs_nonneg _) (hX (fun _ => a))
  have hr : (0 : Real) ≤ r := le_trans (abs_nonneg _) (hY (fun _ => a))
  have hterm : ∀ e : Idx,
      |∑ f : Idx,
          (X (slotIndexArray a e b f) * Y (slotIndexArray c e d f) +
            Y (slotIndexArray a e b f) * X (slotIndexArray c e d f))| ≤
        (Fintype.card Idx : Real) * (2 * (p * r)) := by
    intro e
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ : Idx => 2 * (p * r)) fun f _ => ?_) ?_
    · refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul]
      have h1 : |X (slotIndexArray a e b f)| * |Y (slotIndexArray c e d f)| ≤ p * r :=
        mul_le_mul (hX _) (hY _) (abs_nonneg _) hp
      have h2 : |Y (slotIndexArray a e b f)| * |X (slotIndexArray c e d f)| ≤ r * p :=
        mul_le_mul (hY _) (hX _) (abs_nonneg _) hr
      calc
        |X (slotIndexArray a e b f)| * |Y (slotIndexArray c e d f)| +
            |Y (slotIndexArray a e b f)| * |X (slotIndexArray c e d f)|
            ≤ p * r + r * p := add_le_add h1 h2
        _ = 2 * (p * r) := by ring
    · exact le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  unfold curvatureSquarePair
  set S : Real := ∑ e : Idx, ∑ f : Idx,
      (X (slotIndexArray a e b f) * Y (slotIndexArray c e d f) +
        Y (slotIndexArray a e b f) * X (slotIndexArray c e d f)) with hS
  have hsum : |S| ≤
      (Fintype.card Idx : Real) * ((Fintype.card Idx : Real) * (2 * (p * r))) := by
    rw [hS]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum
      (g := fun _ : Idx => (Fintype.card Idx : Real) * (2 * (p * r))) fun e _ => hterm e) ?_
    exact le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  rw [abs_mul]
  have habs : |(1 / 2 : Real)| = 1 / 2 := by norm_num
  rw [habs]
  calc
    (1 / 2 : Real) * |S| ≤
        (1 / 2 : Real) *
          ((Fintype.card Idx : Real) * ((Fintype.card Idx : Real) * (2 * (p * r)))) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (Fintype.card Idx : Real) ^ 2 * (p * r) := by ring

theorem contractionBoundedBy_curvatureReactionPair [Fintype Idx] :
    contractionBoundedBy (Idx := Idx) curvatureReactionPair
      (8 * (Fintype.card Idx : Real) ^ 2) := by
  intro X Y p r hX hY s
  unfold curvatureReactionPair
  have h1 := abs_curvatureSquarePair_le X Y p r hX hY (s 0) (s 1) (s 2) (s 3)
  have h2 := abs_curvatureSquarePair_le X Y p r hX hY (s 0) (s 1) (s 3) (s 2)
  have h3 := abs_curvatureSquarePair_le X Y p r hX hY (s 0) (s 2) (s 1) (s 3)
  have h4 := abs_curvatureSquarePair_le X Y p r hX hY (s 0) (s 3) (s 1) (s 2)
  have hb1 := abs_le.mp h1
  have hb2 := abs_le.mp h2
  have hb3 := abs_le.mp h3
  have hb4 := abs_le.mp h4
  rw [abs_le]
  have hC : (8 * (Fintype.card Idx : Real) ^ 2) * (p * r) =
      8 * ((Fintype.card Idx : Real) ^ 2 * (p * r)) := by ring
  rw [hC]
  constructor
  · linarith only [hb1.1, hb2.2, hb3.1, hb4.2]
  · linarith only [hb1.2, hb2.1, hb3.2, hb4.1]

end DifferentialGeometry.RicciFlow
