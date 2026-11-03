module

public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

theorem edist_le_of_forall_truncated_distance_lipschitz
    {X Y T : Type*} (iota : X → T) (f : X → Y)
    (dT : T → T → ENNReal) (dY : Y → Y → ENNReal) (C : NNReal)
    (hT : ∀ p : T, dT p p = 0)
    (h : ∀ (p : T) (N : NNReal), ∃ G : Y → ℝ,
      (∀ z : X, G (f z) = (min (dT (iota z) p) (N : ENNReal)).toReal) ∧
        ∀ y z : Y, edist (G y) (G z) ≤ (C : ENNReal) * dY y z) :
    ∀ z w : X, dT (iota z) (iota w) ≤ (C : ENNReal) * dY (f z) (f w) := by
  intro z w
  let D := dT (iota z) (iota w)
  let B := (C : ENNReal) * dY (f z) (f w)
  have hmin (N : NNReal) : min D (N : ENNReal) ≤ B := by
    obtain ⟨G, hG, hLip⟩ := h (iota w) N
    have hzero : G (f w) = 0 := by
      rw [hG w, hT]
      simp
    have hbound := hLip (f z) (f w)
    rw [hG z, hzero] at hbound
    change edist ((min D (N : ENNReal)).toReal) 0 ≤ B at hbound
    have hfin : min D (N : ENNReal) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)
    simpa only [edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin] using hbound
  change D ≤ B
  by_contra hle
  have hBD : B < D := lt_of_not_ge hle
  have hBfin : B ≠ ⊤ := ne_top_of_lt hBD
  let N : NNReal := B.toNNReal + 1
  have hBN : B < (N : ENNReal) := by
    calc
      B = (B.toNNReal : ENNReal) := (ENNReal.coe_toNNReal hBfin).symm
      _ < ((B.toNNReal + 1 : NNReal) : ENNReal) :=
        ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one)
  exact (not_lt_of_ge (hmin N)) (lt_min hBD hBN)

end DifferentialGeometry.Topology
