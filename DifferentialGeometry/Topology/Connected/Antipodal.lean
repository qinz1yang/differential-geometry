module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Topology

theorem Continuous.exists_eq_neg {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hf : Continuous f) :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, p ≠ -p ∧ f p = f (-p) := by
  let _ : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
        (by
          rw [finrank_euclideanSpace]
          norm_num :
          1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
        (0 : EuclideanSpace ℝ (Fin 3)) (zero_le_one : (0 : ℝ) ≤ 1))
  have hne (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : p ≠ -p := by
    intro hp
    have hvec : (p : EuclideanSpace ℝ (Fin 3)) = -(p : EuclideanSpace ℝ (Fin 3)) :=
      congrArg Subtype.val hp
    have hzero : (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
      have htwo : (2 : ℝ) • (p : EuclideanSpace ℝ (Fin 3)) = 0 := by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr hvec
      exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
    have hnorm : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simpa only [mem_sphere_zero_iff_norm] using p.2
    rw [hzero, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let p₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := Classical.arbitrary _
  have hex : ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, f p = f (-p) := by
    rcases le_total (f p₀) (f (-p₀)) with hp | hp
    · exact intermediate_value_univ₂ (a := p₀) (b := -p₀) hf (hf.comp continuous_neg) hp
        (by simpa only [neg_neg] using hp)
    · exact intermediate_value_univ₂ (a := -p₀) (b := p₀) hf (hf.comp continuous_neg)
        (by simpa only [neg_neg] using hp) hp
  obtain ⟨p, hp⟩ := hex
  exact ⟨p, hne p, hp⟩

end DifferentialGeometry.Topology
