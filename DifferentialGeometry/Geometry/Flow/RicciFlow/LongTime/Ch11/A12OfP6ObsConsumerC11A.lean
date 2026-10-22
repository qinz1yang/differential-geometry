import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfP6ObsC11A
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12SuppliesNonempty_C11S

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set

namespace DifferentialGeometry.RicciFlow.LongTime

theorem sampleChain_obs_params_C11A :
    let p : ℕ → CutoffParameters := fun _ => sampleParameters_C11S
    (∀ n, (p n).fixed = (p 0).fixed ∧ (p n).modelRadius = (p 0).modelRadius ∧
      (p n).modelOrder = (p 0).modelOrder ∧ (p n).modelAccuracy = (p 0).modelAccuracy ∧
      (p n).recenterConstant = (p 0).recenterConstant) ∧
    (∀ m k : ℕ, m ≤ k → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).delta t = (p k).delta t ∧ (p m).neckRadius t = (p k).neckRadius t ∧
      (p m).protectedRadius t = (p k).protectedRadius t) ∧
    (∀ n : ℕ, AntitoneOn (p n).delta (Icc (0 : ℝ) (n : ℝ))) ∧
    (∀ n : ℕ, AntitoneOn (p n).neckRadius (Icc (0 : ℝ) (n : ℝ))) ∧
    (∀ η : ℝ, 0 < η → ∃ n : ℕ, (p n).delta n < η) ∧
    (∀ (n : ℕ) (u : ℝ), 0 ≤ u → 2 * u ≤ (n : ℝ) →
      (p n).delta u ^ 2 * (p n).neckRadius u < (p n).neckRadius (2 * u) / (u + 1)) := by
  intro p
  refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩,
    fun n => sampleParameters_delta_antitone_C11S.mono fun t ht => ht.1,
    fun n => sampleParameters_radiusAntitone_C11S.mono fun t ht => ht.1,
    fun η hη => ?_, fun n u hu _ => ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / η)
    refine ⟨n, ?_⟩
    have hcast : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    change 1 / (2 * ((n : ℝ) + 1)) < η
    rw [one_div_lt (by positivity) hη]
    linarith only [hn, hη, hcast]
  · change (1 / (2 * (u + 1))) ^ 2 * (1 / (u + 1)) < 1 / (2 * u + 1) / (u + 1)
    have hu1 : 0 < u + 1 := by linarith only [hu]
    have hkey : (1 / (2 * (u + 1))) ^ 2 * (1 / (u + 1)) = 1 / (4 * (u + 1) ^ 3) := by
      field_simp
      ring
    rw [hkey, div_div]
    apply one_div_lt_one_div_of_lt (by positivity)
    nlinarith only [hu, hu1, sq_nonneg u, mul_pos hu1 hu1]

end DifferentialGeometry.RicciFlow.LongTime
