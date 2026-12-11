module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepDefs

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem neckRadius_pow_eq_stateRadius {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hobs : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (S.observation n).parameters.neckRadius t) (k : ℕ) :
    q.neckRadius ((3 : ℝ) ^ k) = (S.state (k + 1)).radius := by
  have hstate : ∀ j : ℕ, k + 1 ≤ j →
      (S.state j).parameters.neckRadius ((3 : ℝ) ^ k) = (S.state (k + 1)).radius := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact (S.state (k + 1)).radius_after _ le_rfl
    | succ j hj ih =>
      have h3 : (3 : ℝ) ^ (k + 1) ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hj
      have hp : (0 : ℝ) < 3 ^ k := pow_pos (by norm_num) k
      have h4 : (3 : ℝ) ^ k ≤ 5 / 6 * 3 ^ j := by
        rw [pow_succ] at h3
        nlinarith
      rw [(S.successor j).radius_before_activation _ h4]
      exact ih
  have hk : k < 3 ^ k := Nat.lt_pow_self (by norm_num)
  have hm : ((3 ^ k : ℕ) : ℝ) = (3 : ℝ) ^ k := by push_cast; ring
  have h1 := hobs (3 ^ k) ((3 : ℝ) ^ k) ⟨by positivity, hm.ge⟩
  rw [h1]
  exact hstate (3 ^ k + 1) (by omega)

theorem nrBlockRatio_of_stateRadii {pBase : CutoffParameters}
    {C : ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : History.PreparedSpatialChain pBase C P g) (q : CutoffParameters)
    (hobs : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (S.observation n).parameters.neckRadius t)
    (hrad : ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (S.state (k + 1)).radius ≤ C' * (S.state (k + 1 + 1)).radius) :
    ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      q.neckRadius ((3 : ℝ) ^ k) ≤ C' * q.neckRadius ((3 : ℝ) ^ (k + 1)) := by
  obtain ⟨C', k₀, h⟩ := hrad
  refine ⟨C', k₀, fun k hk => ?_⟩
  rw [neckRadius_pow_eq_stateRadius S q hobs k,
    neckRadius_pow_eq_stateRadius S q hobs (k + 1)]
  exact h k hk

theorem nrBlockRatio_of_lookahead {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : NNReal} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (q : CutoffParameters)
    (hobs : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (T.toChain.observation n).parameters.neckRadius t)
    (hlook : ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ j : ℕ, k₀ ≤ j →
      (T.block j).radius ≤ C' * (T.lookahead j).rNext) :
    ∃ C' : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      q.neckRadius ((3 : ℝ) ^ k) ≤ C' * q.neckRadius ((3 : ℝ) ^ (k + 1)) := by
  obtain ⟨C', k₀, h⟩ := hlook
  refine nrBlockRatio_of_stateRadii T.toChain q hobs ⟨C', k₀ + 1, fun k hk => ?_⟩
  have h1 := h (k + 1) (by omega)
  rw [← (T.extension (k + 1)).radius_eq] at h1
  exact h1

end DifferentialGeometry.RicciFlow.LongTime
