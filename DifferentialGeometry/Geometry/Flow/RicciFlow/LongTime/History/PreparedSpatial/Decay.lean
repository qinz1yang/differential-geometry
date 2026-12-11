module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
public import DifferentialGeometry.Analysis.Calculus.PrefixCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
public import Mathlib.Topology.Order.MonotoneConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AccuracyDecay

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
universe u

variable {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem state_delta_compat
    (S : PreparedSpatialChain pBase C P g)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (ht : t ≤ Surgery.preparedSpatialHorizon m) :
    (S.state n).parameters.delta t = (S.state m).parameters.delta t := by
  have hElt : ∀ k : ℕ, Surgery.preparedSpatialHorizon k < Surgery.preparedSpatialHorizon (k + 1) := by
    intro k
    cases k with
    | zero => norm_num [Surgery.preparedSpatialHorizon]
    | succ k =>
      change (3 : ℝ) ^ k < (3 : ℝ) ^ (k + 1)
      exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k)
  have hEge : ∀ k : ℕ, (k : ℝ) ≤ Surgery.preparedSpatialHorizon (k + 1) := by
    intro k
    simpa only [Surgery.preparedSpatialHorizon] using (DifferentialGeometry.Analysis.Calculus.nat_lt_three_pow k).le
  have hpast : ∀ k : ℕ, ∀ u : ℝ, u ≤ Surgery.preparedSpatialHorizon k →
      ((S.state (k + 1)).parameters.delta u = (S.state k).parameters.delta u ∧
      (S.state (k + 1)).parameters.neckRadius u = (S.state k).parameters.neckRadius u ∧
      (S.state (k + 1)).parameters.protectedRadius u =
        (S.state k).parameters.protectedRadius u) :=
    fun k u hu => (S.successor k).parameters_past u hu
  exact (DifferentialGeometry.RicciFlow.LongTime.chain_compat Surgery.preparedSpatialHorizon
    hElt (fun k => (S.state k).parameters) hpast m n hmn t ht).1

private theorem diagonal_delta_antitone
    (S : PreparedSpatialChain pBase C P g) :
    AntitoneOn
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta
      (Ici 0) := by
  apply CutoffParameters.diagonal_delta_antitone
  · intro m n hmn t ht
    exact (state_delta_compat S (m + 1) (n + 1) (Nat.add_le_add_right hmn 1)
      t (ht.2.trans (DifferentialGeometry.Analysis.Calculus.nat_lt_three_pow m).le)).symm
  · intro n s hs t ht hst
    exact (S.state (n + 1)).delta_antitone hs.1 ht.1 hst

private theorem diagonal_delta_at_three_pow
    (S : PreparedSpatialChain pBase C P g) (n : ℕ) :
    (CutoffParameters.diagonal (fun k => (S.observation k).parameters)).delta
      ((3 : ℝ) ^ n) = S.accuracy n := by
  have hcast : (((3 : ℕ) ^ n : ℕ) : ℝ) = (3 : ℝ) ^ n := by norm_cast
  have hceil : Nat.ceil ((3 : ℝ) ^ n) = (3 : ℕ) ^ n := by
    rw [← hcast, Nat.ceil_natCast]
  have hindex : n + 1 ≤ (3 : ℕ) ^ n + 1 := by
    have h : n < (3 : ℕ) ^ n := by exact_mod_cast DifferentialGeometry.Analysis.Calculus.nat_lt_three_pow n
    omega
  have hcompat := state_delta_compat S (n + 1) ((3 : ℕ) ^ n + 1)
    hindex ((3 : ℝ) ^ n) le_rfl
  have hafter : Surgery.preparedSpatialHorizon n < (3 : ℝ) ^ n := by
    have hcapacity := (S.state n).native_lt_capacity
    have hhorizon := (S.state n).horizon_affine
    rw [(S.state n).horizon_eq] at hhorizon
    linarith
  change (S.state (Nat.ceil ((3 : ℝ) ^ n) + 1)).parameters.delta
    ((3 : ℝ) ^ n) = S.accuracy n
  rw [hceil, hcompat]
  exact (S.successor n).delta_after _ hafter

theorem diagonal_delta_tendsto
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : PreparedSpatialChain pBase C P g) :
    Filter.Tendsto
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta
      Filter.atTop (nhds (0 : ℝ)) := by
  let q := CutoffParameters.diagonal (fun n => (S.observation n).parameters)
  let f : ℝ → ℝ := fun t => q.delta (max 0 t)
  have hfanti : Antitone f := by
    intro s t hst
    exact diagonal_delta_antitone S (mem_Ici.mpr (le_max_left _ _))
      (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl hst)
  have hfval : ∀ n : ℕ, f ((3 : ℝ) ^ n) = S.accuracy n := by
    intro n
    dsimp only [f]
    rw [max_eq_right (pow_nonneg (by norm_num) n)]
    exact diagonal_delta_at_three_pow S n
  have hden : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfseq : Filter.Tendsto (fun n : ℕ => f ((3 : ℝ) ^ n)) Filter.atTop (nhds (0 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hden ?_ ?_
    · intro n
      change (0 : ℝ) ≤ f ((3 : ℝ) ^ n)
      rw [hfval n]
      exact (S.accuracy_pos n).le
    · intro n
      change f ((3 : ℝ) ^ n) ≤ 1 / ((n : ℝ) + 1)
      rw [hfval n]
      exact (S.accuracy_le n).trans
        (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hf : Filter.Tendsto f Filter.atTop (nhds (0 : ℝ)) :=
    (tendsto_iff_tendsto_subseq_of_antitone hfanti
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3))).mpr (by
        simpa only [Function.comp_def] using hfseq)
  exact hf.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [f]
    rw [max_eq_right ht])

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
