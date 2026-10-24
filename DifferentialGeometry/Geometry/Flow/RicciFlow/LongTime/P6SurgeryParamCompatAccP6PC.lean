import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6SurgeryParamCompatP6PC
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffAccuracyGluingPort
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Chain

variable {pBase : CutoffParameters} {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem state_delta_compat (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (ht : t ≤ DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon m) :
    (S.state n).parameters.delta t = (S.state m).parameters.delta t := by
  have hclock : Monotone DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon := by
    apply monotone_nat_of_le_succ
    intro k
    have h := (S.successor k).initial_prefix.1.horizon_le
    change (S.state k).history.horizon ≤ (S.state (k + 1)).history.horizon at h
    simpa only [(S.state k).horizon_eq, (S.state (k + 1)).horizon_eq] using h
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    exact ((S.successor n).parameters_past t (ht.trans (hclock hmn))).1.trans ih

theorem diagonal_delta_antitone (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g) :
    AntitoneOn (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta
      (Ici 0) := by
  apply CutoffParameters.diagonal_delta_antitone
  · intro m n hmn t ht
    exact (state_delta_compat S (m + 1) (n + 1) (Nat.add_le_add_right hmn 1)
      t (ht.2.trans (DifferentialGeometry.RicciFlow.Surgery.nat_lt_three_pow m).le)).symm
  · intro n s hs t ht hst
    exact (S.state (n + 1)).delta_antitone hs.1 ht.1 hst

theorem diagonal_delta_activation (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g)
    (k : ℕ) :
    (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta
      ((5 / 6 : ℝ) * 3 ^ k) = S.accuracy k := by
  have hp : (0 : ℝ) < 3 ^ k := pow_pos (by norm_num) k
  have hk := nat_le_activation k
  have hidx : k + 1 ≤ Nat.ceil ((5 / 6 : ℝ) * 3 ^ k) + 1 := by
    have h : k ≤ Nat.ceil ((5 / 6 : ℝ) * 3 ^ k) := by exact_mod_cast hk.trans (Nat.le_ceil _)
    omega
  have hle : (5 / 6 : ℝ) * 3 ^ k ≤ DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon (k + 1) := by
    change (5 / 6 : ℝ) * 3 ^ k ≤ 3 ^ k
    linarith
  have hafter : DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon k < (5 / 6 : ℝ) * 3 ^ k := by
    cases k with
    | zero =>
      change (0 : ℝ) < (5 / 6 : ℝ) * 3 ^ 0
      norm_num
    | succ j =>
      have hj : (0 : ℝ) < 3 ^ j := pow_pos (by norm_num) j
      change (3 : ℝ) ^ j < (5 / 6 : ℝ) * 3 ^ (j + 1)
      rw [pow_succ]
      linarith
  change (S.state (Nat.ceil ((5 / 6 : ℝ) * 3 ^ k) + 1)).parameters.delta ((5 / 6 : ℝ) * 3 ^ k) =
    S.accuracy k
  rw [state_delta_compat S (k + 1) _ hidx _ hle]
  exact (S.successor k).delta_after _ hafter

theorem paramCompat_of_chain_accuracy (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ3 : θ ≤ 3)
    (h0 : (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta 0 *
      (S.state 0).radius ≤ (S.state 1).radius)
    (hacc : ∀ k, S.accuracy k * (S.state (k + 1)).radius ≤ (S.state (k + 2)).radius) :
    SurgeryParamCompat
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)) θ := by
  refine paramCompat_of_chain S hθ0 hθ3 fun j x hx0 _ hleft => ?_
  have hanti := diagonal_delta_antitone S
  cases j with
  | zero =>
    have h := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx0) hx0
    exact (mul_le_mul_of_nonneg_right h (S.state 0).radius_pos.le).trans h0
  | succ k =>
    have hk := hleft k (Nat.lt_succ_self k)
    have hp : (0 : ℝ) ≤ (5 / 6 : ℝ) * 3 ^ k := by positivity
    have h := hanti (mem_Ici.mpr hp) (mem_Ici.mpr hx0) hk.le
    rw [diagonal_delta_activation S k] at h
    exact (mul_le_mul_of_nonneg_right h (S.state (k + 1)).radius_pos.le).trans (hacc k)

theorem hscale_of_chain_accuracy (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g)
    {H : ObservedHistory.{u}} {θ T₀ a Tn R r Qb : ℝ} (hθ0 : 0 ≤ θ) (hθ3 : θ ≤ 3)
    (h0 : (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta 0 *
      (S.state 0).radius ≤ (S.state 1).radius)
    (hacc : ∀ k, S.accuracy k * (S.state (k + 1)).radius ≤ (S.state (k + 2)).radius)
    (records : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ →
      GeometricCutoffRecord H e (CutoffParameters.diagonal (fun n => (S.observation n).parameters)))
    (hTn0 : 0 ≤ Tn) (hwin : Tn ≤ θ * a)
    (hTn : R ≤ ((CutoffParameters.diagonal
      (fun n => (S.observation n).parameters)).neckRadius Tn ^ 2)⁻¹)
    (hδ : ∀ e : Fin H.eventCount, T₀ ≤ H.time e.succ → a < H.time e.succ →
      (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).recenterConstant *
          (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta
            (H.time e.succ) ≤ 1 / 2 ∧
        8 * Qb * (CutoffParameters.diagonal (fun n => (S.observation n).parameters)).delta
          (H.time e.succ) ^ 2 ≤ 1)
    (h3 : 3 / r ^ 2 ≤ 2 * (Qb * R)) (hQb : 0 ≤ Qb) :
    ∀ (e : Fin H.eventCount) (he : T₀ ≤ H.time e.succ) b, a < H.time e.succ →
      2 * max (3 / r ^ 2) (2 * (Qb * R)) < ((records e he).static b).neck.scale :=
  hscale_of_paramCompat records (paramCompat_of_chain_accuracy S hθ0 hθ3 h0 hacc) hθ0
    hTn0 hwin hTn hδ h3 hQb

end Chain

end DifferentialGeometry.RicciFlow.Surgery.Topology
