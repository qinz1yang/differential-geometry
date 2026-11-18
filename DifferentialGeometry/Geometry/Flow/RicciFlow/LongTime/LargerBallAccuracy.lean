module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AccuracyDecay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
public import DifferentialGeometry.Analysis.Calculus.QuarterLag
import all Mathlib.Data.Nat.Find

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter

namespace DifferentialGeometry.RicciFlow.LongTime

theorem diagonalAccuracy_eq (δ : ℝ → ℝ) (A t : ℝ) :
    diagonalAccuracy δ A t = 2 * δ (max 0 (A / 4)) := rfl

theorem largerBallAccuracy_of_chain (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (hanti : ∀ n : ℕ, AntitoneOn (L n).delta (Ici 0))
    (a : ℕ → ℝ) (hafter : ∀ n : ℕ, ∀ t : ℝ, E n < t → (L (n + 1)).delta t = a n)
    (ha : ∀ n : ℕ, a n ≤ 1 / ((n : ℝ) + 2))
    (q : CutoffParameters)
    (hq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.delta t = (L (n + 1)).delta t) :
    LargerBallAccuracySupply q.delta (diagonalAccuracy q.delta) :=
  largerBallAccuracySupply_diagonal q
    (accuracyDecay_of_chain E hElt hEge L hpast hanti a hafter ha q hq).1

theorem eligibility_of_quarterLag {δ : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < δ t)
    (hanti : AntitoneOn δ (Ici 0)) (hlag : ∀ s : ℝ, 0 ≤ s → δ (3 * max 1 s) ≤ δ s / 4)
    (A s : ℝ) (hs : 0 ≤ s) (hsmall : δ s < diagonalAccuracy δ A s) :
    A < 12 * max 1 s :=
  DifferentialGeometry.Analysis.Calculus.lt_twelve_mul_max_one_of_quarterLag
    hpos hanti hlag hs (by simpa only [diagonalAccuracy] using hsmall)


theorem preparedSpatialHorizon_lt_succ (n : ℕ) : DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n < DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon (n + 1) := by
  cases n with
  | zero => norm_num [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon]
  | succ k =>
    change (3 : ℝ) ^ k < (3 : ℝ) ^ (k + 1)
    exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self k)

theorem clock3_ge (n : ℕ) : (n : ℝ) ≤ DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon (n + 1) :=
  (DifferentialGeometry.Analysis.Calculus.nat_lt_three_pow n).le

theorem chain_diagonal_delta_block (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (a : ℕ → ℝ) (hafter : ∀ n : ℕ, ∀ t : ℝ, E n < t → (L (n + 1)).delta t = a n)
    (n : ℕ) {s : ℝ} (hs1 : E n < s) (hs2 : s ≤ E (n + 1)) :
    (CutoffParameters.diagonal fun k => L (k + 1)).delta s = a n := by
  have hsm : s ≤ E (Nat.ceil s + 1) := (Nat.le_ceil s).trans (hEge (Nat.ceil s))
  have h1 := chain_compat E hElt L hpast (Nat.ceil s + 1) (max (n + 1) (Nat.ceil s + 1))
    (le_max_right _ _) s hsm
  have h2 := chain_compat E hElt L hpast (n + 1) (max (n + 1) (Nat.ceil s + 1))
    (le_max_left _ _) s hs2
  change (L (Nat.ceil s + 1)).delta s = a n
  rw [← h1.1, h2.1]
  exact hafter n s hs1

theorem chain_quarter_lag (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (hanti : ∀ n : ℕ, AntitoneOn (L n).delta (Ici 0))
    (a : ℕ → ℝ) (hafter : ∀ n : ℕ, ∀ t : ℝ, DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n < t → (L (n + 1)).delta t = a n)
    (hdrop : ∀ n : ℕ, a (n + 1) ≤ a n / 4) (s : ℝ) (hs : 0 ≤ s) :
    (CutoffParameters.diagonal fun k => L (k + 1)).delta (3 * max 1 s) ≤
      (CutoffParameters.diagonal fun k => L (k + 1)).delta s / 4 := by
  have hD := chain_diagonal_delta_antitone DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon preparedSpatialHorizon_lt_succ clock3_ge L
    hpast hanti
  have hblock := fun (n : ℕ) (s : ℝ) (h1 : DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n < s) (h2 : s ≤ DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon (n + 1)) =>
    chain_diagonal_delta_block DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon preparedSpatialHorizon_lt_succ clock3_ge L hpast a
      hafter n h1 h2
  by_cases hs1 : s ≤ 1
  · have hmax : max 1 s = 1 := max_eq_left hs1
    have h3 := hblock 1 3 (by norm_num [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon]) (by norm_num [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon])
    have h1' := hblock 0 1 (by norm_num [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon]) (by norm_num [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon])
    have hle := hD (mem_Ici.2 hs) (mem_Ici.2 (zero_le_one)) hs1
    have hd := hdrop 0
    rw [hmax, mul_one, h3]
    linarith
  · have hs1' : 1 < s := lt_of_not_ge hs1
    have hex : ∃ n : ℕ, s ≤ (3 : ℝ) ^ n :=
      ⟨Nat.ceil s, (Nat.le_ceil s).trans (DifferentialGeometry.Analysis.Calculus.nat_lt_three_pow _).le⟩
    obtain ⟨n, hn, hmin⟩ : ∃ n : ℕ, s ≤ (3 : ℝ) ^ n ∧ ∀ m : ℕ, m < n → ¬ s ≤ (3 : ℝ) ^ m :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    cases n with
    | zero =>
      rw [pow_zero] at hn
      exact absurd hs1' (not_lt.2 hn)
    | succ k =>
      have hlow : (3 : ℝ) ^ k < s := lt_of_not_ge (hmin k (Nat.lt_succ_self k))
      have hmax : max 1 s = s := max_eq_right hs1'.le
      have hsrc := hblock (k + 1) s (by simpa only [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon] using hlow)
        (by simpa only [DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon] using hn)
      have htgt := hblock (k + 2) (3 * s)
        (by
          change (3 : ℝ) ^ (k + 1) < 3 * s
          rw [pow_succ]
          linarith)
        (by
          change 3 * s ≤ (3 : ℝ) ^ (k + 1 + 1)
          rw [pow_succ _ (k + 1)]
          linarith)
      have hd := hdrop (k + 1)
      rw [hmax, htgt, hsrc]
      linarith

theorem chain_eligibility (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (hanti : ∀ n : ℕ, AntitoneOn (L n).delta (Ici 0))
    (a : ℕ → ℝ) (hafter : ∀ n : ℕ, ∀ t : ℝ, DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n < t → (L (n + 1)).delta t = a n)
    (hdrop : ∀ n : ℕ, a (n + 1) ≤ a n / 4)
    (q : CutoffParameters)
    (hq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.delta t = (L (n + 1)).delta t)
    (A s : ℝ) (hs : 0 ≤ s) (hsmall : q.delta s < diagonalAccuracy q.delta A s) :
    A < 12 * max 1 s := by
  have hD := chain_diagonal_delta_antitone DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon preparedSpatialHorizon_lt_succ clock3_ge L
    hpast hanti
  have hqeq := fun (t : ℝ) (ht : 0 ≤ t) => chain_q_eq_diagonal L q hq ht
  have hqanti : AntitoneOn q.delta (Ici 0) := by
    intro s' hs' t' ht' hst'
    rw [hqeq t' ht', hqeq s' hs']
    exact hD hs' ht' hst'
  refine eligibility_of_quarterLag q.delta_pos hqanti (fun s' hs' => ?_) A s hs hsmall
  have hnn : 0 ≤ 3 * max 1 s' := by
    have : (1 : ℝ) ≤ max 1 s' := le_max_left 1 s'
    linarith
  rw [hqeq _ hnn, hqeq _ hs']
  exact chain_quarter_lag L hpast hanti a hafter hdrop s' hs'

theorem largerBallAccuracySupply_diagonal_stepChain :
    LargerBallAccuracySupply
      (CutoffParameters.diagonal fun n => stepChain (n + 1)).delta
      (diagonalAccuracy (CutoffParameters.diagonal fun n => stepChain (n + 1)).delta) :=
  largerBallAccuracySupply_diagonal _ stepChain_accuracyDecay.1

def quadParameters : CutoffParameters :=
  { sampleParameters with
    delta := fun t => 1 / (2 * (t + 1) ^ 2)
    delta_pos := fun t ht => by positivity
    delta_lt_one := fun t ht => by
      rw [div_lt_one (by positivity)]
      nlinarith }

theorem quadParameters_antitone : AntitoneOn quadParameters.delta (Ici 0) := by
  intro s hs t _ hst
  simp only [mem_Ici] at hs
  change 1 / (2 * (t + 1) ^ 2) ≤ 1 / (2 * (s + 1) ^ 2)
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem quadParameters_quarterLag (s : ℝ) (hs : 0 ≤ s) :
    quadParameters.delta (3 * max 1 s) ≤ quadParameters.delta s / 4 := by
  have hm1 : 1 ≤ max 1 s := le_max_left 1 s
  have hms : s ≤ max 1 s := le_max_right 1 s
  change 1 / (2 * (3 * max 1 s + 1) ^ 2) ≤ 1 / (2 * (s + 1) ^ 2) / 4
  rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
  nlinarith

theorem quadParameters_eligibility (A s : ℝ) (hs : 0 ≤ s)
    (hsmall : quadParameters.delta s <
      diagonalAccuracy quadParameters.delta A s) :
    A < 12 * max 1 s :=
  DifferentialGeometry.Analysis.Calculus.lt_twelve_mul_max_one_of_quarterLag
    quadParameters.delta_pos quadParameters_antitone
    quadParameters_quarterLag hs (by simpa only [diagonalAccuracy] using hsmall)

end DifferentialGeometry.RicciFlow.LongTime
