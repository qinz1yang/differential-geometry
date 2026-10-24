import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SuppliesNonempty
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffParameterGluing
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffAccuracyGluingPort
import DifferentialGeometry.Analysis.Calculus.Monotone
import DifferentialGeometry.Analysis.Calculus.PrefixCompatibility

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter

namespace DifferentialGeometry.RicciFlow.LongTime

theorem accuracyDecaySupply_of_small_values {δ : ℝ → ℝ}
    (hanti : AntitoneOn δ (Ici 0))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ δ T < ε) :
    AccuracyDecaySupply δ := by
  have hnonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ max (δ t) 0 := fun t _ => le_max_right _ _
  have hantimax : AntitoneOn (fun t => max (δ t) 0) (Ici (0 : ℝ)) := by
    intro s hs t ht hst
    exact max_le_max (hanti hs ht hst) le_rfl
  have hsmallmax : ∀ ε : ℝ, 0 < ε → ∃ T ∈ Ici (0 : ℝ), max (δ T) 0 < ε := by
    intro ε hε
    obtain ⟨T, hT, hδT⟩ := hsmall ε hε
    exact ⟨T, mem_Ici.2 hT, max_lt hδT hε⟩
  have hlim := DifferentialGeometry.Analysis.tendsto_atTop_zero_of_antitoneOn_of_exists_lt
    hantimax hnonneg hsmallmax
  rw [tendsto_order] at hlim
  refine ⟨hanti, fun ε hε => ?_⟩
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (hlim.2 ε hε)
  exact ⟨B, fun t ht => (le_max_left (δ t) 0).trans_lt (hB t ht.le)⟩

theorem tendsto_of_accuracyDecaySupply {δ : ℝ → ℝ} (hpos : ∀ t, 0 ≤ t → 0 < δ t)
    (hdec : AccuracyDecaySupply δ) : Tendsto δ atTop (nhds 0) := by
  refine DifferentialGeometry.Analysis.tendsto_atTop_zero_of_antitoneOn_of_exists_lt
    hdec.1 (fun t ht => (hpos t ht).le) ?_
  intro ε hε
  obtain ⟨B, hB⟩ := hdec.2 ε hε
  have h0 : (0 : ℝ) ≤ max B 0 + 1 := by linarith [le_max_right B 0]
  have hBlt : B < max B 0 + 1 := by linarith [le_max_left B 0]
  exact ⟨max B 0 + 1, ⟨h0, hB (max B 0 + 1) hBlt⟩⟩

theorem chain_compat (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (ht : t ≤ E m) :
    (L n).delta t = (L m).delta t ∧ (L n).neckRadius t = (L m).neckRadius t ∧
      (L n).protectedRadius t = (L m).protectedRadius t :=
  ⟨DifferentialGeometry.Analysis.Calculus.PrefixCompatible.eq_of_le_of_le
      (E := E) (L := fun k => (L k).delta) hElt
      (fun k u hu => (hpast k u hu).1) hmn ht,
    DifferentialGeometry.Analysis.Calculus.PrefixCompatible.eq_of_le_of_le
      (E := E) (L := fun k => (L k).neckRadius) hElt
      (fun k u hu => (hpast k u hu).2.1) hmn ht,
    DifferentialGeometry.Analysis.Calculus.PrefixCompatible.eq_of_le_of_le
      (E := E) (L := fun k => (L k).protectedRadius) hElt
      (fun k u hu => (hpast k u hu).2.2) hmn ht⟩

theorem chain_diagonal_compat (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (m : ℝ)) :
    (L (m + 1)).delta t = (L (n + 1)).delta t ∧
      (L (m + 1)).neckRadius t = (L (n + 1)).neckRadius t ∧
      (L (m + 1)).protectedRadius t = (L (n + 1)).protectedRadius t := by
  have h := chain_compat E hElt L hpast (m + 1) (n + 1) (Nat.add_le_add_right hmn 1) t
    (ht.2.trans (hEge m))
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem chain_diagonal_delta_antitone (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (hanti : ∀ n : ℕ, AntitoneOn (L n).delta (Ici 0)) :
    AntitoneOn (CutoffParameters.diagonal fun n => L (n + 1)).delta (Ici 0) :=
  DifferentialGeometry.Analysis.Calculus.antitoneOn_diagonal
    (fun m n hmn t ht => (chain_diagonal_compat E hElt hEge L hpast m n hmn t ht).1)
    (fun n _s hs _t ht hst => hanti (n + 1) hs.1 ht.1 hst)

theorem chain_diagonal_delta_at_E (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (a : ℕ → ℝ) (hafter : ∀ n : ℕ, ∀ t : ℝ, E n < t → (L (n + 1)).delta t = a n)
    (n : ℕ) :
    (CutoffParameters.diagonal fun k => L (k + 1)).delta (E (n + 1)) = a n := by
  have hnat : n ≤ Nat.ceil (E (n + 1)) := by
    have h : (n : ℝ) ≤ (Nat.ceil (E (n + 1)) : ℝ) := (hEge n).trans (Nat.le_ceil _)
    exact_mod_cast h
  have hcompat := chain_compat E hElt L hpast (n + 1) (Nat.ceil (E (n + 1)) + 1)
    (Nat.add_le_add_right hnat 1) (E (n + 1)) le_rfl
  change (L (Nat.ceil (E (n + 1)) + 1)).delta (E (n + 1)) = a n
  rw [hcompat.1]
  exact hafter n _ (hElt n)

theorem chain_accuracy_small_values (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (a : ℕ → ℝ) (hafter : ∀ n : ℕ, ∀ t : ℝ, E n < t → (L (n + 1)).delta t = a n)
    (ha : ∀ n : ℕ, a n ≤ 1 / ((n : ℝ) + 2)) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧
      (CutoffParameters.diagonal fun k => L (k + 1)).delta T < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨E (n + 1), (Nat.cast_nonneg n).trans (hEge n), ?_⟩
  rw [chain_diagonal_delta_at_E E hElt hEge L hpast a hafter n]
  calc a n ≤ 1 / ((n : ℝ) + 2) := ha n
    _ ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    _ < ε := hn

theorem chain_q_eq_diagonal (L : ℕ → CutoffParameters) (q : CutoffParameters)
    (hq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.delta t = (L (n + 1)).delta t)
    {t : ℝ} (ht : 0 ≤ t) :
    q.delta t = (CutoffParameters.diagonal fun k => L (k + 1)).delta t :=
  hq (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩

theorem accuracyDecay_of_chain (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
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
    AntitoneOn q.delta (Ici 0) ∧ Tendsto q.delta atTop (nhds 0) ∧
      AccuracyDecaySupply q.delta := by
  have hD := chain_diagonal_delta_antitone E hElt hEge L hpast hanti
  have hsmall := chain_accuracy_small_values E hElt hEge L hpast a hafter ha
  have hDdec := accuracyDecaySupply_of_small_values hD hsmall
  have hDlim := tendsto_of_accuracyDecaySupply
    (CutoffParameters.diagonal fun k => L (k + 1)).delta_pos hDdec
  have hqanti : AntitoneOn q.delta (Ici 0) := by
    intro s hs t ht hst
    rw [chain_q_eq_diagonal L q hq ht, chain_q_eq_diagonal L q hq hs]
    exact hD hs ht hst
  have hqlim : Tendsto q.delta atTop (nhds 0) := by
    refine hDlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (chain_q_eq_diagonal L q hq ht).symm
  exact ⟨hqanti, hqlim, accuracyDecaySupply_of_tendsto hqanti hqlim⟩

def stepChainDelta (n : ℕ) (t : ℝ) : ℝ := 1 / (((min (Nat.ceil t) n : ℕ) : ℝ) + 2)

def stepChain (n : ℕ) : CutoffParameters :=
  { sampleParameters with
    delta := stepChainDelta n
    delta_pos := fun t _ => by
      unfold stepChainDelta
      positivity
    delta_lt_one := fun t _ => by
      unfold stepChainDelta
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ ((min (Nat.ceil t) n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith }

theorem stepChain_past (n : ℕ) (t : ℝ) (ht : t ≤ (n : ℝ)) :
    (stepChain (n + 1)).delta t = (stepChain n).delta t ∧
      (stepChain (n + 1)).neckRadius t = (stepChain n).neckRadius t ∧
      (stepChain (n + 1)).protectedRadius t = (stepChain n).protectedRadius t := by
  refine ⟨?_, rfl, rfl⟩
  have hc : Nat.ceil t ≤ n := Nat.ceil_le.2 ht
  change 1 / (((min (Nat.ceil t) (n + 1) : ℕ) : ℝ) + 2) = 1 / (((min (Nat.ceil t) n : ℕ) : ℝ) + 2)
  rw [min_eq_left (hc.trans (Nat.le_succ n)), min_eq_left hc]

theorem stepChain_antitone (n : ℕ) : AntitoneOn (stepChain n).delta (Ici 0) := by
  intro s _ t _ hst
  change 1 / (((min (Nat.ceil t) n : ℕ) : ℝ) + 2) ≤ 1 / (((min (Nat.ceil s) n : ℕ) : ℝ) + 2)
  have hnat : min (Nat.ceil s) n ≤ min (Nat.ceil t) n := min_le_min_right n (Nat.ceil_mono hst)
  have hcast : ((min (Nat.ceil s) n : ℕ) : ℝ) ≤ ((min (Nat.ceil t) n : ℕ) : ℝ) :=
    Nat.cast_le.2 hnat
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem stepChain_after (n : ℕ) (t : ℝ) (ht : (n : ℝ) < t) :
    (stepChain (n + 1)).delta t = 1 / ((n : ℝ) + 3) := by
  have hc : n < Nat.ceil t := Nat.lt_ceil.2 ht
  change 1 / (((min (Nat.ceil t) (n + 1) : ℕ) : ℝ) + 2) = 1 / ((n : ℝ) + 3)
  rw [min_eq_right (Nat.succ_le_of_lt hc)]
  push_cast
  ring_nf

theorem stepChain_accuracyDecay :
    AntitoneOn (CutoffParameters.diagonal fun n => stepChain (n + 1)).delta (Ici 0) ∧
      Tendsto (CutoffParameters.diagonal fun n => stepChain (n + 1)).delta atTop (nhds 0) ∧
      AccuracyDecaySupply
        (CutoffParameters.diagonal fun n => stepChain (n + 1)).delta :=
  accuracyDecay_of_chain (fun n => (n : ℝ)) (fun n => by simp)
    (fun n => by simp) stepChain stepChain_past stepChain_antitone
    (fun n => 1 / ((n : ℝ) + 3)) (fun n t ht => stepChain_after n t ht)
    (fun n => one_div_le_one_div_of_le (by positivity) (by linarith))
    _ (fun n t ht =>
      (CutoffParameters.diagonal_eq_on_prefix (fun k => stepChain (k + 1))
        (fun m n hmn t ht =>
          chain_diagonal_compat (fun n => (n : ℝ)) (fun n => by simp) (fun n => by simp)
            stepChain stepChain_past m n hmn t ht) n ht).1)

end DifferentialGeometry.RicciFlow.LongTime
