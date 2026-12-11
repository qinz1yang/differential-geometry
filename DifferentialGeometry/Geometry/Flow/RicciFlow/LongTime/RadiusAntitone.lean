module

public import DifferentialGeometry.Analysis.SpecialFunctions.Sqrt.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AccuracyDecay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology Set Filter

namespace DifferentialGeometry.RicciFlow.LongTime

theorem radiusAntitoneSupply_diagonal (p : ℕ → CutoffParameters)
    (hcompat : ∀ m n : ℕ, m ≤ n → ∀ t ∈ Icc (0 : ℝ) (m : ℝ),
      (p m).neckRadius t = (p n).neckRadius t)
    (hanti : ∀ n : ℕ, AntitoneOn (p n).neckRadius (Icc (0 : ℝ) (n : ℝ))) :
    RadiusAntitoneSupply (CutoffParameters.diagonal p) :=
  CutoffParameters.diagonal_neckRadius_antitone p hcompat hanti

theorem radiusAntitoneSupply_spliceAfter (p q : CutoffParameters) (T : ℝ)
    (hp : AntitoneOn p.neckRadius (Icc 0 T)) (hq : AntitoneOn q.neckRadius (Ici T))
    (hjoin : q.neckRadius T ≤ p.neckRadius T) :
    RadiusAntitoneSupply (p.spliceAfter q T) :=
  CutoffParameters.spliceAfter_neckRadius_antitone p q T hp hq hjoin

theorem radiusAntitoneSupply_congr {q q' : CutoffParameters}
    (heq : ∀ t : ℝ, 0 ≤ t → q.neckRadius t = q'.neckRadius t)
    (h : RadiusAntitoneSupply q') : RadiusAntitoneSupply q := by
  intro s hs t ht hst
  rw [heq t ht, heq s hs]
  exact h hs ht hst

theorem chain_diagonal_radius_antitone (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (hradius : ∀ n : ℕ, AntitoneOn (L n).neckRadius (Ici 0)) :
    RadiusAntitoneSupply (CutoffParameters.diagonal fun n => L (n + 1)) :=
  radiusAntitoneSupply_diagonal _
    (fun m n hmn t ht =>
      (chain_diagonal_compat E hElt hEge L hpast m n hmn t ht).2.1)
    (fun n _ hs _ ht hst => hradius (n + 1) hs.1 ht.1 hst)

theorem radiusAntitone_of_chain (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (hradius : ∀ n : ℕ, AntitoneOn (L n).neckRadius (Ici 0))
    (q : CutoffParameters)
    (hq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.neckRadius t = (L (n + 1)).neckRadius t) :
    RadiusAntitoneSupply q :=
  radiusAntitoneSupply_congr
    (q' := CutoffParameters.diagonal fun n => L (n + 1))
    (fun t ht => hq (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩)
    (chain_diagonal_radius_antitone E hElt hEge L hpast hradius)

theorem antitone_delta_and_neckRadius_of_chain (E : ℕ → ℝ) (hElt : ∀ n, E n < E (n + 1))
    (hEge : ∀ n : ℕ, (n : ℝ) ≤ E (n + 1)) (L : ℕ → CutoffParameters)
    (hpast : ∀ n : ℕ, ∀ t : ℝ, t ≤ E n →
      (L (n + 1)).delta t = (L n).delta t ∧
      (L (n + 1)).neckRadius t = (L n).neckRadius t ∧
      (L (n + 1)).protectedRadius t = (L n).protectedRadius t)
    (hanti : ∀ n : ℕ, AntitoneOn (L n).delta (Ici 0))
    (hradius : ∀ n : ℕ, AntitoneOn (L n).neckRadius (Ici 0))
    (a : ℕ → ℝ) (hafter : ∀ n : ℕ, ∀ t : ℝ, E n < t → (L (n + 1)).delta t = a n)
    (ha : ∀ n : ℕ, a n ≤ 1 / ((n : ℝ) + 2))
    (q : CutoffParameters)
    (hqδ : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.delta t = (L (n + 1)).delta t)
    (hqρ : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.neckRadius t = (L (n + 1)).neckRadius t) :
    AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      Tendsto q.delta atTop (nhds 0) ∧ AccuracyDecaySupply q.delta ∧
      RadiusAntitoneSupply q := by
  obtain ⟨h1, h2, h3⟩ := accuracyDecay_of_chain E hElt hEge L hpast hanti a hafter ha q hqδ
  have h4 := radiusAntitone_of_chain E hElt hEge L hpast hradius q hqρ
  exact ⟨h1, h4, h2, h3, h4⟩

theorem stepChain_radius_antitone (n : ℕ) :
    AntitoneOn (stepChain n).neckRadius (Ici 0) := by
  intro s hs t _ hst
  simp only [mem_Ici] at hs
  change 1 / (t + 1) ≤ 1 / (s + 1)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem stepChain_accuracy_and_radius :
    AccuracyDecaySupply (CutoffParameters.diagonal fun n => stepChain (n + 1)).delta ∧
      RadiusAntitoneSupply (CutoffParameters.diagonal fun n => stepChain (n + 1)) := by
  have hcompat := fun (m n : ℕ) (hmn : m ≤ n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (m : ℝ)) =>
    chain_diagonal_compat (fun n => (n : ℝ)) (fun n => by simp) (fun n => by simp)
      stepChain stepChain_past m n hmn t ht
  have h := antitone_delta_and_neckRadius_of_chain (fun n => (n : ℝ)) (fun n => by simp) (fun n => by simp)
    stepChain stepChain_past stepChain_antitone
    stepChain_radius_antitone (fun n => 1 / ((n : ℝ) + 3))
    (fun n t ht => stepChain_after n t ht)
    (fun n => one_div_le_one_div_of_le (by positivity) (by linarith))
    (CutoffParameters.diagonal fun n => stepChain (n + 1))
    (fun n t ht => (CutoffParameters.diagonal_eq_on_prefix _ hcompat n ht).1)
    (fun n t ht => (CutoffParameters.diagonal_eq_on_prefix _ hcompat n ht).2.1)
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

end DifferentialGeometry.RicciFlow.LongTime

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry
  DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem radius_le_neck_on_bounded_time
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {b r t U : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (htU : t ≤ U)
    (hscale : r ≤ b * Real.sqrt t) (hcap : b * Real.sqrt U ≤ Hp.parameters.neckRadius U) :
    r ≤ Hp.parameters.neckRadius t := by
  calc r ≤ b * Real.sqrt t := hscale
    _ ≤ b * Real.sqrt U := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htU) hb
    _ ≤ Hp.parameters.neckRadius U := hcap
    _ ≤ Hp.parameters.neckRadius t := Hp.radius_antitone ht (ht.trans htU) htU

end DifferentialGeometry.RicciFlow.LongTime
