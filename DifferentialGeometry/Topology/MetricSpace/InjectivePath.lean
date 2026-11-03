module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set Metric

namespace DifferentialGeometry.Topology

private theorem exists_pos_le_dist_of_injOn_aux {X : Type*} [PseudoMetricSpace X]
    [T0Space X] {p : ℝ → X} {a b η : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hinj : InjOn p (Icc a b)) (hη : 0 < η) :
    ∃ κ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s + η ≤ t → κ ≤ dist (p t) (p s) := by
  let K : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc a b) ∩ {q | q.1 + η ≤ q.2}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (continuous_fst.add continuous_const) continuous_snd)
  have hcont : ContinuousOn (fun q : ℝ × ℝ => dist (p q.2) (p q.1)) K := by
    have hpair : ContinuousOn (fun q : ℝ × ℝ => (p q.2, p q.1)) K :=
      ((hp.comp continuousOn_snd (fun q hq => hq.1.2)).prodMk
        (hp.comp continuousOn_fst (fun q hq => hq.1.1)))
    exact continuous_dist.comp_continuousOn hpair
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun s hs t ht hst => ?_⟩
    have : (s, t) ∈ K := ⟨⟨hs, ht⟩, hst⟩
    rw [hKe] at this
    exact this.elim
  obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hKne hcont
  refine ⟨dist (p q.2) (p q.1), ?_, fun s hs t ht hst =>
    isMinOn_iff.mp hmin (s, t) ⟨⟨hs, ht⟩, hst⟩⟩
  have hpos : 0 < dist (p q.2) (p q.1) := by
    refine lt_of_le_of_ne dist_nonneg ?_
    intro hzero
    have heq : p q.2 = p q.1 := (Metric.inseparable_iff.2 hzero.symm).eq
    have hlt : q.1 + η ≤ q.2 := hq.2
    have := hinj hq.1.2 hq.1.1 heq
    linarith
  exact hpos

theorem exists_pos_le_dist_of_injOn {X : Type*} [PseudoMetricSpace X] [T0Space X]
    {p : ℝ → X} {a b η : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hinj : InjOn p (Icc a b)) (hη : 0 < η) :
    ∃ κ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s + η ≤ t → κ ≤ dist (p t) (p s) :=
  exists_pos_le_dist_of_injOn_aux hp hinj hη

end DifferentialGeometry.Topology

private theorem injOn_of_near_injOn_aux {X : Type*} [PseudoMetricSpace X] {p γ : ℝ → X}
    {a b η κ : ℝ}
    (hκ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s + η ≤ t → κ ≤ dist (p t) (p s))
    (hclose : ∀ t ∈ Icc a b, dist (γ t) (p t) < κ / 2)
    (hloc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → t < s + η → γ s ≠ γ t) :
    InjOn γ (Icc a b) := by
  have hkey : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → γ s ≠ γ t := by
    intro s hs t ht hst heq
    rcases lt_or_ge t (s + η) with hshort | hlong
    · exact hloc s hs t ht hst hshort heq
    · have h1 := hκ s hs t ht hlong
      have h2 := hclose s hs
      have h3 := hclose t ht
      have htri : dist (p t) (p s) ≤ dist (γ t) (p t) + dist (γ s) (p s) := by
        calc
          dist (p t) (p s) ≤ dist (p t) (γ s) + dist (γ s) (p s) := dist_triangle _ _ _
          _ = dist (p t) (γ t) + dist (γ s) (p s) := by rw [heq]
          _ = dist (γ t) (p t) + dist (γ s) (p s) := by rw [dist_comm (p t) (γ t)]
      linarith
  intro s hs t ht heq
  rcases lt_trichotomy s t with hlt | hst | hgt
  · exact (hkey s hs t ht hlt heq).elim
  · exact hst
  · exact (hkey t ht s hs hgt heq.symm).elim

theorem injOn_of_near_injOn {X : Type*} [PseudoMetricSpace X] {p γ : ℝ → X} {a b η κ : ℝ}
    (hκ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s + η ≤ t → κ ≤ dist (p t) (p s))
    (hclose : ∀ t ∈ Icc a b, dist (γ t) (p t) < κ / 2)
    (hloc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → t < s + η → γ s ≠ γ t) :
    InjOn γ (Icc a b) :=
  injOn_of_near_injOn_aux hκ hclose hloc
