import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ReservedCanonical
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.Order.IntervalContinuation

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

def ReservedBefore (ε C1 C2 ν q t₀ : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), t ∈ Ioo a t₀ → q < G.flow.scalar t y →
    Nonempty (ReservedCanonicalWitness (G.flow.base.metric t) ε C1 C2 ν y)

def ReservedOn (ε C1 C2 ν q t₀ η : ℝ) : Prop :=
  ∀ (y : P.Carrier) (t : ℝ), a < t → t₀ ≤ t → t < t₀+η → t < s →
    q < G.flow.scalar t y →
    Nonempty (ReservedCanonicalWitness (G.flow.base.metric t) ε C1 C2 ν y)

theorem reservedBefore_start (ε C1 C2 ν q : ℝ) : ReservedBefore G ε C1 C2 ν q a := by
  intro y t ht
  exact (not_lt_of_ge ht.1.le ht.2).elim

theorem reservedBefore_forget {ε C1 C2 ν q t₀ : ℝ}
    (h : ReservedBefore G ε C1 C2 ν q t₀) : G.SpatiallyCanonicalBefore ε C1 C2 q t₀ := by
  intro y t ht hq
  obtain ⟨V⟩ := h y t ht hq
  exact ⟨V.witness,V.cap_neck⟩

theorem canonicalBefore_end_of_continuation_reserved {ε C1 C2 C1s C2s qcan qs τmin : ℝ}
    {ν : ℝ} {Ctime Cgrad : ℝ≥0} (N : ℝ → Prop)
    (hN : ∀ t₀ ∈ Ioo a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      ReservedBefore G ε C1s C2s ν qs t₀ → N t₀)
    (hNa : N a)
    (hcont : ∀ t₀ ∈ Ico a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      ReservedBefore G ε C1s C2s ν qs t₀ → N t₀ →
      ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧ G.GradientBoundOn Cgrad qcan t₀ η ∧
        G.CanonicalOn ε C1 C2 qcan τmin t₀ η ∧ ReservedOn G ε C1s C2s ν qs t₀ η) :
    G.CanonicalBefore ε C1 C2 qcan τmin s ∧ G.DerivativeBoundBefore Ctime qcan s ∧
      G.GradientBoundBefore Cgrad qcan s ∧ ReservedBefore G ε C1s C2s ν qs s := by
  let Q : ℝ → Prop := fun t =>
    G.CanonicalBefore ε C1 C2 qcan τmin t ∧
    G.DerivativeBoundBefore Ctime qcan t ∧
    G.GradientBoundBefore Cgrad qcan t ∧
    ReservedBefore G ε C1s C2s ν qs t
  have hQa : Q a :=
    ⟨G.canonicalBefore_start ε C1 C2 qcan τmin,
      G.derivativeBoundBefore_start Ctime qcan,
      G.gradientBoundBefore_start Cgrad qcan,
      reservedBefore_start G ε C1s C2s ν qs⟩
  have hleft : ∀ t ∈ Icc a s, (∀ u, a ≤ u → u < t → Q u) → Q t := by
    intro t ht hprev
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y q hq hqcan hτ
      obtain ⟨v, hqv, hvt⟩ := exists_between hq.2
      exact (hprev v (hq.1.trans hqv).le hvt).1 y q ⟨hq.1, hqv⟩ hqcan hτ
    · intro y q hq hqcan
      obtain ⟨v, hqv, hvt⟩ := exists_between hq.2
      exact (hprev v (hq.1.trans hqv).le hvt).2.1 y q ⟨hq.1, hqv⟩ hqcan
    · intro y q hq hqcan
      obtain ⟨v, hqv, hvt⟩ := exists_between hq.2
      exact (hprev v (hq.1.trans hqv).le hvt).2.2.1 y q ⟨hq.1, hqv⟩ hqcan
    · intro y q hq hqcan
      obtain ⟨v, hqv, hvt⟩ := exists_between hq.2
      exact (hprev v (hq.1.trans hqv).le hvt).2.2.2 y q ⟨hq.1, hqv⟩ hqcan
  have hstep : ∀ t ∈ Ico a s, Q t →
      ∃ η, 0 < η ∧ ∀ r ∈ Icc t (min (t + η) s), Q r := by
    intro t ht hQt
    have hNt : N t := by
      rcases ht.1.eq_or_lt with rfl | hat
      · exact hNa
      · exact hN t ⟨hat, ht.2⟩ hQt.1 hQt.2.1 hQt.2.2.1 hQt.2.2.2
    obtain ⟨η, hη, hder, hgrad, hcan, hres⟩ :=
      hcont t ht hQt.1 hQt.2.1 hQt.2.2.1 hQt.2.2.2 hNt
    refine ⟨η, hη, ?_⟩
    intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y q hq hqcan hτ
      by_cases hqt : q < t
      · exact hQt.1 y q ⟨hq.1, hqt⟩ hqcan hτ
      · exact hcan y q hq.1 (le_of_not_gt hqt)
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_right _ _))) hqcan hτ
    · intro y q hq hqcan
      by_cases hqt : q < t
      · exact hQt.2.1 y q ⟨hq.1, hqt⟩ hqcan
      · exact hder y q hq.1 (le_of_not_gt hqt)
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_right _ _))) hqcan
    · intro y q hq hqcan
      by_cases hqt : q < t
      · exact hQt.2.2.1 y q ⟨hq.1, hqt⟩ hqcan
      · exact hgrad y q hq.1 (le_of_not_gt hqt)
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_right _ _))) hqcan
    · intro y q hq hqcan
      by_cases hqt : q < t
      · exact hQt.2.2.2 y q ⟨hq.1, hqt⟩ hqcan
      · exact hres y q hq.1 (le_of_not_gt hqt)
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_left _ _)))
          (lt_of_lt_of_le hq.2 (hr.2.trans (min_le_right _ _))) hqcan
  simpa only [Q] using
    (Set.forall_mem_Icc_of_local_forward_propagation hQa hleft hstep s
      ⟨G.lt.le, le_rfl⟩)

theorem reservedContinuation_ball_volume_lower_bound {ε C1 C2 C1s C2s qcan qs τmin : ℝ}
    {ν : ℝ} {Ctime Cgrad : ℝ≥0} (hν : 0 < ν) (N : ℝ → Prop)
    (hN : ∀ t₀ ∈ Ioo a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      ReservedBefore G ε C1s C2s ν qs t₀ → N t₀)
    (hNa : N a)
    (hcont : ∀ t₀ ∈ Ico a s, G.CanonicalBefore ε C1 C2 qcan τmin t₀ →
      G.DerivativeBoundBefore Ctime qcan t₀ → G.GradientBoundBefore Cgrad qcan t₀ →
      ReservedBefore G ε C1s C2s ν qs t₀ → N t₀ →
      ∃ η : ℝ, 0 < η ∧ G.DerivativeBoundOn Ctime qcan t₀ η ∧ G.GradientBoundOn Cgrad qcan t₀ η ∧
        G.CanonicalOn ε C1 C2 qcan τmin t₀ η ∧ ReservedOn G ε C1s C2s ν qs t₀ η) :
    ∃ k : ℝ, 0 < k ∧ ∀ (y : P.Carrier) (t : ℝ), t ∈ Ioo a s →
      qs < G.flow.scalar t y → ∀ r : ℝ, 0 < r →
      r^4 * normSq0S (G.flow.base.metric t) y 4
        (metricRm04At (G.flow.base.metric t) y) ≤ 1 →
      ENNReal.ofReal (k*r^3) ≤ riemannianVolumeMeasure ThreeSpaceModel P.Carrier
        (G.flow.base.metric t) (riemannianBallOf (G.flow.base.metric t) y r) := by
  have hend := canonicalBefore_end_of_continuation_reserved G N hN hNa hcont
  obtain ⟨k,hk,hball⟩ := exists_ball_volume_of_reservedCanonicalWitness.{u} ε C1s C2s ν hν
  refine ⟨k,hk,?_⟩
  intro y t ht hq r hr hcurv
  obtain ⟨V⟩ := hend.2.2.2 y t ht hq
  exact hball V r hr hcurv

end DifferentialGeometry.RicciFlow.Surgery
