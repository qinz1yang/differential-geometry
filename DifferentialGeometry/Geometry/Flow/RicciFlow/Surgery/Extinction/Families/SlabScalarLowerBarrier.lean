module

public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.SlabScalarLowerBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.ObservedComparisonRecord
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Metric.Convergence (metricDerivNorm metricQuadFormDiff_le_metricDerivNorm)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds (metricCovDerivNorm)
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative (covNorm_le_add covNorm_self_succ)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

end

theorem incomingSlab_scalarLowerBarrier_le
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (G : P.IncomingSlab a s)
    (hinit : ∀ x : P.Carrier, -3 / (2 * (a + c)) ≤ metricScalarAt (G.flow.metric a) x)
    {t : ℝ} (ht : t ∈ Set.Ico a s) (x : P.Carrier) :
    -3 / (2 * (t + c)) ≤ metricScalarAt (G.flow.metric t) x :=
  scalarLowerBarrier_le_on_slab ha hc G.flow G.equation
    (fun _ ht => ht) (fun _ ht => ht) hinit ht x

theorem closedSlab_scalarLowerBarrier_le_interior
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c)
    (G : P.ClosedSlab a b)
    (hinit : ∀ x : P.Carrier, -3 / (2 * (a + c)) ≤ metricScalarAt (G.flow.metric a) x)
    {t : ℝ} (ht : t ∈ Set.Ico a b) (x : P.Carrier) :
    -3 / (2 * (t + c)) ≤ metricScalarAt (G.flow.metric t) x :=
  scalarLowerBarrier_le_on_slab ha hc G.flow G.equation
    (fun _ ht => ⟨ht.1, ht.2.le⟩) (fun _ ht => ht) hinit ht x

theorem closedSlab_scalarLowerBarrier_le
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b c : ℝ} (hab : a < b) (ha : 0 ≤ a) (hc : 0 < c)
    (G : P.ClosedSlab a b)
    (hinit : ∀ x : P.Carrier, -3 / (2 * (a + c)) ≤ metricScalarAt (G.flow.metric a) x)
    {t : ℝ} (ht : t ∈ Set.Icc a b) (x : P.Carrier) :
    -3 / (2 * (t + c)) ≤ metricScalarAt (G.flow.metric t) x := by
  rcases eq_or_lt_of_le ht.2 with htb | hltb
  · have hS : IsSolutionOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed _ _ G.lt.le) := G.equation
    have hmap : Continuous (fun t : ℝ => (t, x)) := continuous_id.prodMk continuous_const
    have hcont_f : ContinuousOn (fun t : ℝ => G.flow.scalar t x) (Set.Icc a b) := by
      have hcar :
          (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed a b hab.le).carrier =
            Set.Icc a b := rfl
      have hcont := hS.scalarCont
      rw [hcar] at hcont
      have := hcont.comp hmap.continuousOn (fun t ht' => ⟨ht', trivial⟩)
      simpa only [Function.comp_def] using this
    have hcont_g : ContinuousOn (fun t : ℝ => -3 / (2 * (t + c))) (Set.Icc a b) := by
      have hden_cont : ContinuousOn (fun t : ℝ => 2 * (t + c)) (Set.Icc a b) := by fun_prop
      have hne : ∀ t ∈ Set.Icc a b, 2 * (t + c) ≠ 0 := by
        intro t ht'
        have : 0 < 2 * (t + c) := by linarith [ht'.1, hc]
        exact this.ne'
      exact (continuousOn_const (c := (-3 : ℝ))).div hden_cont hne
    have hdiff : ContinuousOn (fun t : ℝ => G.flow.scalar t x - (-3 / (2 * (t + c))))
        (Set.Icc a b) := hcont_f.sub hcont_g
    have hnonneg : ∀ t ∈ Set.Ioo a b,
        (0 : ℝ) ≤ G.flow.scalar t x - (-3 / (2 * (t + c))) := by
      intro t ht'
      have hb : -3 / (2 * (t + c)) ≤ G.flow.scalar t x :=
        closedSlab_scalarLowerBarrier_le_interior ha hc G hinit
          (⟨ht'.1.le, ht'.2⟩ : t ∈ Set.Ico a b) x
      linarith
    have hclosure : closure (Set.Ioo a b) = Set.Icc a b := closure_Ioo hab.ne
    have hmem : b ∈ closure (Set.Ioo a b) := by
      rw [hclosure]; exact ⟨hab.le, le_rfl⟩
    have hb : (0 : ℝ) ≤ G.flow.scalar b x - (-3 / (2 * (b + c))) :=
      le_on_closure hnonneg (continuousOn_const (c := (0 : ℝ)))
        (by rw [hclosure]; exact hdiff) hmem
    rw [htb]
    change -3 / (2 * (b + c)) ≤ G.flow.scalar b x
    linarith
  · exact closedSlab_scalarLowerBarrier_le_interior ha hc G hinit ⟨ht.1, hltb⟩ x

def TerminalScalarLowerBound (H : EventData.ObservedHistory.{u}) (c : ℝ) : Prop :=
  ∀ i : Fin H.eventCount, ∀ x : (H.event i).incoming.terminalRegularOpen,
    -3 / (2 * (H.time i.succ + c)) ≤ metricScalarAt (H.event i).terminal.metric x

theorem stageInitial_scalarLowerBound_of_terminal
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
    (G : GeometricCutoffRecord H i parameters) {c : ℝ} (hc : 0 < c)
    (hterm : ∀ x : (H.event i).incoming.terminalRegularOpen,
      -3 / (2 * (H.time i.succ + c)) ≤ metricScalarAt (H.event i).terminal.metric x) :
    ∀ x : (H.stage i.succ).Carrier,
      -3 / (2 * (H.time i.succ + c)) ≤ metricScalarAt (H.initialMetric i.succ) x := by
  intro x
  have hge : 0 ≤ H.time i.succ := (EventData.ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩).1.le
  have hle : -3 / (2 * (H.time i.succ + c)) ≤ 0 :=
    (scalarLowerBarrier_neg hc hge).le
  have h := G.scalar_preserving (-3 / (2 * (H.time i.succ + c))) hle hterm x
  rwa [H.event_output i] at h

theorem terminalScalarLowerBound_of_incomingSlab
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s c : ℝ} (hab : a < s) (ha : 0 ≤ a) (hc : 0 < c)
    (G : P.IncomingSlab a s) (L : G.TerminalLimitMetric)
    (hinit : ∀ y : P.Carrier, -3 / (2 * (a + c)) ≤ metricScalarAt (G.flow.metric a) y) :
    ∀ x : G.terminalRegularOpen, -3 / (2 * (s + c)) ≤ metricScalarAt L.metric x := by
  intro x
  have hspos : 0 < s + c := by linarith only [hab, ha, hc]
  have le_two_cases : ∀ k : ℕ, k ≤ 2 → k = 0 ∨ k = 1 ∨ k = 2 := by
    intro k hk
    omega
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have hSigma : SigmaCompactSpace G.terminalRegularOpen :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (M := P.Carrier) (U := (G.terminalRegularOpen : Set P.Carrier))
        G.terminalRegularOpen.2)
  set B : ℝ := metricCovDerivNorm 0 L.metric L.metric x + 1 with hB
  obtain ⟨C, hCpos, hC⟩ := DifferentialGeometry.Geometry.Metric.Convergence.Curvature.exists_abs_metricScalarAt_sub_le
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := G.terminalRegularOpen) (gRef := L.metric)
    (K := ({x} : Set G.terminalRegularOpen)) isCompact_singleton (1 / 2) B (by norm_num)
  set ε₁ : ℝ := min (1 / 8) (ε / (6 * C + 6)) with hε₁
  have hε₁a : (0 : ℝ) < 1 / 8 := by norm_num
  have hε₁b : (0 : ℝ) < ε / (6 * C + 6) := div_pos hε (by linarith only [hCpos])
  have hε₁pos : 0 < ε₁ := by
    rw [hε₁]
    exact lt_min hε₁a hε₁b
  have hε₁le : ε₁ ≤ 1 / 8 := by rw [hε₁]; exact min_le_left _ _
  have hε₁small : C * 3 * ε₁ ≤ ε / 2 := by
    have hle : ε₁ ≤ ε / (6 * C + 6) := by rw [hε₁]; exact min_le_right _ _
    have hden : (0 : ℝ) < 6 * C + 6 := by linarith only [hCpos]
    have hmul : ε₁ * (6 * C + 6) ≤ ε := (le_div_iff₀ hden).mp hle
    nlinarith only [hmul, hε₁pos.le, hCpos.le]
  obtain ⟨d0, hd0, hcv0⟩ := L.converges {x} isCompact_singleton 0 ε₁ hε₁pos
  obtain ⟨d1, hd1, hcv1⟩ := L.converges {x} isCompact_singleton 1 ε₁ hε₁pos
  obtain ⟨d2, hd2, hcv2⟩ := L.converges {x} isCompact_singleton 2 ε₁ hε₁pos
  set d : ℝ := max d0 (max d1 d2) with hd
  have hdIco : d ∈ Set.Ico a s :=
    ⟨hd0.1.trans (le_max_left _ _), max_lt hd0.2 (max_lt hd1.2 hd2.2)⟩
  have hd0le : d0 ≤ d := by rw [hd]; exact le_max_left _ _
  have hd1le : d1 ≤ d := by rw [hd]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hd2le : d2 ≤ d := by
    rw [hd]
    exact (le_max_right d1 d2).trans (le_max_right d0 (max d1 d2))
  set δ : ℝ := min ((s - d) / 2) (ε * (s + c) * c / 3) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    exact lt_min (by linarith only [hdIco.2] : (0 : ℝ) < (s - d) / 2)
      (div_pos (mul_pos (mul_pos hε hspos) hc) (by norm_num) :
        (0 : ℝ) < ε * (s + c) * c / 3)
  set t : ℝ := (s + max d (s - δ)) / 2 with ht
  have hm_lt : max d (s - δ) < s := max_lt hdIco.2 (by linarith only [hδpos])
  have hm_ge : d ≤ max d (s - δ) := le_max_left _ _
  have ht_gt : d < t := by rw [ht]; linarith only [hm_ge, hdIco.2]
  have ht_lt : t < s := by rw [ht]; linarith only [hm_lt]
  have htIco : t ∈ Set.Ico a s := ⟨hdIco.1.trans ht_gt.le, ht_lt⟩
  have htIoo0 : t ∈ Set.Ioo d0 s := ⟨hd0le.trans_lt ht_gt, ht_lt⟩
  have htIoo1 : t ∈ Set.Ioo d1 s := ⟨hd1le.trans_lt ht_gt, ht_lt⟩
  have htIoo2 : t ∈ Set.Ioo d2 s := ⟨hd2le.trans_lt ht_gt, ht_lt⟩
  have hst : s - t ≤ δ / 2 := by
    have h1 : s - δ ≤ max d (s - δ) := le_max_right _ _
    rw [ht]
    linarith only [h1]
  have h3st : 3 * (s - t) ≤ ε * (s + c) * (t + c) := by
    have hδle : δ ≤ ε * (s + c) * c / 3 := by rw [hδ]; exact min_le_right _ _
    have htc : c ≤ t + c := by linarith only [htIco.1, ha]
    have h1 : 3 * (s - t) ≤ 3 * (δ / 2) := by linarith only [hst]
    have h2 : 3 * (δ / 2) ≤ ε * (s + c) * (t + c) := by
      have h2a : 3 * (δ / 2) ≤ ε * (s + c) * c / 2 := by nlinarith only [hδle]
      have hfac : 0 ≤ ε * (s + c) := mul_nonneg hε.le hspos.le
      have hc2 : c / 2 ≤ t + c := by linarith only [htc, hc]
      have h2b : ε * (s + c) * c / 2 ≤ ε * (s + c) * (t + c) := by
        have hm := mul_le_mul_of_nonneg_left hc2 hfac
        nlinarith only [hm]
      linarith only [h2a, h2b]
    exact h1.trans h2
  have htsl : 3 / (2 * (t + c)) - 3 / (2 * (s + c)) ≤ ε / 2 := by
    have htcpos : 0 < t + c := by linarith only [htIco.1, ha, hc]
    have hden2 : (0 : ℝ) < 2 * (t + c) * (s + c) :=
      mul_pos (mul_pos (by norm_num) htcpos) hspos
    have hgoal : 3 * (s - t) / (2 * (t + c) * (s + c)) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hden2 (by norm_num)]
      nlinarith only [h3st]
    have heq : 3 / (2 * (t + c)) - 3 / (2 * (s + c))
        = 3 * (s - t) / (2 * (t + c) * (s + c)) := by
      field_simp [htcpos.ne', hspos.ne']
      ring
    rw [heq]
    exact hgoal
  have e1 : -3 / (2 * (s + c)) = -(3 / (2 * (s + c))) := by ring
  have e2 : -3 / (2 * (t + c)) = -(3 / (2 * (t + c))) := by ring
  have hLt : -(3 / (2 * (s + c))) - ε / 2 ≤ -(3 / (2 * (t + c))) := by
    linarith only [htsl]
  let g := (G.flow.metric t).restrictOpen G.terminalRegularOpen
  have hn0 : metricDerivNorm 0 g L.metric L.metric x ≤ ε₁ :=
    (hcv0 t htIoo0 x (Set.mem_singleton x)).le
  have hn1 : metricDerivNorm 1 g L.metric L.metric x ≤ ε₁ :=
    (hcv1 t htIoo1 x (Set.mem_singleton x)).le
  have hn2 : metricDerivNorm 2 g L.metric L.metric x ≤ ε₁ :=
    (hcv2 t htIoo2 x (Set.mem_singleton x)).le
  have hε₁one : ε₁ ≤ 1 := hε₁le.trans (by norm_num)
  have hlowu : ∀ y ∈ ({x} : Set G.terminalRegularOpen), ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      (1 / 2) * L.metric.inner y ξ ξ
        ≤ g.inner y ξ ξ := by
    intro y hy ξ
    rw [Set.mem_singleton_iff] at hy
    subst y
    have hfin : (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) : ℝ) = 3 := by
      have h1 : Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) = Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := rfl
      rw [h1, finrank_euclideanSpace_fin]
      simp
    have h0 : metricDerivNorm 0 g
        L.metric L.metric x ≤ ε₁ := hn0
    have hq := metricQuadFormDiff_le_metricDerivNorm (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (gk := g)
      (gInf := L.metric) (gRef := L.metric) x ξ
    have hnonneg : 0 ≤ L.metric.inner x ξ ξ :=
      DifferentialGeometry.metric_inner_self_nonneg L.metric x ξ
    have hkey : |g.inner x ξ ξ
        - L.metric.inner x ξ ξ| ≤ (1 / 2) * L.metric.inner x ξ ξ := by
      refine hq.trans ?_
      rw [hfin]
      nlinarith only [h0, hnonneg, hε₁le]
    linarith only [(abs_le.mp hkey).1]
  have hlowu' : ∀ y ∈ ({x} : Set G.terminalRegularOpen), ∀ ξ : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      (1 / 2) * L.metric.inner y ξ ξ ≤ L.metric.inner y ξ ξ := by
    intro y hy ξ
    have h := DifferentialGeometry.metric_inner_self_nonneg L.metric y ξ
    linarith only [h]
  have hBnn : 0 ≤ metricCovDerivNorm 0 L.metric L.metric x := Real.sqrt_nonneg _
  have hz0 : metricCovDerivNorm 1 L.metric L.metric x = 0 := by
    exact covNorm_self_succ (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) L.metric 0 x
  have hz1 : metricCovDerivNorm 2 L.metric L.metric x = 0 := by
    exact covNorm_self_succ (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) L.metric 1 x
  have hcovu : ∀ y ∈ ({x} : Set G.terminalRegularOpen), ∀ k ≤ 2,
      metricCovDerivNorm k g
        L.metric y ≤ B := by
    intro y hy k hk
    rw [Set.mem_singleton_iff] at hy
    subst y
    have htri := covNorm_le_add (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) k
      g L.metric L.metric x
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := le_two_cases k hk
    rcases hk3 with rfl | rfl | rfl
    · have h10 : metricDerivNorm 0 g
          L.metric L.metric x ≤ 1 :=
        hn0.trans hε₁one
      rw [hB]
      exact htri.trans (add_le_add le_rfl h10)
    · have h11 : metricDerivNorm 1 g
          L.metric L.metric x ≤ 1 :=
        hn1.trans hε₁one
      rw [hz0, zero_add] at htri
      rw [hB]
      exact htri.trans (h11.trans (le_add_of_nonneg_left hBnn))
    · have h12 : metricDerivNorm 2 g
          L.metric L.metric x ≤ 1 :=
        hn2.trans hε₁one
      rw [hz1, zero_add] at htri
      rw [hB]
      exact htri.trans (h12.trans (le_add_of_nonneg_left hBnn))
  have hcovu' : ∀ y ∈ ({x} : Set G.terminalRegularOpen), ∀ k ≤ 2,
      metricCovDerivNorm k L.metric L.metric y ≤ B := by
    intro y hy k hk
    rw [Set.mem_singleton_iff] at hy
    subst y
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := le_two_cases k hk
    have hBpos : 0 ≤ B := by rw [hB]; exact add_nonneg hBnn zero_le_one
    rcases hk3 with rfl | rfl | rfl
    · rw [hB]; exact le_add_of_nonneg_right zero_le_one
    · rw [hz0]; exact hBpos
    · rw [hz1]; exact hBpos
  have hCbound : |metricScalarAt g x
      - metricScalarAt L.metric x| ≤ ε / 2 := by
    have h := hC g L.metric
      hlowu hlowu' hcovu hcovu' x (Set.mem_singleton x)
    refine h.trans ?_
    have hsum : (∑ q ∈ Finset.range 3,
        metricDerivNorm q g L.metric L.metric x) ≤ 3 * ε₁ := by
      calc
        (∑ q ∈ Finset.range 3, metricDerivNorm q g L.metric L.metric x)
            ≤ (ε₁ + ε₁) + ε₁ := by
          simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using
            add_le_add (add_le_add hn0 hn1) hn2
        _ = 3 * ε₁ := by ring
    have h1 : C * (∑ q ∈ Finset.range 3,
        metricDerivNorm q g
          L.metric L.metric x) ≤ C * (3 * ε₁) := mul_le_mul_of_nonneg_left hsum hCpos.le
    exact h1.trans (by simpa only [mul_assoc] using hε₁small)
  have hbar : -3 / (2 * (t + c)) ≤ metricScalarAt (G.flow.metric t) (x : P.Carrier) :=
    incomingSlab_scalarLowerBarrier_le ha hc G hinit htIco (x : P.Carrier)
  have hbridge : metricScalarAt g x
      = metricScalarAt (G.flow.metric t) (x : P.Carrier) :=
    DifferentialGeometry.Geometry.Curvature.RicciRestriction.metricScalarAt_restrictOpen
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (G.flow.metric t) G.terminalRegularOpen x
  have hlow := (abs_le.mp hCbound).2
  rw [e1]
  rw [e2] at hbar
  linarith only [hlow, hbar, hbridge, hLt]

theorem stageInitial_scalarLowerBound_of_history
    {H : EventData.ObservedHistory.{u}} {parameters : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ y : (H.stage 0).Carrier,
      -3 / (2 * (H.time 0 + c)) ≤ metricScalarAt (H.initialMetric 0) y) :
    ∀ i : Fin (H.eventCount + 1), ∀ y : (H.stage i).Carrier,
      -3 / (2 * (H.time i + c)) ≤ metricScalarAt (H.initialMetric i) y := by
  refine Fin.induction (n := H.eventCount) (motive := fun i => ∀ y : (H.stage i).Carrier,
      -3 / (2 * (H.time i + c)) ≤ metricScalarAt (H.initialMetric i) y) h0 ?_
  intro i ih y
  have hle : 0 ≤ H.time i.castSucc :=
    (Surgery.Extinction.Width.historyStageTime H i.castSucc).2.1
  have hinit : ∀ z : (H.stage i.castSucc).Carrier,
      -3 / (2 * (H.time i.castSucc + c)) ≤
        metricScalarAt ((H.event i).incoming.flow.metric (H.time i.castSucc)) z := by
    intro z
    rw [H.event_initial i]
    exact ih z
  have hterm := terminalScalarLowerBound_of_incomingSlab
    (H.time_strictMono (Fin.castSucc_lt_succ (i := i))) hle hc (H.event i).incoming
    (H.event i).terminal hinit
  exact stageInitial_scalarLowerBound_of_terminal (cutoff i) hc hterm y

theorem terminalScalarLowerBound_of_history
    {H : EventData.ObservedHistory.{u}} {c : ℝ} (hc : 0 < c)
    (hstage : ∀ i : Fin (H.eventCount + 1), ∀ y : (H.stage i).Carrier,
      -3 / (2 * (H.time i + c)) ≤ metricScalarAt (H.initialMetric i) y) :
    TerminalScalarLowerBound H c := by
  intro i x
  have hle : 0 ≤ H.time i.castSucc :=
    (Surgery.Extinction.Width.historyStageTime H i.castSucc).2.1
  have hinit : ∀ z : (H.stage i.castSucc).Carrier,
      -3 / (2 * (H.time i.castSucc + c)) ≤
        metricScalarAt ((H.event i).incoming.flow.metric (H.time i.castSucc)) z := by
    intro z
    rw [H.event_initial i]
    exact hstage i.castSucc z
  exact terminalScalarLowerBound_of_incomingSlab
    (H.time_strictMono (Fin.castSucc_lt_succ (i := i))) hle hc (H.event i).incoming
    (H.event i).terminal hinit x

theorem historyScalarLowerBound_of_stageInitial
    {H : EventData.ObservedHistory.{u}} {c : ℝ} (hc : 0 < c)
    (hstage : ∀ i : Fin (H.eventCount + 1), ∀ y : (H.stage i).Carrier,
      -3 / (2 * (H.time i + c)) ≤ metricScalarAt (H.initialMetric i) y) :
    Surgery.Extinction.Families.HistoryScalarLowerBound H c := by
  intro t htE
  have key : ∀ j : Fin (H.eventCount + 1), j = Surgery.Extinction.Width.historyStageAt H t →
      ∀ x : (H.stage j).Carrier,
        -3 / (2 * (t.1 + c)) ≤ metricScalarAt (Surgery.Extinction.Width.historyStageMetric H j t.1) x := by
    intro j hj
    cases j using Fin.lastCases with
    | last =>
      intro x
      have hmem := Surgery.Extinction.Width.historyStageAt_mem H t
      rw [← hj] at hmem
      have htIcc : t.1 ∈ Set.Icc (H.time (Fin.last H.eventCount)) H.horizon := by
        simpa only [Surgery.Extinction.Width.historyStageDomain, Fin.lastCases_last] using hmem
      by_cases hfin : H.time (Fin.last H.eventCount) < H.horizon
      · have hle : 0 ≤ H.time (Fin.last H.eventCount) :=
          (Surgery.Extinction.Width.historyStageTime H (Fin.last H.eventCount)).2.1
        have hinit : ∀ z : (H.stage (Fin.last H.eventCount)).Carrier,
            -3 / (2 * (H.time (Fin.last H.eventCount) + c)) ≤
              metricScalarAt ((H.finalSlab hfin).flow.metric
                (H.time (Fin.last H.eventCount))) z := by
          intro z
          rw [H.final_initial hfin]
          exact hstage (Fin.last H.eventCount) z
        have hmetric : Surgery.Extinction.Width.historyStageMetric H (Fin.last H.eventCount) t.1
            = (H.finalSlab hfin).flow.metric t.1 := by
          simp only [Surgery.Extinction.Width.historyStageMetric, Fin.lastCases_last]
          rw [dite_eq_left hfin]
        rw [hmetric]
        exact closedSlab_scalarLowerBarrier_le hfin hle hc (H.finalSlab hfin) hinit htIcc x
      · have hge : H.horizon ≤ H.time (Fin.last H.eventCount) := le_of_not_gt hfin
        have ht_eq : t.1 = H.time (Fin.last H.eventCount) :=
          le_antisymm (htIcc.2.trans hge) htIcc.1
        rw [ht_eq, Surgery.Extinction.Width.historyStageMetric_initial H (Fin.last H.eventCount)]
        exact hstage (Fin.last H.eventCount) x
    | cast i =>
      intro x
      have hmem := Surgery.Extinction.Width.historyStageAt_mem H t
      rw [← hj] at hmem
      have htIco : t.1 ∈ Set.Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa only [Surgery.Extinction.Width.historyStageDomain, Fin.lastCases_castSucc] using hmem
      have hle : 0 ≤ H.time i.castSucc :=
        (Surgery.Extinction.Width.historyStageTime H i.castSucc).2.1
      have hinit : ∀ z : (H.stage i.castSucc).Carrier,
          -3 / (2 * (H.time i.castSucc + c)) ≤
            metricScalarAt ((H.event i).incoming.flow.metric (H.time i.castSucc)) z := by
        intro z
        rw [H.event_initial i]
        exact hstage i.castSucc z
      have hmetric : Surgery.Extinction.Width.historyStageMetric H i.castSucc t.1
          = (H.event i).incoming.flow.metric t.1 := by
        simp only [Surgery.Extinction.Width.historyStageMetric, Fin.lastCases_castSucc]
      rw [hmetric]
      exact incomingSlab_scalarLowerBarrier_le hle hc (H.event i).incoming hinit htIco x
  exact key (Surgery.Extinction.Width.historyStageAt H t) rfl

theorem historyScalarLowerBound_of_history
    {H : EventData.ObservedHistory.{u}} {parameters : CutoffParameters}
    (cutoff : ∀ i : Fin H.eventCount, GeometricCutoffRecord H i parameters) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ y : (H.stage 0).Carrier,
      -3 / (2 * (H.time 0 + c)) ≤ metricScalarAt (H.initialMetric 0) y) :
    Surgery.Extinction.Families.HistoryScalarLowerBound H c ∧ TerminalScalarLowerBound H c :=
  ⟨historyScalarLowerBound_of_stageInitial hc
      (stageInitial_scalarLowerBound_of_history cutoff hc h0),
    terminalScalarLowerBound_of_history hc
      (stageInitial_scalarLowerBound_of_history cutoff hc h0)⟩

end DifferentialGeometry.RicciFlow
