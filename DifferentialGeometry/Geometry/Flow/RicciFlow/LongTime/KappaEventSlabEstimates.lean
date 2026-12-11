module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HamiltonIveyPropagation
public import DifferentialGeometry.Analysis.Calculus.TendstoAtTop
public import DifferentialGeometry.Analysis.Order.Archimedean
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaWindowMargin

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem hOldX_kernel (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (T₀X : ℕ → ℝ) :
    ∀ n (e : Fin (K n).toHistory.eventCount), T₀X n ≤ (K n).toHistory.time e.succ →
      ((K n).toHistory.event e).old = ((K n).toHistory.event e).transition.trace.retainedCore :=
  fun _ _ _ => rfl

theorem hT₀X_zero {Kh : ℕ → ObservedHistory.{u}} (aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) :
    ∀ n, (fun _ : ℕ => (0 : ℝ)) n ≤ aSeed n :=
  fun n => (aSeed n).2.1

theorem hpin_kernel (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) {pF : ℕ → Surgery.Topology.CutoffParameters}
    (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (pF n)) {a₀ : ℕ → ℝ}
    (ha₀ : ∀ n, 0 < a₀ n)
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x) :
    ∀ n (s : Icc (0 : ℝ) (K n).toHistory.horizon) (x : ((K n).toHistory.stageAt s).Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion
        ((K n).toHistory.stageMetric ((K n).toHistory.activeStage s) s) (a₀ n + s) x :=
  fun n s x =>
    ObservedHistory.hiActive_of_records (K n).toHistory (recordsF n) (ha₀ n) (hHI n) s x

theorem hRa_kernel {Kh : ℕ → ObservedHistory.{u}} (aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (R : ℕ → ℝ) (hRlt : ∀ n : ℕ, (n : ℝ) + 1 < R n) (h1 : ∀ n, 1 ≤ (aSeed n : ℝ)) :
    ∀ n, 1 ≤ R n * aSeed n := fun n => by
  have hR : (1 : ℝ) ≤ R n := by
    have := hRlt n
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact one_le_mul_of_one_le_of_one_le hR (h1 n)

theorem hhalf_of_room_one {Kh : ℕ → ObservedHistory.{u}}
    (σ Tn : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (R L : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hroom : ∀ n, (Tn n : ℝ) - (1 : ℝ) ^ 2 / 2 ≤ σ n - L n ^ 2 / R n) :
    ∀ n, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ σ n := fun n => by
  have h0 : 0 ≤ L n ^ 2 / R n := div_nonneg (sq_nonneg _) (hRpos n).le
  linarith [hroom n]

theorem hwinF_of_room_one {Kh : ℕ → ObservedHistory.{u}}
    (σ Tn : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (R L : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop)
    (hroom : ∀ n, (Tn n : ℝ) - (1 : ℝ) ^ 2 / 2 ≤ σ n - L n ^ 2 / R n) :
    ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ (σ n : ℝ) - T / R n :=
  (DifferentialGeometry.Analysis.tendsto_mul_margin_atTop_iff_forall_window
    (l := atTop) (t := fun n => (Tn n : ℝ)) (s := fun n => (σ n : ℝ))
    (r := fun _ => 1) (Q := R) (Eventually.of_forall hRpos)).mp
    (DifferentialGeometry.Analysis.tendsto_margin_of_eventually_selection
      (T := fun n => (Tn n : ℝ)) (s := fun n => (σ n : ℝ)) (r := fun _ => 1) (Q := R) (L := L)
      (Eventually.of_forall hRpos) (Eventually.of_forall hroom) hL)

theorem hDm_ev_of_rad {p : ℕ → Surgery.Topology.CutoffParameters}
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius) :
    ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (p n).modelRadius := by
  obtain ⟨N, hN⟩ := exists_nat_gt (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  linarith [hrad n]

theorem hsep_of_scaleK {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {T₀ Q : ℕ → ℝ}
    {p : ℕ → Surgery.Topology.CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)}
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n) (hRQ : ∀ᶠ n in atTop, R n ≤ Q n) :
    ∀ M : ℝ, ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
      M * R n < ((recordsK n i hi).static b).neck.scale := by
  intro M
  filter_upwards [DifferentialGeometry.Analysis.Order.eventually_mul_lt_of_le_mul_max
    (s := fun n => ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n)) hRpos hRQ (fun n => le_rfl) M]
    with n hn
  intro i hi b
  exact lt_of_lt_of_le hn (hscaleK n i hi b)

theorem hsepX_of_scaleK {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {T₀ Q : ℕ → ℝ}
    {p : ℕ → Surgery.Topology.CutoffParameters}
    {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)}
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n) (hRQ : ∀ᶠ n in atTop, R n ≤ Q n) (aS : ℕ → ℝ) :
    ∀ M : ℝ, ∀ᶠ n in atTop, ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
      aS n < (K n).time i.succ → M * R n < ((recordsK n i hi).static b).neck.scale :=
  fun M => (hsep_of_scaleK hscaleK R hRpos hRQ M).mono fun _ hn i hi b _ => hn i hi b



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
