module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.PrefixTransport

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem two_max_r_le {r C x : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hx : 1 ≤ x) :
    2 * max (3 / r ^ 2) (C * x) ≤ 2 * max (3 / ((1 : ℝ) / 100) ^ 2) ((C + 3 / r ^ 2) * x) := by
  have ha : 0 ≤ 3 / r ^ 2 := by positivity
  have h1 : max (3 / r ^ 2) (C * x) ≤ (C + 3 / r ^ 2) * x :=
    max_le (by nlinarith) (by nlinarith)
  have h2 := le_max_right (3 / ((1 : ℝ) / 100) ^ 2) ((C + 3 / r ^ 2) * x)
  linarith

theorem hsepT_eventPrefix_of_drvSep {r : ℝ} (hr : 0 < r)
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (j : ∀ n, Fin (K n).eventCount) (tK : ℕ → ℝ)
    (hjt : ∀ n, (K n).time (j n).castSucc < tK n) (htj : ∀ n, tK n < (K n).time (j n).succ)
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (R : ℕ → ℝ) (hR1 : ∀ᶠ n in atTop, 1 ≤ R n)
    (ts : ∀ n, Icc (0 : ℝ) ((K n).eventPrefix (j n) (tK n) (hjt n) (htj n)).toHistory.horizon)
    (hσ : ∀ n, (ts n : ℝ) = σ n)
    {qK : ℕ → Surgery.Topology.CutoffParameters} {T₀K : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n))
    (hsepK : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) <
          ((recordsK n i hi).static b).neck.scale) :
    ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (e : Fin ((K n).eventPrefix (j n) (tK n) (hjt n) (htj n)).toHistory.eventCount)
        (he : T₀K n ≤ ((K n).eventPrefix (j n) (tK n) (hjt n) (htj n)).toHistory.time e.succ) b,
        (ts n : ℝ) - T / R n <
          ((K n).eventPrefix (j n) (tK n) (hjt n) (htj n)).toHistory.time e.succ →
        2 * max (3 / r ^ 2) (C * R n) <
          (((K n).eventPrefixRecords (j n) (hjt n) (htj n) (recordsK n) e he).static
            b).neck.scale := by
  intro T hT C hC
  filter_upwards [hsepK T hT (C + 3 / r ^ 2) (by positivity), hR1] with n hn hRn
  intro e he b hlt
  have hlt' : (σ n : ℝ) - T / R n <
      (K n).time (Fin.castLE (Nat.le_of_lt_succ (j n).castSucc.isLt) e).succ := by
    rw [← hσ n]
    exact hlt
  exact (two_max_r_le hr hC hRn).trans_lt
    (hn (Fin.castLE (Nat.le_of_lt_succ (j n).castSucc.isLt) e) he b hlt')

theorem hsepT_slot_of_drvSep {r : ℝ} (hr : 0 < r)
    (Hs : ℕ → ObservedHistory.{u}) (ts : ∀ n, Icc (0 : ℝ) (Hs n).horizon) (R : ℕ → ℝ)
    (hR1 : ∀ᶠ n in atTop, 1 ≤ R n)
    (qX : ℕ → Surgery.Topology.CutoffParameters) (T₀X : ℕ → ℝ)
    (recordsX : ∀ n (e : Fin (Hs n).eventCount), T₀X n ≤ (Hs n).time e.succ →
      Surgery.Topology.GeometricCutoffRecord (Hs n) e (qX n))
    (K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (j : ∀ n, Fin (K n).eventCount) (tK : ℕ → ℝ)
    (hjt : ∀ n, (K n).time (j n).castSucc < tK n) (htj : ∀ n, tK n < (K n).time (j n).succ)
    (hHsK : ∀ n, Hs n = ((K n).eventPrefix (j n) (tK n) (hjt n) (htj n)).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (hσ : ∀ n, (ts n : ℝ) = σ n)
    {qK : ℕ → Surgery.Topology.CutoffParameters} {T₀K : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀K n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (qK n))
    (hq : qX = qK) (hT₀ : T₀X = T₀K)
    (hrec : HEq recordsX
      (fun n => (K n).eventPrefixRecords (j n) (hjt n) (htj n) (recordsK n)))
    (hsepK : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀K n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R n) <
          ((recordsK n i hi).static b).neck.scale) :
    ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop, ∀ (e : Fin (Hs n).eventCount)
      (he : T₀X n ≤ (Hs n).time e.succ) b, (ts n : ℝ) - T / R n < (Hs n).time e.succ →
        2 * max (3 / r ^ 2) (C * R n) < ((recordsX n e he).static b).neck.scale := by
  have hHs : Hs = fun n => ((K n).eventPrefix (j n) (tK n) (hjt n) (htj n)).toHistory :=
    funext hHsK
  subst hHs hq hT₀
  obtain rfl := eq_of_heq hrec
  exact hsepT_eventPrefix_of_drvSep hr K j tK hjt htj σ R hR1 ts hσ recordsK hsepK



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
