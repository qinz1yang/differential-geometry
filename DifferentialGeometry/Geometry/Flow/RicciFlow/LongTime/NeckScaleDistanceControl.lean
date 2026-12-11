module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedRegionDistanceControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HamiltonIveyPropagation
public import DifferentialGeometry.Analysis.Calculus.OrderedRingBounds

public section

set_option autoImplicit false

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem two_max_lt_of_scaleK {n C R Q : ℝ} (hn : max 245 (2 * C) < n + 1) (hR : 0 < R)
    (hRQ : R ≤ Q) : 2 * max (3 / ((1 : ℝ) / 100) ^ 2) (C * R) < (n + 1) * max (n + 1) Q := by
  have h245 : (245 : ℝ) < n + 1 := lt_of_le_of_lt (le_max_left _ _) hn
  have h2C : 2 * C < n + 1 := lt_of_le_of_lt (le_max_right _ _) hn
  have hn0 : (0 : ℝ) < n + 1 := by linarith
  have h3 : (3 : ℝ) / ((1 : ℝ) / 100) ^ 2 = 30000 := by norm_num
  have hA : 2 * (3 / ((1 : ℝ) / 100) ^ 2) < (n + 1) ^ 2 := by
    rw [h3]
    have h1 : (245 : ℝ) * 245 < 245 * (n + 1) :=
      mul_lt_mul_of_pos_left h245 (by norm_num)
    have h2 : (245 : ℝ) * (n + 1) < (n + 1) * (n + 1) :=
      mul_lt_mul_of_pos_right h245 hn0
    nlinarith
  exact DifferentialGeometry.Analysis.two_mul_max_lt_mul_max
    (A := 3 / ((1 : ℝ) / 100) ^ 2) (C := C) (R := R) (Q := Q) (s := n + 1)
    hn0 hR hRQ h2C hA

theorem eventually_neck_scale_gt_of_scale_bound {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {T₀ Q R : ℕ → ℝ}
    {σ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n))
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hRpos : ∀ n, 0 < R n) (hRQ : ∀ n, R n ≤ Q n) :
    ∀ T : ℝ, ∀ C : ℝ, ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ) b,
        σ n - T / R n < (K n).time i.succ →
        2 * max (3 / ((fun _ : ℕ => (1 : ℝ)) n / 100) ^ 2) (C * R n) <
          ((recordsK n i hi).static b).neck.scale := by
  intro T C
  obtain ⟨N, hN⟩ := exists_nat_gt (max 245 (2 * C))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro i hi b _
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hlt : max 245 (2 * C) < (n : ℝ) + 1 := by linarith
  exact (two_max_lt_of_scaleK hlt (hRpos n) (hRQ n)).trans_le (hscaleK n i hi b)

theorem hdistC_of_scaleK {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
    (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier) (R : ℕ → ℝ)
    (hfin : ∀ n, (K n).time (Fin.last (K n).eventCount) < (σ n : ℝ) ∧
      (σ n : ℝ) < (K n).horizon)
    (hRpos : ∀ n, 0 < R n) (hR1 : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((K n).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage (aSeed n))
      ((K n).toHistory.activeStage (Tn n)) ((K n).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hroom : ∀ n, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (htime : ∀ n, 2 * (1 : ℝ) ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (K n).toHistory (Tn n) (pT n) 1)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - 1 ^ 2)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    {pF : ℕ → Surgery.Topology.CutoffParameters}
    (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (pF n))
    {a₀ : ℕ → ℝ} (ha₀ : ∀ n, 0 < a₀ n)
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x)
    {p : ℕ → Surgery.Topology.CutoffParameters} {T₀ Q : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n))
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hscaleK : ∀ (n : ℕ) i hi b, ((n : ℝ) + 1) * max ((n : ℝ) + 1) (Q n) ≤
      ((recordsK n i hi).static b).neck.scale)
    (hRQ : ∀ n, R n ≤ Q n) (hT₀a : ∀ n, T₀ n ≤ (aSeed n : ℝ)) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (K n).toHistory.isTracedRegion (σ n) (y n)
        (2 * D / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
          (σ n)) (y n) (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (K n).toHistory.horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (K n).toHistory ((K n).toHistory.activeStage v)
          ((K n).toHistory.activeStage (σ n)) ((K n).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage v) v)
            ((seedTrace n).point ((K n).toHistory.activeStage v)
              ((K n).toHistory.activeStage_mono hav)
              ((K n).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((K n).toHistory.activeStage v) le_rfl
              ((K n).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf ((K n).toHistory.stageMetric ((K n).toHistory.activeStage (σ n))
              (σ n))
              ((seedTrace n).point ((K n).toHistory.activeStage (σ n))
                ((K n).toHistory.activeStage_mono (has n))
                ((K n).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)) := by
  have hpin := hpin_of_hpinX (fun n => (K n).toHistory) a₀ (fun n => (ha₀ n).le)
    (fun n => EventData.ObservedHistory.hiActive_of_records (K n).toHistory (recordsF n) (ha₀ n)
      (hHI n))
  have hRlim : Tendsto R atTop atTop := tendsto_atTop_mono hR1
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hRr : Tendsto (fun n => R n * (fun _ : ℕ => (1 : ℝ)) n ^ 2) atTop atTop := by
    simpa using hRlim
  have hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n := by
    intro B
    rcases le_or_gt B 0 with hB0 | hB0
    · refine Eventually.of_forall fun n => ?_
      have h1 : (aSeed n : ℝ) ≤ σ n := has n
      have h2 : B / R n ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 (hRpos n).le
      linarith [hT₀a n]
    · filter_upwards [hwin B hB0] with n hn
      linarith [hT₀a n]
  exact riemannianEDist_le_add_of_separation (t := fun n => (σ n : ℝ)) (fun n => (hfin n).1)
    (fun n => (hfin n).2) rfl σ y R (fun _ => rfl) hRpos (le_refl (0 : ℝ)) hpin Tn aSeed haT
    hsT has pT seedTrace (fun _ => 1) L hL hroom htime hsmall hclock hRr recordsK hcanK hacc
    hrad hord hT₀ (fun T _ C _ => eventually_neck_scale_gt_of_scale_bound recordsK hscaleK hRpos hRQ T C)

end DifferentialGeometry.RicciFlow.LongTime
