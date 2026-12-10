module

public import DifferentialGeometry.Analysis.Asymptotics.EventualBounds
public import DifferentialGeometry.Analysis.Order.Archimedean
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Dist.HdistCondAnySeed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryRescale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NormalizedPersistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeparationAtTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalSelection
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Backward
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.Distance.Basic
public import DifferentialGeometry.Geometry.Neck.CapProfile

public section


noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


theorem hdistC_of_sep_pin {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {j : ∀ n, Fin (K n).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, (K n).time (j n).castSucc < t n) (htj : ∀ n, t n < (K n).time (j n).succ)
    {Kh : ℕ → EventData.ObservedHistory.{u}} (hKh : Kh = fun n => (K n).toHistory)
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
    (R : ℕ → ℝ) (hσ : ∀ n, (σ n : ℝ) = t n) (hRpos : ∀ n, 0 < R n)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (hpin : ∀ n (τ' : Icc (0 : ℝ) (Kh n).horizon) (x : ((Kh n).stageAt τ').Carrier),
      Surgery.Topology.InFixedHamiltonIveyRegion ((Kh n).stageMetric ((Kh n).activeStage τ') τ') (a₀ + τ') x)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (r L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hroom : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (htime : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh n) (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    {p : ℕ → Surgery.Topology.CutoffParameters} {T₀ : ℕ → ℝ}
    (recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n))
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, T₀ n ≤ (σ n : ℝ) - B / R n)
    (hsepWK : ∀ T : ℝ, 0 < T → ∀ C : ℝ, 0 ≤ C → ∀ᶠ n in atTop,
      ∀ (i : Fin (K n).eventCount) (_hij : i.val < (j n).val) (hi : T₀ n ≤ (K n).time i.succ) b,
        (σ n : ℝ) - T / R n < (K n).time i.succ →
        2 * max (3 / (r n / 100) ^ 2) (C * R n) < ((recordsK n i hi).static b).neck.scale) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, (Kh n).isTracedRegion (σ n) (y n) (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)) := by
  subst hKh
  obtain ⟨ε₀, hε₀, hC⟩ := LongTime.Dist.hdistC_of_traced_anySeed.{u}
  obtain ⟨N, hN⟩ := DifferentialGeometry.Analysis.Order.exists_add_nat_inv_le_and_lt hε₀ (DifferentialGeometry.Geometry.Neck.transitionEnd + 10)
  have hhalf : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) := fun n => by
    have : 0 ≤ L n ^ 2 / R n := div_nonneg (sq_nonneg _) (hRpos n).le
    linarith [hroom n]
  have hLsh : Tendsto (fun m => L (m + N) / 4) atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := fun n => L n / 4) N).2 (hL.atTop_div_const (by norm_num))
  have hRrsh : Tendsto (fun m => R (m + N) * r (m + N) ^ 2) atTop atTop :=
    (tendsto_add_atTop_iff_nat (f := fun n => R n * r n ^ 2) N).2 hRr
  have hacc' : ∀ m : ℕ, (p (m + N)).modelAccuracy ≤ ε₀ := fun m =>
    (hacc (m + N)).trans (hN m).1
  have hord' : ∀ m : ℕ, 2 ≤ (p (m + N)).modelOrder := fun m => by
    have := hord (m + N)
    omega
  have hrad' : ∀ m : ℕ, DifferentialGeometry.Geometry.Neck.transitionEnd + 10 < (p (m + N)).modelRadius := fun m =>
    (hN m).2.trans_le (hrad (m + N))
  intro φ hφ D T Kc hD hT hKc htr
  have hφ' : StrictMono (fun m => φ (m + N) - N) := fun a b hab => by
    have h1 : φ (a + N) < φ (b + N) := hφ (Nat.add_lt_add_right hab N)
    have h2 : a + N ≤ φ (a + N) := hφ.id_le (a + N)
    exact Nat.sub_lt_sub_right ((Nat.le_add_left N a).trans h2) h1
  have htr' := (DifferentialGeometry.Analysis.eventually_map_shift_strictMono N hφ).1 htr
  have key := hC (fun m => K (m + N)) (fun m => j (m + N)) (fun m => t (m + N))
    (fun m => hjt (m + N)) (fun m => htj (m + N)) (fun m => σ (m + N)) (fun m => y (m + N))
    (fun m => R (m + N)) (fun m => r (m + N)) (fun m => L (m + N) / 4) (fun m => Tn (m + N))
    (fun m => aSeed (m + N)) (fun m => haT (m + N)) (fun m => hsT (m + N))
    (fun m => has (m + N)) (fun m => pT (m + N)) (fun m => seedTrace (m + N))
    (fun m => (hσ (m + N)).le) (fun m => hhalf (m + N)) (fun m => htime (m + N))
    (Eventually.of_forall fun m => hRpos (m + N)) hLsh (fun m => hsmall (m + N))
    (fun m => hclock (m + N)) hRrsh ha₀
    (fun m => hpin (m + N)) (fun m => p (m + N)) (fun m => T₀ (m + N))
    (fun m => recordsK (m + N)) (fun m => hcanK (m + N)) hacc' hord' hrad'
    (fun T' hT' C hC' => (tendsto_add_atTop_nat N).eventually (hsepWK T' hT' C hC'))
    (fun T' _ => (tendsto_add_atTop_nat N).eventually (hT₀ T')) _ hφ' D T Kc hD hT hKc htr'
  refine (DifferentialGeometry.Analysis.eventually_map_shift_strictMono N hφ).2 ?_
  exact key

theorem hdistC_rescaled {Ho : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {c : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    {q : Surgery.Topology.CutoffParameters} {T₀ : ℕ → ℝ} {p pF : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (Ho n).eventCount), T₀ n ≤ (Ho n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (p n))
    (recordsF : ∀ n i, Surgery.Topology.GeometricCutoffRecord (Ho n).toHistory i (pF n)) {a₀ : ℕ → ℝ}
    (ha₀ : ∀ n, 0 < a₀ n)
    (hHI : ∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((Ho n).initialMetric 0) (a₀ n) x ∧
      -3 / a₀ n ≤ metricScalarAt ((Ho n).initialMetric 0) x)
    (hcanK : ∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, (p n).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ (p n).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ (p n).modelOrder)
    (σ : ∀ n, Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon)
    (y : ∀ n, (((Ho n).rescale (c n) (hc n)).toHistory.stageAt (σ n)).Carrier)
    (R : ℕ → ℝ) (hRpos : ∀ n, 0 < R n)
    (hev : ∀ n, ∃ j : Fin ((Ho n).rescale (c n) (hc n)).toHistory.eventCount,
      ((Ho n).rescale (c n) (hc n)).toHistory.time j.castSucc < (σ n : ℝ) ∧ (σ n : ℝ) < ((Ho
        n).rescale (c n) (hc n)).toHistory.time j.succ)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon) (haT : ∀ n,
      aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, (((Ho n).rescale (c n) (hc n)).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace ((Ho n).rescale (c n) (hc n)).toHistory
      (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (aSeed n)) (((Ho n).rescale (c n)
        (hc n)).toHistory.activeStage (Tn n))
      (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono (haT n)) (pT n))
    (L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hroom : ∀ n, (Tn n : ℝ) - 1 ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (htime : ∀ n, 2 * (1 : ℝ) ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature ((Ho n).rescale (c n) (hc
      n)).toHistory (Tn n) (pT n) 1)
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - 1 ^ 2)
    (hRr : ∀ n : ℕ, (n : ℝ) + 1 ≤ R n)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, max 1 (T₀ n / c n) ≤ (σ n : ℝ) - B / R n)
    (hQρ : ∀ n, R n ≤ ((q.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹)
    (hTno : Tendsto (fun n => c n * (Tn n : ℝ)) atTop atTop)
    (hδK : ∃ Tδ : ℝ, ∀ (n : ℕ) (τ : ℝ), Tδ ≤ τ → (p n).recenterConstant * (p n).delta τ ≤ 1 / 2)
    (hsmO : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ τ : ℝ, T ≤ τ → ∀ n (i : Fin (Ho n).eventCount),
      (Ho n).time i.succ ∈ Icc (τ / 2) τ → ∀ (hi : T₀ n ≤ (Ho n).time i.succ) h,
        (recordsK n i hi).nominalRadius h ≤ ε * q.neckRadius τ) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, ((Ho n).rescale (c n) (hc n)).toHistory.isTracedRegion (σ n) (y n)
        (2 * D / Real.sqrt (R n)) (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric
          (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n)) (y n) (D /
            Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) ((Ho n).rescale (c n) (hc n)).toHistory.horizon) (hav : aSeed n ≤ v)
        (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace ((Ho n).rescale (c n) (hc n)).toHistory (((Ho n).rescale (c
        n) (hc n)).toHistory.activeStage v)
          (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (((Ho n).rescale (c n)
            (hc n)).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric (((Ho
          n).rescale (c n) (hc n)).toHistory.activeStage v) v)
            ((seedTrace n).point (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v)
              (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono hav)
              (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point (((Ho n).rescale (c n) (hc n)).toHistory.activeStage v) le_rfl (((Ho
              n).rescale (c n) (hc n)).toHistory.activeStage_mono hvs)) ≤
          riemannianEDistOf (((Ho n).rescale (c n) (hc n)).toHistory.stageMetric (((Ho
            n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point (((Ho n).rescale (c n) (hc n)).toHistory.activeStage (σ n))
                (((Ho n).rescale (c n) (hc n)).toHistory.activeStage_mono (has n)) (((Ho
                  n).rescale (c n) (hc n)).toHistory.activeStage_mono (hsT n)))
              (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)) := by
  obtain ⟨j, yG, hjt, htj, -, -⟩ :=
    Surgery.Topology.RetainedCoreHistory.eventInterior_data (K := fun n => ((Ho n).rescale (c n) (hc n))) σ y
      hev
  have hR1 : Tendsto (fun n => R n * (fun _ : ℕ => (1 : ℝ)) n ^ 2) atTop atTop := by
    simp only [one_pow, mul_one]
    exact tendsto_atTop_mono hRr (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hhalf : ∀ n, (Tn n : ℝ) - (fun _ : ℕ => (1 : ℝ)) n ^ 2 / 2 ≤ (σ n : ℝ) := fun n => by
    have h0 : 0 ≤ L n ^ 2 / R n := div_nonneg (sq_nonneg _) (hRpos n).le
    have h1 := hroom n
    change (Tn n : ℝ) - 1 ^ 2 / 2 ≤ (σ n : ℝ)
    linarith
  have hδ' : ∀ᶠ n in atTop, ∀ (i : Fin ((Ho n).rescale (c n) (hc n)).eventCount),
      ((Ho n).rescale (c n) (hc n)).time i.succ ∈ Icc ((Tn n : ℝ) / 2) (Tn n) →
      ((p n).rescale (c n) (hc n)).recenterConstant *
        ((p n).rescale (c n) (hc n)).delta (((Ho n).rescale (c n) (hc n)).time i.succ) ≤ 1 /
          2 := by
    obtain ⟨Tδ, hTδ⟩ := hδK
    filter_upwards [hTno.eventually_ge_atTop (2 * Tδ)] with n hn i hi
    have e : c n * ((Ho n).rescale (c n) (hc n)).time i.succ = (Ho n).time i.succ := by
      change c n * ((Ho n).time i.succ / c n) = _
      exact mul_div_cancel₀ _ (hc n).ne'
    change (p n).recenterConstant * (p n).delta (c n * ((Ho n).rescale (c n) (hc n)).time
      i.succ) ≤ 1 / 2
    rw [e]
    refine hTδ n _ ?_
    have h1 : (Tn n : ℝ) / 2 * c n ≤ (Ho n).time i.succ := by
      have h := hi.1
      change (Tn n : ℝ) / 2 ≤ (Ho n).time i.succ / c n at h
      exact (le_div_iff₀ (hc n)).mp h
    have h2 : c n * (Tn n : ℝ) = (Tn n : ℝ) / 2 * c n * 2 := by ring
    linarith
  have hsm' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (i : Fin ((Ho n).rescale (c n) (hc
    n)).eventCount),
      ((Ho n).rescale (c n) (hc n)).time i.succ ∈ Icc ((Tn n : ℝ) / 2) (Tn n) →
      ∀ (hi : max 1 (T₀ n / c n) ≤ ((Ho n).rescale (c n) (hc n)).time i.succ) h,
        ((Ho n).recordsKRescale (hc n) (recordsK n) i hi).nominalRadius h ≤
          ε * (q.rescale (c n) (hc n)).neckRadius (Tn n) := by
    intro ε hε
    obtain ⟨T, -, hTsm⟩ := hsmO ε hε
    filter_upwards [hTno.eventually_ge_atTop T] with n hn i hi hi' h
    have hs : 0 < Real.sqrt (c n) := Real.sqrt_pos.mpr (hc n)
    have hti : (Ho n).time i.succ ∈ Icc (c n * (Tn n : ℝ) / 2) (c n * (Tn n : ℝ)) := by
      have h1 := hi.1
      have h2 := hi.2
      change (Tn n : ℝ) / 2 ≤ (Ho n).time i.succ / c n at h1
      change (Ho n).time i.succ / c n ≤ (Tn n : ℝ) at h2
      rw [le_div_iff₀ (hc n)] at h1
      rw [div_le_iff₀ (hc n)] at h2
      constructor
      · calc c n * (Tn n : ℝ) / 2 = (Tn n : ℝ) / 2 * c n := by ring
          _ ≤ _ := h1
      · calc (Ho n).time i.succ ≤ (Tn n : ℝ) * c n := h2
          _ = c n * (Tn n : ℝ) := by ring
    have key := hTsm _ hn n i hti
      (DifferentialGeometry.Analysis.le_of_max_one_div_le_div (hc n) (t := (Ho n).time i.succ) hi') h
    change (recordsK n i _).nominalRadius h / Real.sqrt (c n) ≤
      ε * (q.neckRadius (c n * (Tn n : ℝ)) / Real.sqrt (c n))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right key hs.le
  exact hdistC_of_sep_pin (K := fun n => ((Ho n).rescale (c n) (hc n))) hjt htj rfl σ y R
    (fun _ => rfl) hRpos
    (a₀ := 0) le_rfl
    (fun n => (Ho n).toHistory.hpin_rescale (hc n) (recordsF n) (ha₀ n) (hHI n))
    Tn aSeed haT hsT has pT seedTrace (fun _ => 1) L hL hroom htime hsmall hclock hR1
    (fun n => (Ho n).recordsKRescale (hc n) (recordsK n))
    (fun n => (Ho n).hcanK_rescale (hc n) (recordsK n) (hcanK n)) hacc hrad hord hT₀
    (neck_scale_separation_of_small_at_terminal_time (fun n => (Ho n).recordsKRescale (hc n) (recordsK n))
      (s := fun n => (σ n : ℝ)) (t := fun n => (σ n : ℝ)) (Tn := fun n => (Tn n : ℝ))
      (ρn := fun n => (q.rescale (c n) (hc n)).neckRadius (Tn n))
      hjt (fun n => hsT n) hhalf htime hRpos hR1 hQρ hδ' hsm')

end DifferentialGeometry.RicciFlow.LongTime
