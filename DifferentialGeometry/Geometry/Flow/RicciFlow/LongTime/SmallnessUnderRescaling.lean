module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeparationAtTime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem smallAtTn_rescale {Ko : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {c : ℕ → ℝ}
    {hc : ∀ n, 0 < c n} {T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i (p n))
    (N : DifferentialGeometry.RicciFlow.LongTime.CanonicalCurvatureHypotheses (fun n => (Ko n).toHistory))
    (hnomO : ∀ n (i : Fin (Ko n).eventCount) (hi : T₀ n ≤ (Ko n).time i.succ) h,
      (recordsK n i hi).nominalRadius h = (N.records n i).nominalRadius h)
    {Tn : ℕ → ℝ} (hcT : Tendsto (fun n => c n * Tn n) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount),
      ((Ko n).rescale (c n) (hc n)).time i.succ ∈ Icc (Tn n / 2) (Tn n) →
      ∀ (hi : max 1 (T₀ n / c n) ≤ ((Ko n).rescale (c n) (hc n)).time i.succ) h,
        ((Ko n).recordsKRescale (hc n) (recordsK n) i hi).nominalRadius h ≤
          ε * (N.params.rescale (c n) (hc n)).neckRadius (Tn n) := by
  intro ε hε
  obtain ⟨T, -, hT⟩ := N.recent_cutoff_smallness ε hε
  filter_upwards [hcT.eventually_ge_atTop T] with n hn i hti hi h
  have hcn : 0 < c n := hc n
  have hi0 : T₀ n ≤ (Ko n).time i.succ :=
    DifferentialGeometry.Analysis.le_of_max_one_div_le_div (hc n) (t := (Ko n).time i.succ) hi
  have hlo : c n * Tn n / 2 ≤ (Ko n).time i.succ := by
    have h0 : Tn n / 2 ≤ (Ko n).time i.succ / c n := hti.1
    have h1 := (le_div_iff₀ hcn).mp h0
    linarith [h1]
  have hhi : (Ko n).time i.succ ≤ c n * Tn n := by
    have h1 := hti.2
    change (Ko n).time i.succ / c n ≤ Tn n at h1
    rw [div_le_iff₀ hcn] at h1
    linarith
  have h1 := hT (c n * Tn n) hn n i ⟨hlo, hhi⟩ h
  change (recordsK n i hi0).nominalRadius h / Real.sqrt (c n) ≤
    ε * (N.params.neckRadius (c n * Tn n) / Real.sqrt (c n))
  rw [hnomO n i hi0 h, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 (Real.sqrt_pos.mpr hcn).le

theorem deltaAtTn_rescale {Ko : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {c : ℕ → ℝ}
    {hc : ∀ n, 0 < c n} {p : ℕ → Surgery.Topology.CutoffParameters}
    (N : DifferentialGeometry.RicciFlow.LongTime.CanonicalCurvatureHypotheses (fun n => (Ko n).toHistory))
    (hpδ : ∀ n, (p n).delta = N.params.delta)
    (hprc : ∀ n, (p n).recenterConstant = N.params.recenterConstant)
    {Tn : ℕ → ℝ} (hcT : Tendsto (fun n => c n * Tn n) atTop atTop) :
    ∀ᶠ n in atTop, ∀ (i : Fin ((Ko n).rescale (c n) (hc n)).eventCount),
      ((Ko n).rescale (c n) (hc n)).time i.succ ∈ Icc (Tn n / 2) (Tn n) →
      ((p n).rescale (c n) (hc n)).recenterConstant *
        ((p n).rescale (c n) (hc n)).delta
          (((Ko n).rescale (c n) (hc n)).time i.succ) ≤ 1 / 2 := by
  obtain ⟨Tδ, hδ⟩ := recenter_delta_tail_of_common hpδ hprc N.delta_tendsto
  filter_upwards [hcT.eventually_ge_atTop (2 * Tδ)] with n hn i hti
  have hcn : 0 < c n := hc n
  have hlo : c n * Tn n / 2 ≤ (Ko n).time i.succ := by
    have h0 : Tn n / 2 ≤ (Ko n).time i.succ / c n := hti.1
    have h1 := (le_div_iff₀ hcn).mp h0
    linarith [h1]
  change (p n).recenterConstant *
    ((p n).rescale (c n) (hc n)).delta ((Ko n).time i.succ / c n) ≤ 1 / 2
  rw [((p n).rescale_eval (c n) (hc n) ((Ko n).time i.succ)).1]
  exact hδ n _ (by linarith)

theorem hdistC_of_smallAtTn_rescale (Ko : ℕ → Surgery.Topology.RetainedCoreHistory.{u}) (c : ℕ → ℝ)
    (hc : ∀ n, 0 < c n) {T₀ : ℕ → ℝ} {p : ℕ → Surgery.Topology.CutoffParameters}
    (recordsK : ∀ n (i : Fin (Ko n).eventCount), T₀ n ≤ (Ko n).time i.succ →
      Surgery.Topology.GeometricCutoffRecord (Ko n).toHistory i (p n))
    (N : DifferentialGeometry.RicciFlow.LongTime.CanonicalCurvatureHypotheses (fun n => (Ko n).toHistory))
    (hnomO : ∀ n (i : Fin (Ko n).eventCount) (hi : T₀ n ≤ (Ko n).time i.succ) h,
      (recordsK n i hi).nominalRadius h = (N.records n i).nominalRadius h)
    (hpδ : ∀ n, (p n).delta = N.params.delta)
    (hprc : ∀ n, (p n).recenterConstant = N.params.recenterConstant)
    {j : ∀ n, Fin ((Ko n).rescale (c n) (hc n)).eventCount} {t : ℕ → ℝ}
    (hjt : ∀ n, ((Ko n).rescale (c n) (hc n)).time (j n).castSucc < t n) (htj : ∀ n, t n < ((Ko
      n).rescale (c n) (hc n)).time (j n).succ)
    (σ : ∀ n, Icc (0 : ℝ) ((Ko n).rescale (c n) (hc n)).toHistory.horizon) (y : ∀ n, (((Ko
      n).rescale (c n) (hc n)).toHistory.stageAt (σ
        n)).Carrier)
    (R : ℕ → ℝ) (hσ : ∀ n, (σ n : ℝ) = t n) (hRpos : ∀ n, 0 < R n)
    (d : DifferentialGeometry.RicciFlow.LongTime.NoncollapsedCanonicalHypotheses (fun n => ((Ko n).rescale (c n) (hc n)).toHistory) σ
      y R
      hRpos)
    (Tn aSeed : ∀ n, Icc (0 : ℝ) ((Ko n).rescale (c n) (hc n)).toHistory.horizon) (haT : ∀ n,
      aSeed n ≤ Tn n)
    (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (pT : ∀ n, (((Ko n).rescale (c n) (hc n)).toHistory.stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace ((Ko n).rescale (c n) (hc n)).toHistory (((Ko
      n).rescale (c n) (hc n)).toHistory.activeStage (aSeed n))
      (((Ko n).rescale (c n) (hc n)).toHistory.activeStage (Tn n)) (((Ko n).rescale (c n)
        (hc n)).toHistory.activeStage_mono (haT n)) (pT n))
    (r L : ℕ → ℝ) (hL : Tendsto L atTop atTop)
    (hroom : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ σ n - L n ^ 2 / R n)
    (htime : ∀ n, 2 * r n ^ 2 < (Tn n : ℝ))
    (hsmall : ∀ n, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature ((Ko n).rescale (c n) (hc
      n)).toHistory (Tn n) (pT n) (r n))
    (hclock : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (hRr : Tendsto (fun n => R n * r n ^ 2) atTop atTop)
    (hcanK : ∀ n i hi b,
      (((Ko n).recordsKRescale (hc n) (recordsK n) i hi).static b).hasCanonicalWindow)
    (hacc : ∀ n : ℕ, ((p n).rescale (c n) (hc n)).modelAccuracy ≤ 1 / ((n : ℝ) + 1))
    (hrad : ∀ n : ℕ, (n : ℝ) + 1 ≤ ((p n).rescale (c n) (hc n)).modelRadius)
    (hord : ∀ n : ℕ, n + 2 ≤ ((p n).rescale (c n) (hc n)).modelOrder)
    (hT₀ : ∀ B : ℝ, ∀ᶠ n in atTop, max 1 (T₀ n / c n) ≤ (σ n : ℝ) - B / R n)
    (hcT : Tendsto (fun n => c n * (Tn n : ℝ)) atTop atTop)
    (hsel4 : ∀ n,
      R n ≤ ((N.params.rescale (c n) (hc n)).neckRadius (Tn n) ^ 2)⁻¹) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ D T Kc : ℝ, 0 < D → 0 < T → 0 ≤ Kc →
      (∀ᶠ n in map φ atTop, ((Ko n).rescale (c n) (hc n)).toHistory.isTracedRegion (σ n) (y n)
        (2 * D / Real.sqrt (R n))
        (T / R n) (Kc * R n)) → ∀ᶠ n in map φ atTop,
      ∀ x ∈ riemannianBallOf (((Ko n).rescale (c n) (hc n)).toHistory.stageMetric (((Ko
        n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ
          n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) ((Ko n).rescale (c n) (hc n)).toHistory.horizon) (hav : aSeed n ≤ v)
        (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace ((Ko n).rescale (c n) (hc n)).toHistory (((Ko n).rescale (c
        n) (hc n)).toHistory.activeStage v) (((Ko n).rescale (c n) (hc
        n)).toHistory.activeStage (σ n))
          (((Ko n).rescale (c n) (hc n)).toHistory.activeStage_mono hvs) x,
        riemannianEDistOf (((Ko n).rescale (c n) (hc n)).toHistory.stageMetric (((Ko
          n).rescale (c n) (hc n)).toHistory.activeStage v) v)
            ((seedTrace n).point (((Ko n).rescale (c n) (hc n)).toHistory.activeStage v) (((Ko
              n).rescale (c n) (hc n)).toHistory.activeStage_mono
                hav)
              (((Ko n).rescale (c n) (hc n)).toHistory.activeStage_mono (hvs.trans (hsT n))))
            (tr.point (((Ko n).rescale (c n) (hc n)).toHistory.activeStage v) le_rfl (((Ko
              n).rescale (c n) (hc n)).toHistory.activeStage_mono
                hvs)) ≤
          riemannianEDistOf (((Ko n).rescale (c n) (hc n)).toHistory.stageMetric (((Ko
            n).rescale (c n) (hc n)).toHistory.activeStage (σ n)) (σ n))
              ((seedTrace n).point (((Ko n).rescale (c n) (hc n)).toHistory.activeStage (σ n))
                (((Ko n).rescale (c n) (hc n)).toHistory.activeStage_mono (has n))
                (((Ko n).rescale (c n) (hc n)).toHistory.activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / 4 / Real.sqrt (R n)) := by
  have hhalf : ∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) := fun n => by
    have : 0 ≤ L n ^ 2 / R n := div_nonneg (sq_nonneg _) (hRpos n).le
    linarith [hroom n]
  have htT : ∀ n, t n ≤ (Tn n : ℝ) := fun n => by
    rw [← hσ n]
    exact hsT n
  exact hdistC_of_sep hjt htj rfl σ y R hσ hRpos d Tn aSeed haT hsT has pT seedTrace r L hL
    hroom htime hsmall hclock hRr
    (T₀ := fun n => max 1 (T₀ n / c n)) (p := fun n => (p n).rescale (c n) (hc n))
    (fun n => (Ko n).recordsKRescale (hc n) (recordsK n)) hcanK hacc hrad hord hT₀
    (neck_scale_separation_of_small_at_terminal_time (K := fun n => (Ko n).rescale (c n) (hc n))
      (fun n => (Ko n).recordsKRescale (hc n) (recordsK n))
      (s := fun n => (σ n : ℝ)) (Tn := fun n => (Tn n : ℝ))
      (ρn := fun n => (N.params.rescale (c n) (hc n)).neckRadius (Tn n))
      hjt htT hhalf htime hRpos hRr hsel4
      (deltaAtTn_rescale N hpδ hprc hcT) (smallAtTn_rescale recordsK N hnomO hcT))

end DifferentialGeometry.RicciFlow.LongTime
