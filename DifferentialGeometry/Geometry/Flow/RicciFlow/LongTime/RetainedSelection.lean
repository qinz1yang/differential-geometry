module

public import DifferentialGeometry.Topology.Filter.AtTop
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalSelection

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem selection_step_retained (H : ObservedHistory.{u}) (q : Surgery.Topology.CutoffParameters)
    {eps C1 C2 C1' C2' : ℝ} (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2')
    {Ctime Ctime' : ℝ≥0} (hCtime : Ctime ≤ Ctime')
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hcanonical : ∀ (v : Icc (0 : ℝ) H.horizon) (z : (H.stageAt v).Carrier),
      (q.neckRadius v ^ 2)⁻¹ < metricScalarAt (H.stageMetric (H.activeStage v) v) z →
      ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps)
    (hderivative : ∀ (v : Icc (0 : ℝ) H.horizon) (z : (H.stageAt v).Carrier),
      H.time (H.activeStage v) < (v : ℝ) → (v : ℝ) < H.horizon →
      (q.neckRadius v ^ 2)⁻¹ < metricScalarAt (H.stageMetric (H.activeStage v) v) z →
      |derivWithin (fun t => metricScalarAt (H.stageMetric (H.activeStage v) t) z)
        (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt (H.stageMetric (H.activeStage v) v) z ^ 2)
    (T : Icc (0 : ℝ) H.horizon) (p : (H.stageAt T).Carrier) (r A : ℝ) (hr : 0 < r) (hA : 0 < A)
    (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ T)
    (haSeed : (aSeed : ℝ) = (T : ℝ) - r ^ 2)
    (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage T)
      (H.activeStage_mono haT) p)
    (x : (H.stageAt T).Carrier)
    (hx : x ∈ riemannianBallOf (H.stageMetric (H.activeStage T) T) p (A * r))
    (hR : 0 < metricScalarAt (H.stageMetric (H.activeStage T) T) x)
    (hbad : ¬ H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' T x) :
    ∃ (s : Icc (0 : ℝ) H.horizon) (has : aSeed ≤ s) (hsT : s ≤ T)
      (y : (H.stageAt s).Carrier),
    (¬ H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' s y) ∧
    0 < metricScalarAt (H.stageMetric (H.activeStage s) s) y ∧
    metricScalarAt (H.stageMetric (H.activeStage T) T) x ≤
      metricScalarAt (H.stageMetric (H.activeStage s) s) y ∧
    metricScalarAt (H.stageMetric (H.activeStage s) s) y ≤ (q.neckRadius T ^ 2)⁻¹ ∧
    (T : ℝ) - r ^ 2 / 2 ≤ (s : ℝ) -
      (Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage T) T) x * r ^ 2) / 4) ^ 2 /
        metricScalarAt (H.stageMetric (H.activeStage s) s) y ∧
    y ∈ riemannianBallOf (H.stageMetric (H.activeStage s) s)
      (seedTrace.point (H.activeStage s) (H.activeStage_mono has) (H.activeStage_mono hsT))
      ((A + 1) * r) ∧
    ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvs : v ≤ s),
      (s : ℝ) -
        (Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage T) T) x * r ^ 2) / 4) ^ 2 /
          metricScalarAt (H.stageMetric (H.activeStage s) s) y ≤ (v : ℝ) →
    ∀ z : (H.stageAt v).Carrier,
      riemannianEDistOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav)
            (H.activeStage_mono (hvs.trans hsT))) z ≤
        riemannianEDistOf (H.stageMetric (H.activeStage s) s)
            (seedTrace.point (H.activeStage s) (H.activeStage_mono has)
              (H.activeStage_mono hsT)) y +
          ENNReal.ofReal
            ((Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage T) T) x * r ^ 2) / 4) /
              Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage s) s) y)) →
      4 * metricScalarAt (H.stageMetric (H.activeStage s) s) y ≤
        metricScalarAt (H.stageMetric (H.activeStage v) v) z →
      H.HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z := by
  have hL : 0 < Real.sqrt (metricScalarAt (H.stageMetric (H.activeStage T) T) x * r ^ 2) / 4 :=
    div_pos (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
  obtain ⟨s, has, hsT, y, hbad', hQ, hRQ, hQρ, -, hwin, -, hball, hgood⟩ :=
    H.exists_localized_canonical_time_control_point_selection q hC1 hC2 hCtime hanti
      hcanonical hderivative T p r A _ hr hA hL aSeed haT haSeed seedTrace x hx hR hbad
      (selection_htime hR) (selection_hspace hR hr)
  exact ⟨s, has, hsT, y, hbad', hQ, hRQ, hQρ, hwin, hball, hgood⟩

theorem selection_of_bad_sequence_retained {Kh : ℕ → ObservedHistory.{u}}
    (q : ℕ → Surgery.Topology.CutoffParameters)
    {eps C1 C2 C1' C2' : ℝ} (hC1 : C1 ≤ C1') (hC2 : C2 ≤ C2')
    {Ctime Ctime' : ℝ≥0} (hCtime : Ctime ≤ Ctime')
    (hanti : ∀ n, AntitoneOn (q n).neckRadius (Ici 0))
    (hcanonical : ∀ n (v : Icc (0 : ℝ) (Kh n).horizon) (z : ((Kh n).stageAt v).Carrier),
      ((q n).neckRadius v ^ 2)⁻¹ < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
      ∃ W : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage v) v) eps C1 C2 z,
        W.capTubeHasNeckChart eps)
    (hderivative : ∀ n (v : Icc (0 : ℝ) (Kh n).horizon) (z : ((Kh n).stageAt v).Carrier),
      (Kh n).time ((Kh n).activeStage v) < (v : ℝ) → (v : ℝ) < (Kh n).horizon →
      ((q n).neckRadius v ^ 2)⁻¹ < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
      |derivWithin (fun t => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) t) z)
        (Iic (v : ℝ)) v| ≤
        Ctime * metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z ^ 2)
    (Tn : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (pT : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (r : ℕ → ℝ) (A : ℝ) (hr : ∀ n, 0 < r n) (hA : 0 < A)
    (aSeed : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (haT : ∀ n, aSeed n ≤ Tn n)
    (haSeed : ∀ n, (aSeed n : ℝ) = (Tn n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, Surgery.Topology.BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (x : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (hx : ∀ n, x n ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n))
      (pT n) (A * r n))
    (hR : ∀ n, 0 < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (x n))
    (hbad : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (Tn n) (x n))
    (hdiv : Tendsto (fun n => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n))
      (Tn n)) (x n) * r n ^ 2) atTop atTop) :
    ∃ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
      (R : ℕ → ℝ) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n) (L : ℕ → ℝ),
      ((∀ n, R n = metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)) ∧
      (∀ n, 0 < R n) ∧
      (∀ n, metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (x n) ≤
        R n) ∧
      (∀ n, R n ≤ ((q n).neckRadius (Tn n) ^ 2)⁻¹) ∧
      Tendsto L atTop atTop ∧
      (∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (σ n) (y n)) ∧
      (∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
        ∀ z : ((Kh n).stageAt v).Carrier,
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
              ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
                ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
            riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
                ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                  ((Kh n).activeStage_mono (hsT n))) (y n) +
              ENNReal.ofReal (L n / Real.sqrt (R n)) →
          4 * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
          (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z) ∧
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n) ∧
      (∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T / R n) ∧
      Tendsto (fun n => R n * ((σ n : ℝ) - ((Tn n : ℝ) - r n ^ 2 / 2))) atTop atTop ∧
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop) ∧
      (∀ n, L n = Real.sqrt (metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n))
        (Tn n)) (x n) * r n ^ 2) / 4) ∧
      (∀ n, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - L n ^ 2 / R n) ∧
      (∀ n, y n ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
        ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
          ((Kh n).activeStage_mono (hsT n))) ((A + 1) * r n)) := by
  have key := fun n => selection_step_retained (Kh n) (q n) hC1 hC2 hCtime (hanti n)
    (hcanonical n) (hderivative n) (Tn n) (pT n) (r n) A (hr n) hA (aSeed n) (haT n) (haSeed n)
    (seedTrace n) (x n) (hx n) (hR n) (hbad n)
  choose σ has hsT y hsel hQ hRQ hQρ hwin hball hgood using key
  set R0 : ℕ → ℝ := fun n =>
    metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (x n) with hR0def
  have hL : Tendsto (fun n => Real.sqrt (R0 n * r n ^ 2) / 4) atTop atTop :=
    tendsto_sqrt_div_atTop hdiv (by norm_num)
  have hwin' : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (Tn n : ℝ) - r n ^ 2 / 2 ≤ (σ n : ℝ) - T /
      metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n) := by
    intro T hT
    filter_upwards [hL.eventually_ge_atTop (max 1 T)] with n hn
    exact window_of_large_L (hQ n) (hwin n) hn
  refine ⟨σ, y, fun n => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
    (y n), hsT, has, fun n => Real.sqrt (R0 n * r n ^ 2) / 4,
    ⟨fun _ => rfl, hQ, hRQ, hQρ, hL, hsel, hgood, ?_, hwin', ?_, ?_⟩, fun _ => rfl, hwin, hball⟩
  · intro T hT
    filter_upwards [hwin' T hT] with n hn
    have h2 : (0 : ℝ) ≤ r n ^ 2 := sq_nonneg _
    rw [haSeed n]
    linarith
  · refine tendsto_atTop_mono (fun n => ?_) (hL.atTop_mul_atTop₀ hL)
    exact window_room (hQ n) (hwin n)
  · have h200 : Tendsto (fun n => Real.sqrt (R0 n * r n ^ 2) / 200) atTop atTop :=
      tendsto_sqrt_div_atTop hdiv (by norm_num)
    refine tendsto_atTop_mono (fun n => ?_) h200
    have hs : Real.sqrt (R0 n) ≤ Real.sqrt
        (metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)) :=
      Real.sqrt_le_sqrt (hRQ n)
    rw [Real.sqrt_mul (hR n).le, Real.sqrt_sq (hr n).le]
    have := (hr n).le
    nlinarith [Real.sqrt_nonneg (R0 n)]



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
