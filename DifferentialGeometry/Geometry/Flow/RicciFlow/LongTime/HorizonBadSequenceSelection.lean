module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.EarlierGoodTraceLocal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BoundaryTimeControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ObservedHistoryExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalSelection
public import DifferentialGeometry.Analysis.Asymptotics.Thresholds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Neck (SpatialCanonicalWitness)

namespace ObservedHistory

theorem exists_position_of_lt_horizon (H : ObservedHistory.{u})
    (σ : Icc (0 : ℝ) H.horizon) (hlt : (σ : ℝ) < H.horizon) :
    (∃ j : Fin H.eventCount, H.time j.castSucc < (σ : ℝ) ∧ (σ : ℝ) < H.time j.succ) ∨
    (H.time (Fin.last H.eventCount) < (σ : ℝ) ∧ (σ : ℝ) < H.horizon) ∨
    (∃ m : Fin (H.eventCount + 1), (σ : ℝ) = H.time m) := by
  obtain ⟨h0, hH⟩ := σ.2
  rcases DifferentialGeometry.Topology.exists_mem_Ioo_or_eq_of_strictMono H.time_strictMono
    (by rw [H.time_zero]; exact h0) hH with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h.2 hlt.ne

theorem exists_strictMono_noHorizon {Kh : ℕ → ObservedHistory.{u}}
    (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (hlt : ∀ n, (σ n : ℝ) < (Kh n).horizon) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ((∀ n, ∃ j : Fin (Kh (ψ n)).eventCount, (Kh (ψ n)).time j.castSucc < (σ (ψ n) : ℝ) ∧
          (σ (ψ n) : ℝ) < (Kh (ψ n)).time j.succ) ∨
        (∀ n, (Kh (ψ n)).time (Fin.last (Kh (ψ n)).eventCount) < (σ (ψ n) : ℝ) ∧
          (σ (ψ n) : ℝ) < (Kh (ψ n)).horizon) ∨
        (∀ n, ∃ m : Fin ((Kh (ψ n)).eventCount + 1), (σ (ψ n) : ℝ) = (Kh (ψ n)).time m)) := by
  obtain ⟨ψ, hψ, h | h | h | h⟩ := exists_strictMono_position σ
  · exact ⟨ψ, hψ, Or.inl h⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inl h)⟩
  · exact ⟨ψ, hψ, Or.inr (Or.inr h)⟩
  · exact absurd (h 0) (hlt (ψ 0)).ne

theorem hwit_hderiv_of_selection_split {eps C1' C2' : ℝ} {Ctime' : ℝ≥0}
    (Kh : ℕ → ObservedHistory.{u}) (Tn aSeed σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
    (haT : ∀ n, aSeed n ≤ Tn n) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n)
    (p : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (p n))
    (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier) (R L : ℕ → ℝ) (hR : ∀ n, 0 < R n)
    (hL : Tendsto L atTop atTop)
    (hgoodS : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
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
        ∃ W : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage v) v) eps C1' C2' z,
          W.capTubeHasNeckChart eps)
    (hgoodF : ∀ n, ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
      (v : ℝ) < σ n → (σ n : ℝ) - L n ^ 2 / R n ≤ (v : ℝ) →
      ∀ z : ((Kh n).stageAt v).Carrier,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n)))) z ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n)) →
        4 * R n ≤ metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v) z →
        (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' v z)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (aSeed n : ℝ) ≤ σ n - T / R n)
    (hdist : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hav : aSeed n ≤ v) (hvs : v ≤ σ n),
        (σ n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
          ((Kh n).activeStage_mono hvs) x,
        riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage v) v)
            ((seedTrace n).point ((Kh n).activeStage v) ((Kh n).activeStage_mono hav)
              ((Kh n).activeStage_mono (hvs.trans (hsT n))))
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvs)) ≤
          riemannianEDistOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n))
              ((seedTrace n).point ((Kh n).activeStage (σ n)) ((Kh n).activeStage_mono (has n))
                ((Kh n).activeStage_mono (hsT n))) (y n) +
            ENNReal.ofReal (L n / Real.sqrt (R n))) :
    (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
      (v : ℝ) < σ n → (Kh n).time ((Kh n).activeStage v) < v →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
        ((Kh n).activeStage_mono hvt) x,
        4 * R n < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) →
        ∃ Wt : SpatialCanonicalWitness ((Kh n).stageMetric ((Kh n).activeStage v) v) eps C1' C2'
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)),
          Wt.capTubeHasNeckChart eps) ∧
    (∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (Kh n).horizon) (hvt : v ≤ σ n), (σ n : ℝ) - T / R n ≤ v →
      (v : ℝ) < σ n → (Kh n).time ((Kh n).activeStage v) < v →
      ∀ tr : BackwardPointTrace (Kh n) ((Kh n).activeStage v) ((Kh n).activeStage (σ n))
        ((Kh n).activeStage_mono hvt) x,
        4 * R n < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
          (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) →
        |derivWithin (fun v' => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v')
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)))
          (Iic (v : ℝ)) v| ≤
          Ctime' * metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage v) v)
            (tr.point ((Kh n).activeStage v) le_rfl ((Kh n).activeStage_mono hvt)) ^ 2)  := by
  refine ⟨fun D T hD hT => ?_, fun D T hD hT => ?_⟩
  · filter_upwards [DifferentialGeometry.Analysis.eventually_le_sq_and_le_of_tendsto_atTop hL T D, hwin T hT, hdist D T hD hT]
      with n hn hw hd
    intro x hx v hvt hTv _ _ tr hq
    have hav : aSeed n ≤ v := hw.trans hTv
    have hLθ : (σ n : ℝ) - L n ^ 2 / R n ≤ (σ n : ℝ) - T / R n :=
      sub_le_sub_left (div_le_div_of_nonneg_right hn.1 (hR n).le) _
    exact hgoodS n v hav hvt (hLθ.trans hTv) _ (hd x hx v hav hvt hTv tr) hq.le
  · filter_upwards [DifferentialGeometry.Analysis.eventually_le_sq_and_le_of_tendsto_atTop hL T D, hwin T hT, hdist D T hD hT]
      with n hn hw hd
    intro x hx v hvt hTv hvσ hage tr hq
    have hav : aSeed n ≤ v := hw.trans hTv
    have hLθ : (σ n : ℝ) - L n ^ 2 / R n ≤ (σ n : ℝ) - T / R n :=
      sub_le_sub_left (div_le_div_of_nonneg_right hn.1 (hR n).le) _
    exact (hgoodF n v hav hvt hvσ (hLθ.trans hTv) _ (hd x hx v hav hvt hTv tr) hq.le).2 hage
      (hvσ.trans_le (σ n).2.2)

theorem selection_of_horizon_bad_sequence {Kh Ko : ℕ → ObservedHistory.{u}}
    {ae : ∀ n, Icc (0 : ℝ) (Kh n).horizon}
    (Rext : ∀ n, ((Kh n).restrict (ae n)).SamePresentation (Ko n))
    (hext : ∀ n, (ae n : ℝ) < (Kh n).horizon) (q : ℕ → CutoffParameters)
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
    (seedTrace : ∀ n, BackwardPointTrace (Kh n) ((Kh n).activeStage (aSeed n))
      ((Kh n).activeStage (Tn n)) ((Kh n).activeStage_mono (haT n)) (pT n))
    (x : ∀ n, ((Kh n).stageAt (Tn n)).Carrier)
    (hx : ∀ n, x n ∈ riemannianBallOf ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n))
      (pT n) (A * r n))
    (hR : ∀ n, 0 < metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n)) (Tn n)) (x n))
    (To : ∀ n, Icc (0 : ℝ) (Ko n).horizon) (xo : ∀ n, ((Ko n).stageAt (To n)).Carrier)
    (hbo : ∀ n, ¬ (Ko n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (To n) (xo n))
    (hTT : ∀ n, (Tn n : ℝ) = To n) (hxx : ∀ n, HEq (xo n) (x n))
    (hdiv : Tendsto (fun n => metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (Tn n))
      (Tn n)) (x n) * r n ^ 2) atTop atTop) :
    ∃ (σ : ∀ n, Icc (0 : ℝ) (Kh n).horizon) (y : ∀ n, ((Kh n).stageAt (σ n)).Carrier)
      (R : ℕ → ℝ) (hsT : ∀ n, σ n ≤ Tn n) (has : ∀ n, aSeed n ≤ σ n) (L : ℕ → ℝ),
      (∀ n, (σ n : ℝ) < (Kh n).horizon) ∧
      (∀ n, R n = metricScalarAt ((Kh n).stageMetric ((Kh n).activeStage (σ n)) (σ n)) (y n)) ∧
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
      Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop  := by
  have hbad : ∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1' C2' Ctime' (Tn n) (x n) :=
    fun n => ext_not_good_ext_of_not_good (Rext n) (To n) (Tn n) (hTT n) (hxx n) (hbo n)
  obtain ⟨σ, y, Rr, hsT, has, L, h⟩ := selection_of_bad_sequence q hC1 hC2 hCtime hanti
    hcanonical hderivative Tn pT r A hr hA aSeed haT haSeed seedTrace x hx hR hbad hdiv
  refine ⟨σ, y, Rr, hsT, has, L, fun n => ?_, h⟩
  have hTa : (Tn n : ℝ) ≤ ae n := by
    rw [hTT n]
    exact (To n).2.2.trans (Rext n).horizon_eq.symm.le
  exact lt_of_le_of_lt ((hsT n).trans hTa) (hext n)

theorem false_of_selection_ext {Ko Kh : ℕ → ObservedHistory.{u}}
    {ae : ∀ n, Icc (0 : ℝ) (Kh n).horizon}
    (Rext : ∀ n, ((Kh n).restrict (ae n)).SamePresentation (Ko n))
    (hext : ∀ n, (ae n : ℝ) < (Kh n).horizon) {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (σo : ∀ n, Icc (0 : ℝ) (Ko n).horizon) (yo : ∀ n, ((Ko n).stageAt (σo n)).Carrier)
    (hselo : ∀ n, ¬ (Ko n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (σo n) (yo n))
    (hclose : ∀ (σ' : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
      (y' : ∀ n, ((Kh n).stageAt (σ' n)).Carrier), (∀ n, (σ' n : ℝ) < (Kh n).horizon) →
      (∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (σ' n) (y' n)) → False) :
    False := by
  let σ' : ∀ n, Icc (0 : ℝ) (Kh n).horizon := fun n =>
    ⟨σo n, (σo n).2.1, (σo n).2.2.trans (horizon_le_of_samePresentation_restrict (Rext n))⟩
  choose y' hy' using fun n => ext_exists_point (Rext n) (σo n) (σ' n) rfl (yo n)
  exact hclose σ' y' (fun n => ext_lt_horizon (Rext n) (hext n) (σo n) (σ' n) rfl)
    (fun n => ext_not_good_ext_of_not_good (Rext n) (σo n) (σ' n) rfl (hy' n) (hselo n))

theorem false_of_selection_horizon {Ko Kh : ℕ → ObservedHistory.{u}}
    {ae : ∀ n, Icc (0 : ℝ) (Kh n).horizon}
    (Rext : ∀ n, ((Kh n).restrict (ae n)).SamePresentation (Ko n))
    (hext : ∀ n, (ae n : ℝ) < (Kh n).horizon) {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (σo : ∀ n, Icc (0 : ℝ) (Ko n).horizon) (yo : ∀ n, ((Ko n).stageAt (σo n)).Carrier)
    (hhor : ∀ n, (σo n : ℝ) = (Ko n).horizon)
    (hselo : ∀ n, ¬ (Ko n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (σo n) (yo n))
    (hclose : ∀ (σ' : ∀ n, Icc (0 : ℝ) (Kh n).horizon)
      (y' : ∀ n, ((Kh n).stageAt (σ' n)).Carrier), (∀ n, (σ' n : ℝ) < (Kh n).horizon) →
      (∀ n, ¬ (Kh n).HasSpatialCanonicalTimeControl eps C1 C2 Ctime (σ' n) (y' n)) → False) :
    False := by
  let σ' : ∀ n, Icc (0 : ℝ) (Kh n).horizon := fun n =>
    ⟨σo n, (σo n).2.1, (σo n).2.2.trans (horizon_le_of_samePresentation_restrict (Rext n))⟩
  choose y' hy' using fun n => ext_exists_point (Rext n) (σo n) (σ' n) rfl (yo n)
  have hsp : ∀ n, ¬ ∃ W : SpatialCanonicalWitness ((Ko n).stageMetric ((Ko n).activeStage (σo n))
      (σo n)) eps C1 C2 (yo n), W.capTubeHasNeckChart eps := fun n =>
    (not_hasSpatialCanonicalTimeControl_iff_of_boundary (Or.inr (hhor n))).mp (hselo n)
  exact hclose σ' y' (fun n => ext_lt_horizon (Rext n) (hext n) (σo n) (σ' n) rfl)
    (fun n => ext_not_good_of_not_spatial (Rext n) (σo n) (σ' n) rfl (hy' n) (hsp n))

section Tower

variable {P : OrientedThreeStage.{u}} {g : P.Metric} (T : RetainedCoreObservationTower P g)

theorem false_of_selection_horizon_tower {eps C1 C2 : ℝ} {Ctime : ℝ≥0}
    (σo : ∀ n, Icc (0 : ℝ) (T.history n).toHistory.horizon)
    (yo : ∀ n, ((T.history n).toHistory.stageAt (σo n)).Carrier)
    (hhor : ∀ n, (σo n : ℝ) = (T.history n).toHistory.horizon)
    (hselo : ∀ n, ¬ (T.history n).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ctime
      (σo n) (yo n))
    (hclose : ∀ (σ' : ∀ n, Icc (0 : ℝ) (T.history (n + 1)).toHistory.horizon)
      (y' : ∀ n, ((T.history (n + 1)).toHistory.stageAt (σ' n)).Carrier),
      (∀ n, (σ' n : ℝ) < (T.history (n + 1)).toHistory.horizon) →
      (∀ n, ¬ (T.history (n + 1)).toHistory.HasSpatialCanonicalTimeControl eps C1 C2 Ctime
        (σ' n) (y' n)) → False) :
    False :=
  false_of_selection_horizon (fun n => T.successor n) (tower_ext_lt_horizon T) σo yo hhor
    hselo hclose

end Tower

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
