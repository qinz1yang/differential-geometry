module

public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimit
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (isParabolicallyRmControlledBall_of_isScaledSurvivorData)

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (mem_Icc_of_mem_window riemannianBallOf_scaleMetric_eq riemannianClosedBallOf_scaleMetric_eq)

universe u

open scoped TopologicalSpace.Opens

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.volume_ball_ge_of_survivor_maps_of_traced_kappa (H : EventData.ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) {R θ : ℝ} (hR : 0 < R) {W : Opens (H.stageAt t).Carrier}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel W}
    (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t) (ha : (a : ℝ) = t - θ / R)
    (f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → W →
      (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j))
    (hinj : ∀ j, Function.Injective (f j))
    (hc : ∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
        (hl : i.succ ≤ H.activeStage t), ∀ x : W,
      (H.event i).RegularCrossing (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
        (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x))
    (hlast : ∀ x : W, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val)
    (hp : ∀ s ∈ Icc (-θ) 0, ∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
      (t : ℝ) + s / R ∈ H.stageDomain j.val →
        g s = scaleMetric R hR
          (localPullMetric (H.stageMetric j.val ((t : ℝ) + s / R)) (f j) (hf j)))
    {κ ρnc : ℝ} (hκ : 0 ≤ κ)
    (hkappa : ∀ x : W, ∀ (v : Icc (0 : ℝ) H.horizon) (hvt : v ≤ t), a ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace H (H.activeStage v) (H.activeStage t)
        (H.activeStage_mono hvt) x.val,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc →
        H.isParabolicallyRmControlledBall v
          (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v)
            (tr.point (H.activeStage v) le_rfl (H.activeStage_mono hvt)) r'')
    {σ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρnc * Real.sqrt R) (hwin : -θ ≤ σ - r ^ 2)
    (hσ : σ ≤ 0)
    (z : W) (hcpt : IsCompact (riemannianClosedBallOf (g σ) z r))
    (hcurv : ∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (g σ) z r,
      r ^ 4 * curvDerivNormSq 0 (g s) w ≤ 1) :
    ENNReal.ofReal (κ * r ^ 3) ≤
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel W (g σ)
        (riemannianBallOf (g σ) z r) := by
  let _ : MeasurableSpace W := borel W
  have _ : BorelSpace W := ⟨rfl⟩
  have hsR := Real.sqrt_pos.mpr hR
  have hσθ : σ ∈ Icc (-θ) 0 := ⟨by nlinarith, hσ⟩
  have hvI := EventData.ObservedHistory.mem_Icc_of_mem_window hR ha hσθ
  let vI : Icc (0 : ℝ) H.horizon := ⟨(t : ℝ) + σ / R, a.2.1.trans hvI.1, hvI.2.trans t.2.2⟩
  have hav : a ≤ vI := hvI.1
  have hvt : vI ≤ t := hvI.2
  let j : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage vI, H.activeStage_mono hav, H.activeStage_mono hvt⟩
  have hgσ := hp σ hσθ j (H.activeStage_mem vI)
  set G := H.stageMetric j.val ((t : ℝ) + σ / R) with hG
  set r' := r / Real.sqrt R with hr'
  have hr'0 : 0 < r' := div_pos hr hsR
  have hsr : Real.sqrt R * r' = r := by rw [hr']; field_simp
  have hcpt' : IsCompact (riemannianClosedBallOf (localPullMetric G (f j) (hf j)) z r') := by
    rw [hgσ, EventData.ObservedHistory.riemannianClosedBallOf_scaleMetric_eq] at hcpt
    exact hcpt
  have hball' : riemannianBallOf (g σ) z r =
      riemannianBallOf (localPullMetric G (f j) (hf j)) z r' := by
    rw [hgσ, EventData.ObservedHistory.riemannianBallOf_scaleMetric_eq]
  let tr0 : Surgery.Topology.BackwardPointTrace H (H.activeStage a) (H.activeStage t)
      (H.activeStage_mono hat) z.val :=
    { point := fun k hk hl => f ⟨k, hk, hl⟩ z
      endpoint_eq := hlast z
      crossing := fun i hi hl => hc i hi hl z }
  let tr := tr0.restrictFirst (H.activeStage_mono hav) (H.activeStage_mono hvt)
  have htrpt : tr.point (H.activeStage vI) le_rfl (H.activeStage_mono hvt) = f j z := rfl
  have hsmall : ∀ r'' ∈ Ioo 0 r', ENNReal.ofReal (κ * r'' ^ 3) ≤
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel W (localPullMetric G (f j) (hf j))
        (riemannianBallOf (localPullMetric G (f j) (hf j)) z r') := by
    intro r'' hr''
    have himg := Geometry.Metric.image_riemannianBallOf_localPullMetric G (f j) (hf j) (hinj j) z
      hr''.1 hr''.2 hcpt'
    have hmeas : MeasurableSet (riemannianBallOf (localPullMetric G (f j) (hf j)) z r'') :=
      (isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ z)
        continuous_const).measurableSet
    have hveq := Geometry.Measure.riemannianVolumeMeasure_image_eq_of_injective_local_isometry
      (localPullMetric G (f j) (hf j)) G (f j) (hf j) (hinj j)
      (fun x v w => localPullMetric_inner G (f j) (hf j) x v w) hmeas
    rw [himg] at hveq
    have hpc : H.isParabolicallyRmControlledBall vI (f j z) r'' := by
      have hb0 : (a : ℝ) ≤ vI - r'' ^ 2 := by
        have h2 : r'' ^ 2 ≤ r ^ 2 / R := by
          have := pow_le_pow_left₀ hr''.1.le hr''.2.le 2
          rwa [hr', div_pow, Real.sq_sqrt hR.le] at this
        change (a : ℝ) ≤ (t : ℝ) + σ / R - r'' ^ 2
        rw [ha]
        have h1 : -θ / R ≤ (σ - r ^ 2) / R := div_le_div_of_nonneg_right hwin hR.le
        rw [neg_div, sub_div] at h1
        linarith
      let b : Icc (0 : ℝ) H.horizon :=
        ⟨vI - r'' ^ 2, a.2.1.trans hb0, by linarith [vI.2.2, sq_nonneg r'']⟩
      have hbv : b ≤ vI := show (vI : ℝ) - r'' ^ 2 ≤ vI by linarith [sq_nonneg r'']
      refine ⟨hr''.1, b, hbv, rfl, fun x hx => ?_⟩
      have hx' : x ∈ f j '' riemannianBallOf (localPullMetric G (f j) (hf j)) z r'' := by
        rw [himg]
        exact hx
      obtain ⟨w, hw, rfl⟩ := hx'
      exact EventData.ObservedHistory.isParabolicallyRmControlledBall_of_isScaledSurvivorData H t hR a ha
        f hf hc hp hr''.1
        hr''.2.le hwin hσ vI rfl hav hvt b hbv rfl w (fun s hs => hcurv s hs w (by
          rw [hball']
          exact riemannianBallOf_mono _ _ hr''.2.le hw))
    have hρ'' : r'' ≤ ρnc := hr''.2.le.trans (by
      rw [hr', div_le_iff₀ hsR]
      exact hrρ)
    have hv := hkappa z vI hvt hav tr r'' hr''.1 hρ'' (by rw [htrpt]; exact hpc)
    rw [htrpt] at hv
    refine hv.trans ?_
    change Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel _ _
      (riemannianBallOf (H.stageMetric (H.activeStage vI) vI) (f j z) r'') ≤ _
    rw [← hveq]
    exact MeasureTheory.measure_mono (riemannianBallOf_mono _ _ hr''.2.le)
  have hlim : ENNReal.ofReal (κ * r' ^ 3) ≤
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel W (localPullMetric G (f j) (hf j))
        (riemannianBallOf (localPullMetric G (f j) (hf j)) z r') := by
    have htend : Tendsto (fun x : ℝ => ENNReal.ofReal (κ * x ^ 3)) (𝓝[<] r')
        (𝓝 (ENNReal.ofReal (κ * r' ^ 3))) :=
      ((ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_pow 3))).tendsto
        r').mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsLT hr'0) hsmall)
  have hfin : Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace = 3 := by simp
  have hiff := (Geometry.Measure.riemannianVolumeMeasure_ball_ge_scaleMetric_iff
    (localPullMetric G (f j) (hf j)) R hR z r' (ENNReal.ofReal κ)).2 (by
      rw [hfin, ← ENNReal.ofReal_pow hr'0.le, ← ENNReal.ofReal_mul hκ]
      exact hlim)
  rw [hsr, hfin, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul hκ] at hiff
  rw [hgσ]
  exact hiff

end ObservedHistory

theorem hnc_of_traced_kappa (H : ℕ → EventData.ObservedHistory.{u})
    (t : ∀ n, Icc (0 : ℝ) (H n).horizon) (lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (τ c : ℕ → ℝ)
    (W : ∀ (_ : ℕ) (n : ℕ), Opens ((H n).stageAt (t n)).Carrier)
    (h : ∀ k n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W k n))
    (hdata : ∀ k : ℕ, ∀ᶠ n in atTop,
      ∃ (a : Icc (0 : ℝ) (H n).horizon) (hat : a ≤ t n),
        (a : ℝ) = t n - τ k / lam n ∧
        ∃ f : (j : (H n).StageInterval ((H n).activeStage a) ((H n).activeStage (t n))) →
            W k n → ((H n).stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin (H n).eventCount) (hi : (H n).activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ (H n).activeStage (t n)), ∀ x : W k n,
              ((H n).event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : W k n,
              f ⟨(H n).activeStage (t n), (H n).activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∀ s ∈ Icc (-τ k) 0,
              ∀ j : (H n).StageInterval ((H n).activeStage a) ((H n).activeStage (t n)),
                (t n : ℝ) + s / lam n ∈ (H n).stageDomain j.val →
                  h k n s = scaleMetric (lam n) (hlam n)
                    (localPullMetric ((H n).stageMetric j.val ((t n : ℝ) + s / lam n)) (f j)
                      (hf j)))
    {κ : ℝ} (hκ : 0 ≤ κ) (ρnc : ℕ → ℝ)
    (hkappa : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ x : W k n,
      ∀ (v : Icc (0 : ℝ) (H n).horizon) (hvt : v ≤ t n), (t n : ℝ) - τ k / lam n ≤ v →
      ∀ tr : Surgery.Topology.BackwardPointTrace (H n) ((H n).activeStage v) ((H n).activeStage (t n))
        ((H n).activeStage_mono hvt) x.val,
      ∀ r'' : ℝ, 0 < r'' → r'' ≤ ρnc n →
        (H n).isParabolicallyRmControlledBall v
          (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'' →
        ENNReal.ofReal (κ * r'' ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H n).stageMetric ((H n).activeStage v) v)
            (tr.point ((H n).activeStage v) le_rfl ((H n).activeStage_mono hvt)) r'') :
    ∀ k : ℕ, ∀ σ ∈ Icc (-c k) 0, ∀ᶠ n in atTop, ∀ z : W k n,
      ∀ r : ℝ, 0 < r → r ≤ ρnc n * Real.sqrt (lam n) → Icc (σ - r ^ 2) σ ⊆ Icc (-τ k) 0 →
      IsCompact (riemannianClosedBallOf (h k n σ) z r) →
      (∀ s ∈ Icc (σ - r ^ 2) σ, ∀ w ∈ riemannianBallOf (h k n σ) z r,
        r ^ 4 * curvDerivNormSq 0 (h k n s) w ≤ 1) →
      ENNReal.ofReal (κ * r ^ 3) ≤
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (W k n) (h k n σ)
          (riemannianBallOf (h k n σ) z r) := by
  intro k σ hσ
  filter_upwards [hdata k, hkappa k] with n hd hk
  intro z r hr hrρ hwinI hcpt hcurv
  obtain ⟨a, hat, ha, f, hf, hinj, hcross, hlast, hp⟩ := hd
  have hwin : -τ k ≤ σ - r ^ 2 := (hwinI ⟨le_rfl, by nlinarith⟩).1
  have hσ0 : σ ≤ 0 := hσ.2
  refine EventData.ObservedHistory.volume_ball_ge_of_survivor_maps_of_traced_kappa (H n) (t n)
    (hlam n) a hat ha f hf hinj hcross hlast hp hκ ?_ hr hrρ hwin hσ0 z hcpt hcurv
  intro x v hvt hav tr r'' hr'' hρ hpc
  have hav' : (t n : ℝ) - τ k / lam n ≤ v := by rw [← ha]; exact hav
  exact hk x v hvt hav' tr r'' hr'' hρ hpc

end DifferentialGeometry.RicciFlow.LongTime
