import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Kappa.KappaRegionalC11Q3

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem edist_lt_of_center_C11Q4 {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (g : SmoothRiemannianMetric ThreeModel M) {O c z : M}
    {ρU R : ℝ} (hz : riemannianEDistOf g c z < ENNReal.ofReal ρU)
    (hc : riemannianEDistOf g O c + ENNReal.ofReal ρU ≤ ENNReal.ofReal R) :
    riemannianEDistOf g O z < ENNReal.ofReal R := by
  have hfin : riemannianEDistOf g O c ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hc)
  calc
    riemannianEDistOf g O z ≤ riemannianEDistOf g O c + riemannianEDistOf g c z :=
      riemannianEDistOf_triangle g O c z
    _ < riemannianEDistOf g O c + ENNReal.ofReal ρU := ENNReal.add_lt_add_left hfin hz
    _ ≤ ENNReal.ofReal R := hc

theorem ball_subset_of_center_C11Q4 {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (g : SmoothRiemannianMetric ThreeModel M) {O c : M}
    {ρU R : ℝ} (hc : riemannianEDistOf g O c + ENNReal.ofReal ρU ≤ ENNReal.ofReal R) :
    riemannianBallOf g c ρU ⊆ riemannianBallOf g O R :=
  fun _ hz => edist_lt_of_center_C11Q4 g hz hc

theorem regionalKappa_of_window_center_C11Q4 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {A κ : ℝ} (hκ : 0 ≤ κ)
    (hW : LocalKappaWindowAt_P6B F (fun _ => 0) A κ) :
    ∃ T : ℝ, 0 < T ∧ ∀ n, let H := (F.tower.history n).toHistory;
    ∀ (t₀ : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t₀).Carrier) (r : ℝ),
      T ≤ (t₀ : ℝ) → 2 * r ^ 2 < (t₀ : ℝ) → hasSmallParabolicCurvature H t₀ p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t₀) t₀) p r →
      ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t₀), (aSeed : ℝ) = (t₀ : ℝ) - r ^ 2 →
      ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t₀)
        (H.activeStage_mono haT) p,
      ∀ (j : Fin (F.tower.history n).eventCount)
        (c : ((F.tower.history n).stage j.castSucc).Carrier)
        (U : Set ((F.tower.history n).stage j.castSucc).Carrier) (a t ρ ρU : ℝ),
        (t₀ : ℝ) - r ^ 2 / 2 ≤ a → t ≤ (t₀ : ℝ) → ρ < r / 100 →
        (∀ (τ : Icc (0 : ℝ) H.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (F.tower.history n).time j.castSucc < τ → (τ : ℝ) < (F.tower.history n).time j.succ →
          ∀ z ∈ U, ∀ zz cc : (H.stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf (H.stageMetric (H.activeStage τ) τ) cc zz <
              ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) H.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (F.tower.history n).time j.castSucc < τ → (τ : ℝ) < (F.tower.history n).time j.succ →
          ∀ (hav : aSeed ≤ τ) (hvt : τ ≤ t₀), ∀ cc : (H.stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf (H.stageMetric (H.activeStage τ) τ)
                (seedTrace.point (H.activeStage τ) (H.activeStage_mono hav)
                  (H.activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
              ENNReal.ofReal (A * r)) →
        RegionalKappa_C11Q3 (F.tower.history n) j U a t ρ κ := by
  obtain ⟨T, hT, hK⟩ := hW
  refine ⟨T, hT, ?_⟩
  intro n H t₀ p r hTt hr hsmall hvol aSeed haT hclock seedTrace j c U a t ρ ρU ha ht hρ hUc
    hdistV τ haτ hτt hs1 hs2 z hz zz hzz b hb hbρ hball
  have hr0 : 0 < r := hsmall.1
  have hav : aSeed ≤ τ := by
    change (aSeed : ℝ) ≤ (τ : ℝ)
    rw [hclock]
    nlinarith
  have hvt : τ ≤ t₀ := by
    change (τ : ℝ) ≤ (t₀ : ℝ)
    linarith
  have hcc : HEq (cast (type_eq_of_heq hzz).symm c) c := cast_heq _ _
  have hx := edist_lt_of_center_C11Q4 (H.stageMetric (H.activeStage τ) τ)
    (hUc τ haτ hτt hs1 hs2 z hz zz _ hzz hcc) (hdistV τ haτ hτt hs1 hs2 hav hvt _ hcc)
  have h := hK n t₀ p r hTt hr hsmall hvol aSeed haT hclock seedTrace τ hav hvt (by linarith)
    zz hx b (by simpa using hb.le) (hbρ.trans_lt hρ) hball
  rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_pow hb.le] at h
  exact h

theorem regionalKappa_of_window_center_half_C11Q4 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {A κ : ℝ} (hκ : 0 ≤ κ)
    (hW : LocalKappaWindowAt_P6B F (fun _ => 0) A κ) :
    ∃ T : ℝ, 0 < T ∧ ∀ n, let H := (F.tower.history n).toHistory;
    ∀ (t₀ : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t₀).Carrier) (r : ℝ),
      T ≤ (t₀ : ℝ) → 2 * r ^ 2 < (t₀ : ℝ) → hasSmallParabolicCurvature H t₀ p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t₀) t₀) p r →
      ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t₀), (aSeed : ℝ) = (t₀ : ℝ) - r ^ 2 →
      ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t₀)
        (H.activeStage_mono haT) p,
      ∀ (j : Fin (F.tower.history n).eventCount)
        (c : ((F.tower.history n).stage j.castSucc).Carrier)
        (U : Set ((F.tower.history n).stage j.castSucc).Carrier) (a t ρU : ℝ),
        (t₀ : ℝ) - r ^ 2 / 2 ≤ a → t ≤ (t₀ : ℝ) →
        (∀ (τ : Icc (0 : ℝ) H.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (F.tower.history n).time j.castSucc < τ → (τ : ℝ) < (F.tower.history n).time j.succ →
          ∀ z ∈ U, ∀ zz cc : (H.stageAt τ).Carrier, HEq zz z → HEq cc c →
            riemannianEDistOf (H.stageMetric (H.activeStage τ) τ) cc zz <
              ENNReal.ofReal ρU) →
        (∀ (τ : Icc (0 : ℝ) H.horizon), a ≤ (τ : ℝ) → (τ : ℝ) ≤ t →
          (F.tower.history n).time j.castSucc < τ → (τ : ℝ) < (F.tower.history n).time j.succ →
          ∀ (hav : aSeed ≤ τ) (hvt : τ ≤ t₀), ∀ cc : (H.stageAt τ).Carrier, HEq cc c →
            riemannianEDistOf (H.stageMetric (H.activeStage τ) τ)
                (seedTrace.point (H.activeStage τ) (H.activeStage_mono hav)
                  (H.activeStage_mono hvt)) cc + ENNReal.ofReal ρU ≤
              ENNReal.ofReal (A * r)) →
        RegionalKappa_C11Q3 (F.tower.history n) j U a t (r / 200) κ := by
  obtain ⟨T, hT, hK⟩ := regionalKappa_of_window_center_C11Q4 hκ hW
  refine ⟨T, hT, ?_⟩
  intro n H t₀ p r hTt hr hsmall hvol aSeed haT hclock seedTrace j c U a t ρU ha ht hUc hdistV
  have hr0 : 0 < r := hsmall.1
  exact hK n t₀ p r hTt hr hsmall hvol aSeed haT hclock seedTrace j c U a t (r / 200) ρU ha ht
    (by linarith) hUc hdistV

end DifferentialGeometry.RicciFlow.LongTime
