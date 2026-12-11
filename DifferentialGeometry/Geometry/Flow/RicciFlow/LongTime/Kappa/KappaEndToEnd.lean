module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaWeightedMin
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedKappa
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoncollapsedCanonicalHypothesesDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.SmallVolumeWindow

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

def SeedRegularBlock {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (nr : ℝ → ℝ)
    (C₄ D κ : ℝ → ℝ) : Prop :=
  ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
  ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
    2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
    hasSmallParabolicCurvature H t p r →
    ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
    ∀ (b : Icc (0 : ℝ) H.horizon) (hbt : b ≤ t), (b : ℝ) = (t : ℝ) - r ^ 2 →
    ∀ seedTrace : BackwardPointTrace H (H.activeStage b) (H.activeStage t)
      (H.activeStage_mono hbt) p,
    ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
    ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
    ∀ Bf : ℝ, ScalarFloor R Bf →
    ∀ (s₁ : Icc (0 : ℝ) H.horizon) (hbs₁ : b ≤ s₁) (hs₁t : s₁ ≤ t),
      (s₁ : ℝ) = (t : ℝ) - r ^ 2 / 2 →
      (∃ q₁ ∈ riemannianBallOf (H.stageMetric (H.activeStage s₁) s₁)
          (seedTrace.point (H.activeStage s₁) (H.activeStage_mono hbs₁)
            (H.activeStage_mono hs₁t)) (r / 10),
        IsLowActionRegularMinimizerEnd R Bf t s₁ x (C₄ A) q₁) →
      ∃ U : Set (R.stage (H.activeStage (clockSlice R t (Real.sqrt (3 / 4) * r)))).Carrier,
        IsOpen U ∧
        ENNReal.ofReal (κ A * (Real.sqrt (3 / 4) * r) ^ 3) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (R.stage (H.activeStage (clockSlice R t (Real.sqrt (3 / 4) * r)))).Carrier
            (H.stageMetric (H.activeStage (clockSlice R t (Real.sqrt (3 / 4) * r)))
              ((t : ℝ) - (Real.sqrt (3 / 4) * r) ^ 2)) U ∧
        ∀ y ∈ U,
          IsLowActionRegularMinimizerEnd R Bf t (clockSlice R t (Real.sqrt (3 / 4) * r)) x (D A) y

def seedBlockVolumeConst (D κ : ℝ → ℝ) (A : ℝ) : ℝ :=
  κ A * Real.exp (-D A) * (4 * Real.pi) ^ (-(3 / 2 : ℝ))

theorem seedReducedVolumeLower_of_block {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr C₄ D κ : ℝ → ℝ}
    (hκ : ∀ A, 0 < A → 0 < κ A)
    (hK4 : BoundedReducedLengthNearSeed F δ α nr C₄)
    (hB : SeedRegularBlock F δ α nr C₄ D κ) :
    SeedReducedVolumeLower F δ α nr (seedBlockVolumeConst D κ) := by
  intro A hA
  refine ⟨by unfold seedBlockVolumeConst; have := hκ A hA; positivity, ?_⟩
  intro n H t p r hr hacc hsmall hvol x hx ϱ₀ hϱ₀ hball₀
  have hr0 : 0 < r := hsmall.1
  obtain ⟨b, hbt, hb, htraces⟩ := hsmall.2
  have hp : p ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p r := by
    change riemannianEDistOf _ p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hr0
  obtain ⟨seedTrace, -⟩ := htraces p hp
  obtain ⟨Bf, -, hfl⟩ := (F.tower.history n).exists_stageMetric_scalar_lower_bound
  have hBf : ScalarFloor (F.tower.history n) Bf := hfl
  set w : ℝ := Real.sqrt (3 / 4) * r with hwdef
  have hs34 : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.2 (by norm_num)
  have hw : 0 < w := mul_pos hs34 hr0
  have hw2 : w ^ 2 = 3 / 4 * r ^ 2 := by
    rw [hwdef, mul_pow, Real.sq_sqrt (by norm_num)]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) - w ^ 2 := by rw [hw2]; nlinarith
  have hsval : (clockSlice (F.tower.history n) t w : ℝ) = (t : ℝ) - w ^ 2 :=
    clockSlice_val (F.tower.history n) t ht0
  have hst : clockSlice (F.tower.history n) t w ≤ t := by
    change (clockSlice (F.tower.history n) t w : ℝ) ≤ (t : ℝ)
    rw [hsval]
    nlinarith [sq_nonneg w]
  let s₁ : Icc (0 : ℝ) H.horizon :=
    ⟨(t : ℝ) - r ^ 2 / 2, ⟨by nlinarith, by have := t.2.2; nlinarith [sq_nonneg r]⟩⟩
  have hbs₁ : b ≤ s₁ := by
    change (b : ℝ) ≤ (t : ℝ) - r ^ 2 / 2
    rw [hb]
    nlinarith
  have hs₁t : s₁ ≤ t := by
    change (t : ℝ) - r ^ 2 / 2 ≤ (t : ℝ)
    nlinarith [sq_nonneg r]
  have hq₁ := hK4 A hA n t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀ hϱ₀ hball₀ Bf hBf
    s₁ hbs₁ hs₁t rfl
  obtain ⟨U, hU, hvolU, hlow⟩ := hB A hA n t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀
    hϱ₀ hball₀ Bf hBf s₁ hbs₁ hs₁t rfl hq₁
  have hsq : Real.sqrt ((t : ℝ) - (clockSlice (F.tower.history n) t w : ℝ)) = w := by
    rw [hsval, show (t : ℝ) - ((t : ℝ) - w ^ 2) = w ^ 2 by ring, Real.sqrt_sq hw.le]
  have hblock : ∀ q ∈ U,
      q ∈ H.regularMinimizerEndpoints (H.activeStage (clockSlice (F.tower.history n) t w))
        (H.activeStage t) (H.activeStage_mono hst) t Bf w x ∧
      H.regularizedCost (H.activeStage (clockSlice (F.tower.history n) t w))
        (H.activeStage t) (H.activeStage_mono hst) t Bf 0 w x q ≤
          ((2 * D A * w : ℝ) : WithTop ℝ) := by
    intro q hq
    obtain ⟨⟨hle', hmem⟩, hcost⟩ := hlow q hq
    unfold sliceCost at hcost
    rw [dite_eq_left (H.activeStage_mono hst)] at hcost
    rw [hsq] at hmem hcost
    exact ⟨hmem, hcost⟩
  have hfinal := redVolume_ge_of_lowActionPatch (F.tower.history n) hBf t x hw
    (H.activeStage_mono hst) U hU hvolU hblock
  unfold redVolTau seedBlockVolumeConst
  rw [show 3 / 4 * r ^ 2 = w ^ 2 from hw2.symm, Real.sqrt_sq hw.le]
  exact hfinal

theorem localKappa_of_weightedMinBound_block {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr C Λ D κ : ℝ → ℝ}
    (hW : WeightedMinBound F δ α nr C) (hK3 : SurgeryActionBarrier F δ α nr Λ)
    (hΛ : ∀ A, 0 < A → weightedMinLevel C A ≤ Λ A)
    (hB : SeedRegularBlock F δ α nr (weightedMinLengthConst C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A) :
    LocalKappaWideSupply F δ α nr :=
  localKappaWide_of_seedReducedVolume
    (seedReducedVolumeLower_of_block hκ
      (boundedReducedLength_of_weightedMinBound hW hK3 hΛ) hB)

theorem localKappa_of_weightedMinBound_block_window {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    {nr C D κ : ℝ → ℝ}
    (hW : WeightedMinBound F δ α nr C)
    (hB : SeedRegularBlock F δ α nr (weightedMinLengthConst C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A)
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
    (hcanon : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hδ : ∀ s, 0 ≤ s → params.delta s ≤ δ s) (hnr : ∀ t, 0 < t → 0 < nr t)
    (qcan ρbar : ℝ → ℝ) (hqcan : ∀ t, 0 < t → 0 < qcan t) (hρbar : ∀ t, 0 < t → 0 < ρbar t)
    (hneck : ∀ t s, 0 < t → t / 2 ≤ s → s ≤ t → params.neckRadius s ≤ ρbar t)
    (Ctime : ℝ≥0)
    (hderiv : ∀ n, ∀ (t : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
      (j : Fin ((F.tower.history n).toHistory.eventCount + 1))
      (y : ((F.tower.history n).toHistory.stage j).Carrier),
      (t : ℝ) / 2 ≤ (F.tower.history n).toHistory.time j →
      ∀ s ∈ Ioo ((F.tower.history n).toHistory.time j)
        ((F.tower.history n).toHistory.stageEndTime j), s < t.val →
        qcan t < metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y →
          |derivWithin (fun z => metricScalarAt ((F.tower.history n).toHistory.stageMetric j z) y)
              (Iic s) s| ≤
            Ctime * metricScalarAt ((F.tower.history n).toHistory.stageMetric j s) y ^ 2)
    (hscale : KappaWindowScale P g params α nr (weightedMinLevel C) qcan ρbar
      Ctime) :
    LocalKappaWideSupply F δ α nr :=
  localKappa_of_weightedMinBound_block hW
    (surgeryActionBarrier_of_window params records hcanon hδ
      (fun A _ => weightedMinLevel_pos C A) hnr qcan ρbar hqcan hρbar hneck Ctime hderiv
      hscale)
    (fun _ _ => le_rfl) hB hκ

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def noncollapsedCanonicalHypothesesOfWindow {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {A κ : ℝ} (hκ : 0 < κ)
    (hW : LocalKappaWindowAt F (fun _ => 0) A κ)
    (ind : ℕ → ℕ)
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history (ind n)).toHistory))
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ)
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
      (r n))
    (hvol : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n))
    (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ t n) (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
      ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
      ((F.tower.history (ind n)).toHistory.activeStage (t n))
      ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (hst : ∀ n, s n ≤ t n)
    (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
    (hR : ∀ n, 0 < R n)
    (hradii : Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n)
    (hdist : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hvs : v ≤ s n),
        (s n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage v)
        ((F.tower.history (ind n)).toHistory.activeStage (s n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono hvs) x,
      ∀ hav : aSeed n ≤ v,
        riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage v) v)
          ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage v)
            ((F.tower.history (ind n)).toHistory.activeStage_mono hav)
            ((F.tower.history (ind n)).toHistory.activeStage_mono (hvs.trans (hst n))))
          (tr.point ((F.tower.history (ind n)).toHistory.activeStage v) le_rfl
            ((F.tower.history (ind n)).toHistory.activeStage_mono hvs)) <
          ENNReal.ofReal (A * r n)) :
    NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR :=
  NoncollapsedCanonicalHypotheses.ofTracedKappa N hκ hradii
    (tracedKappa_of_window hW ind t p r hlate htime hsmall hvol aSeed haT hclock seedTrace
      s hst y R hwin hdist)

theorem of_localKappa {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (hacc : LargerBallAccuracySupply δ α)
    (hKappaLocal : LocalKappaSupply F δ α (fun _ => 0)) {A : ℝ} (hA : 0 < A)
    (ind : ℕ → ℕ)
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history (ind n)).toHistory))
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ)
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
      (r n))
    (hvol : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n))
    (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ t n) (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
      ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
      ((F.tower.history (ind n)).toHistory.activeStage (t n))
      ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (hst : ∀ n, s n ≤ t n)
    (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
    (hR : ∀ n, 0 < R n)
    (hradii : Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n)
    (hdist : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (v : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hvs : v ≤ s n),
        (s n : ℝ) - T / R n ≤ v →
      ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage v)
        ((F.tower.history (ind n)).toHistory.activeStage (s n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono hvs) x,
      ∀ hav : aSeed n ≤ v,
        riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage v) v)
          ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage v)
            ((F.tower.history (ind n)).toHistory.activeStage_mono hav)
            ((F.tower.history (ind n)).toHistory.activeStage_mono (hvs.trans (hst n))))
          (tr.point ((F.tower.history (ind n)).toHistory.activeStage v) le_rfl
            ((F.tower.history (ind n)).toHistory.activeStage_mono hvs)) <
          ENNReal.ofReal (A * r n)) :
    ∃ κ : ℝ, 0 < κ ∧
      Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR) := by
  obtain ⟨κ, hκ, hW⟩ := localKappaWindow_of_late
    (localKappaLateSupply_of_envelope hacc hKappaLocal) A hA
  exact ⟨κ, hκ, ⟨noncollapsedCanonicalHypothesesOfWindow hκ hW ind N t p r hlate htime hsmall hvol aSeed haT
    hclock seedTrace s hst y R hR hradii hwin hdist⟩⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end


set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem stageScalarDeriv_of_native {H : ℕ → EventData.ObservedHistory.{u}}
    (N : CanonicalCurvatureHypotheses H) (n : ℕ) (j : Fin ((H n).eventCount + 1))
    (y : ((H n).stage j).Carrier) (s : ℝ) (hs : s ∈ Ioo ((H n).time j) ((H n).stageEndTime j))
    (hq : (N.params.neckRadius s ^ 2)⁻¹ < metricScalarAt ((H n).stageMetric j s) y) :
    |derivWithin (fun z => metricScalarAt ((H n).stageMetric j z) y) (Iic s) s| ≤
      N.Ctime * metricScalarAt ((H n).stageMetric j s) y ^ 2 := by
  cases j using Fin.lastCases with
  | cast i =>
    have hmetric : (H n).stageMetric i.castSucc = ((H n).event i).incoming.flow.metric := by
      funext τ
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
    rw [hmetric] at hq ⊢
    rw [(H n).stageEndTime_castSucc] at hs
    exact N.time_derivative_event n i y s hs hq
  | last =>
    have hlt : (H n).time (Fin.last (H n).eventCount) < (H n).horizon := by
      simpa only [(H n).stageEndTime_last] using hs.1.trans hs.2
    have hmetric : (H n).stageMetric (Fin.last (H n).eventCount) =
        ((H n).finalSlab hlt).flow.metric := by
      funext τ
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left hlt]
    rw [hmetric] at hq ⊢
    rw [(H n).stageEndTime_last] at hs
    exact N.time_derivative_horizonSlab n hlt y s hs hq

theorem surgeryActionBarrier_of_native {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {Λ : ℝ → ℝ}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s) (hΛ : ∀ A, 0 < A → 0 < Λ A)
    (hscale : KappaWindowScale P g N.params α N.params.neckRadius Λ
      (fun t => (N.params.neckRadius t ^ 2)⁻¹) (fun t => N.params.neckRadius (t / 2)) N.Ctime) :
    SurgeryActionBarrier F δ α N.params.neckRadius Λ := by
  refine surgeryActionBarrier_of_window N.params N.records N.canonical_windows hδ hΛ
    (fun t ht => N.params.neckRadius_pos t ht.le) _ _
    (fun t ht => inv_pos.mpr (pow_pos (N.params.neckRadius_pos t ht.le) 2))
    (fun t ht => N.params.neckRadius_pos (t / 2) (by positivity)) ?_ N.Ctime ?_ hscale
  · intro t s ht hs1 _
    have ht2 : (0 : ℝ) ≤ t / 2 := by positivity
    exact N.radius_antitone (show t / 2 ∈ Ici (0 : ℝ) from ht2)
      (show s ∈ Ici (0 : ℝ) from ht2.trans hs1) hs1
  · intro n t j y _ s hs hst hq
    refine stageScalarDeriv_of_native N n j y s hs (lt_of_le_of_lt ?_ hq)
    have hs0 : 0 ≤ s := ((F.tower.history n).toHistory.time_nonneg j).trans hs.1.le
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have hρt := N.params.neckRadius_pos t ht0
    have hanti : N.params.neckRadius t ≤ N.params.neckRadius s :=
      N.radius_antitone (show s ∈ Ici (0 : ℝ) from hs0) (show (t : ℝ) ∈ Ici (0 : ℝ) from ht0)
        hst.le
    exact inv_anti₀ (pow_pos hρt 2) (pow_le_pow_left₀ hρt.le hanti 2)

theorem localKappaWideSupply_of_native {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {C D κ : ℝ → ℝ}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (hW : WeightedMinBound F δ α N.params.neckRadius C)
    (hB : SeedRegularBlock F δ α N.params.neckRadius (weightedMinLengthConst C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A)
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hscale : KappaWindowScale P g N.params α N.params.neckRadius
      (weightedMinLevel C) (fun t => (N.params.neckRadius t ^ 2)⁻¹)
      (fun t => N.params.neckRadius (t / 2)) N.Ctime) :
    LocalKappaWideSupply F δ α N.params.neckRadius :=
  localKappa_of_weightedMinBound_block hW
    (surgeryActionBarrier_of_native N hδ (fun A _ => weightedMinLevel_pos C A)
      hscale)
    (fun _ _ => le_rfl) hB hκ

theorem nonempty_kappaNoncollapsing_of_native {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {C D κ : ℝ → ℝ}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (hW : WeightedMinBound F δ α N.params.neckRadius C)
    (hB : SeedRegularBlock F δ α N.params.neckRadius (weightedMinLengthConst C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A)
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hscale : KappaWindowScale P g N.params α N.params.neckRadius
      (weightedMinLevel C) (fun t => (N.params.neckRadius t ^ 2)⁻¹)
      (fun t => N.params.neckRadius (t / 2)) N.Ctime)
    (hacc : LargerBallAccuracySupply δ α) {A κ' : ℝ} (hA : 0 < A) (hκ' : 0 < κ')
    (hsmallScale : ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) →
        2 * r ^ 2 < (t : ℝ) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
          (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
        ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
          (H.activeStage_mono haT) p,
        ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
          (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
          (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
          (A * r),
        ∀ ρ' : ℝ, 0 < ρ' → ρ' < N.params.neckRadius v / 100 → ρ' < r / 100 →
          H.isParabolicallyRmControlledBall v x ρ' →
          ENNReal.ofReal (κ' * ρ' ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ')
    (ind : ℕ → ℕ)
    (t : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (p : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (t n)).Carrier) (r : ℕ → ℝ)
    (hlate : Tendsto (fun n => (t n : ℝ)) atTop atTop)
    (htime : ∀ n, 2 * r n ^ 2 < (t n : ℝ))
    (hsmall : ∀ n, hasSmallParabolicCurvature (F.tower.history (ind n)).toHistory (t n) (p n)
      (r n))
    (hvol : ∀ n, ENNReal.ofReal (A⁻¹ * r n ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (ind n)).toHistory.stageMetric
        ((F.tower.history (ind n)).toHistory.activeStage (t n)) (t n)) (p n) (r n))
    (aSeed : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (haT : ∀ n, aSeed n ≤ t n) (hclock : ∀ n, (aSeed n : ℝ) = (t n : ℝ) - r n ^ 2)
    (seedTrace : ∀ n, BackwardPointTrace (F.tower.history (ind n)).toHistory
      ((F.tower.history (ind n)).toHistory.activeStage (aSeed n))
      ((F.tower.history (ind n)).toHistory.activeStage (t n))
      ((F.tower.history (ind n)).toHistory.activeStage_mono (haT n)) (p n))
    (s : ∀ n, Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon)
    (hst : ∀ n, s n ≤ t n)
    (y : ∀ n, ((F.tower.history (ind n)).toHistory.stageAt (s n)).Carrier) (R : ℕ → ℝ)
    (hR : ∀ n, 0 < R n)
    (hradii : Tendsto (fun n => r n / 200 * Real.sqrt (R n)) atTop atTop)
    (hwin : ∀ T : ℝ, 0 < T → ∀ᶠ n in atTop, (t n : ℝ) - r n ^ 2 / 2 ≤ (s n : ℝ) - T / R n)
    (hdist : ∀ D T : ℝ, 0 < D → 0 < T → ∀ᶠ n in atTop,
      ∀ x ∈ riemannianBallOf ((F.tower.history (ind n)).toHistory.stageMetric
          ((F.tower.history (ind n)).toHistory.activeStage (s n)) (s n)) (y n)
          (D / Real.sqrt (R n)),
      ∀ (w : Icc (0 : ℝ) (F.tower.history (ind n)).toHistory.horizon) (hws : w ≤ s n),
        (s n : ℝ) - T / R n ≤ w →
      ∀ tr : BackwardPointTrace (F.tower.history (ind n)).toHistory
        ((F.tower.history (ind n)).toHistory.activeStage w)
        ((F.tower.history (ind n)).toHistory.activeStage (s n))
        ((F.tower.history (ind n)).toHistory.activeStage_mono hws) x,
      ∀ haw : aSeed n ≤ w,
        riemannianEDistOf ((F.tower.history (ind n)).toHistory.stageMetric
            ((F.tower.history (ind n)).toHistory.activeStage w) w)
          ((seedTrace n).point ((F.tower.history (ind n)).toHistory.activeStage w)
            ((F.tower.history (ind n)).toHistory.activeStage_mono haw)
            ((F.tower.history (ind n)).toHistory.activeStage_mono (hws.trans (hst n))))
          (tr.point ((F.tower.history (ind n)).toHistory.activeStage w) le_rfl
            ((F.tower.history (ind n)).toHistory.activeStage_mono hws)) <
          ENNReal.ofReal (A * r n)) :
    Nonempty (NoncollapsedCanonicalHypotheses (fun n => (F.tower.history (ind n)).toHistory) s y R hR) := by
  have hloc : LocalKappaSupply F δ α N.params.neckRadius :=
    (localKappaWideSupply_of_native N hW hB hκ hδ hscale).toLocalKappaSupply
  obtain ⟨κ₁, hκ₁, hW₁⟩ :=
    localKappaWindow_of_late (localKappaLateSupply_of_envelope hacc hloc) A hA
  have hW0 := localKappaWindow_zero_of_window_and_small hW₁ hsmallScale
  exact ⟨noncollapsedCanonicalHypothesesOfWindow (lt_min hκ₁ hκ') hW0 ind (N.comp ind) t p r hlate htime hsmall
    hvol aSeed haT hclock seedTrace s hst y R hR hradii hwin hdist⟩

end DifferentialGeometry.RicciFlow.LongTime
