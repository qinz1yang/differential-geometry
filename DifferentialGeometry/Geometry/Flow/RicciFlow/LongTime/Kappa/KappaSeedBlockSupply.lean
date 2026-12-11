module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaEventContact
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaFineEndToEnd
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.LowActionRegularMinimizerBlock

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem localKappa_of_weightedMinBoundEnd_block {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr C Λ D κ : ℝ → ℝ}
    (hW : WeightedMinBoundEnd F δ α nr C) (hK3 : SurgeryActionBarrier F δ α nr Λ)
    (hΛ : ∀ A, 0 < A → weightedMinLevel C A ≤ Λ A)
    (hB : SeedRegularBlock F δ α nr (weightedMinLengthConst C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A) :
    LocalKappaWideSupply F δ α nr :=
  localKappaWide_of_seedReducedVolume
    (seedReducedVolumeLower_of_block hκ
      (boundedReducedLength_of_weightedMinBoundEnd hW hK3 hΛ) hB)

theorem localKappaWideSupply_of_native_end {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {C D κ : ℝ → ℝ}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (hW : WeightedMinBoundEnd F δ α N.params.neckRadius C)
    (hB : SeedRegularBlock F δ α N.params.neckRadius (weightedMinLengthConst C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A)
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hact : ∀ n i b, CanonicalInsertion ((N.records n i).static b))
    (hfine : KappaFineScale P g N.params α (weightedMinLevel C) N.Ctime) :
    LocalKappaWideSupply F δ α N.params.neckRadius :=
  localKappa_of_weightedMinBoundEnd_block hW
    (surgeryActionBarrier_of_native_fineCap N hact hδ
      (fun A _ => weightedMinLevel_pos C A) hfine)
    (fun _ _ => le_rfl) hB hκ

theorem nonempty_kappa_noncollapsing_data_of_native_end {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {C D κ : ℝ → ℝ}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (hW : WeightedMinBoundEnd F δ α N.params.neckRadius C)
    (hB : SeedRegularBlock F δ α N.params.neckRadius (weightedMinLengthConst C) D κ)
    (hκ : ∀ A, 0 < A → 0 < κ A)
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hact : ∀ n i b, CanonicalInsertion ((N.records n i).static b))
    (hfine : KappaFineScale P g N.params α (weightedMinLevel C) N.Ctime)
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
    (localKappaWideSupply_of_native_end N hW hB hκ hδ hact hfine).toLocalKappaSupply
  obtain ⟨κ₁, hκ₁, hW₁⟩ :=
    localKappaWindow_of_late (localKappaLateSupply_of_envelope hacc hloc) A hA
  have hW0 := localKappaWindow_zero_of_window_and_small hW₁ hsmallScale
  exact ⟨noncollapsedCanonicalHypothesesOfWindow (lt_min hκ₁ hκ') hW0 ind (N.comp ind) t p r hlate htime hsmall
    hvol aSeed haT hclock seedTrace s hst y R hR hradii hwin hdist⟩

def UniformRegularBlockNodeBounds (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (Cderiv : ℝ≥0)
    (H : EventData.ObservedHistory.{u}) (parameters : CutoffParameters)
    (records : ∀ j : Fin H.eventCount, GeometricCutoffRecord H j parameters)
    (t : Icc (0 : ℝ) H.horizon) (x : (H.stageAt t).Carrier) (r A : ℝ)
    (a : Icc (0 : ℝ) H.horizon) (nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ) :
    Prop :=
  (∀ (i : Fin H.eventCount) (_hf : H.activeStage a ≤ i.castSucc)
      (_hl : i.succ ≤ H.activeStage t),
    0 ≤ nodeE i ∧ 0 < nodeR i ∧ 0 < nodeQ i ∧ 0 < nodeRho i ∧
    Real.sqrt 3 * r / 2 ≤ nodeE i ∧
    H.isParabolicallyRmControlledBall t x (nodeR i) ∧
    parameters.delta (H.time i.succ) ≤
      (ureRequest P₀ g₀ parameters.recenterConstant Cderiv
        (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)).2.2.2 ∧
    parameters.neckRadius (H.time i.succ) ≤ nodeRho i ∧
    (∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ H.activeStage t →
      ∀ b, (records j).delta b ≤
        (ureRequest P₀ g₀ parameters.recenterConstant Cderiv
          (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)).2.2.2) ∧
    (∀ j : Fin (H.eventCount + 1), i.succ ≤ j → j ≤ H.activeStage t →
      ∀ y : (H.stage j).Carrier, ∀ s ∈ Ioo (H.time j) (H.stageEndTime j), s ≤ t.val →
        nodeQ i < metricScalarAt (H.stageMetric j s) y →
        |derivWithin (fun z => metricScalarAt (H.stageMetric j z) y) (Iic s) s| ≤
          Cderiv * metricScalarAt (H.stageMetric j s) y ^ 2) ∧
    (∀ b : (H.event i).RetainedBoundaryIndex,
      ∃ (Dbig ζ : ℝ) (m : ℕ) (S : (H.event i).PresentedStaticCap parameters.fixed Dbig m ζ b),
        (ureRequest P₀ g₀ parameters.recenterConstant Cderiv
          (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)).2.1 ≤ Dbig ∧
        (ureRequest P₀ g₀ parameters.recenterConstant Cderiv
          (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)).2.2.1 ≤ m ∧
        ζ ≤ (ureRequest P₀ g₀ parameters.recenterConstant Cderiv
          (nodeA i) (nodeE i) (nodeR i) (nodeQ i) (nodeRho i)).1 ∧
        S.hasCanonicalWindow ∧ S.neck.scale = ((records i).static b).neck.scale)) ∧
  ∀ (i : Fin H.eventCount), H.activeStage a ≤ i.castSucc → i.succ ≤ H.activeStage t →
    ureBlockD A * r ≤ nodeA i

theorem seedRegularBlock_of_uniform_regular_block {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {nr : ℝ → ℝ}
    (params : CutoffParameters)
    (records : ∀ n i, GeometricCutoffRecord (F.tower.history n).toHistory i params)
    (Cderiv : ℝ≥0)
    (hure : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, nr t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        ∀ a : Icc (0 : ℝ) H.horizon, (a : ℝ) = (t : ℝ) - (Real.sqrt 3 * r / 2) ^ 2 →
        ∃ nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ,
          UniformRegularBlockNodeBounds P g Cderiv H params (records n) t x r A a
            nodeA nodeE nodeR nodeQ nodeRho) :
    SeedRegularBlock F δ α nr
      (weightedMinLengthConst (fun A => cutoffBarrierConst (max A 1)))
      ureBlockD ureBlockKappa := by
  intro A hA n R H t p r hr hacc hsmall hvol b hbt hb seedTrace x hx ϱ₀ hϱ₀ hball Bf hBf s₁ hbs₁
    hs₁t hs₁ hq
  obtain ⟨q₁, hq₁, hlow⟩ := hq
  have hr0 : 0 < r := hsmall.1
  have hw2 : (Real.sqrt 3 * r / 2) ^ 2 = 3 / 4 * r ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hmem : (t : ℝ) - (Real.sqrt 3 * r / 2) ^ 2 ∈ Icc (0 : ℝ) H.horizon := by
    rw [hw2]
    have := t.2.2
    constructor <;> nlinarith [sq_nonneg r]
  have hval : ((projIcc 0 H.horizon H.horizon_nonneg ((t : ℝ) - (Real.sqrt 3 * r / 2) ^ 2) :
      Icc (0 : ℝ) H.horizon) : ℝ) = (t : ℝ) - (Real.sqrt 3 * r / 2) ^ 2 := by
    rw [projIcc_of_mem _ hmem]
  have has : b ≤ projIcc 0 H.horizon H.horizon_nonneg ((t : ℝ) - (Real.sqrt 3 * r / 2) ^ 2) := by
    change (b : ℝ) ≤ _
    rw [hval, hb, hw2]
    nlinarith [sq_nonneg r]
  have hat : projIcc 0 H.horizon H.horizon_nonneg ((t : ℝ) - (Real.sqrt 3 * r / 2) ^ 2) ≤ t := by
    change _ ≤ (t : ℝ)
    rw [hval]
    nlinarith [sq_nonneg (Real.sqrt 3 * r / 2)]
  have hN := hure A hA n t p r hr hacc hsmall hvol x hx ϱ₀ hϱ₀ hball _ hval
  obtain ⟨nodeA, nodeE, nodeR, nodeQ, nodeRho, hdata, hbud⟩ := hN
  exact seedRegularBlock_at_of_lowAction_regularMinimizer R (F.tower.initial n) params (records n) hBf Cderiv t p x
    hA hr hsmall hvol hbt hb seedTrace s₁ hbs₁ hs₁t hs₁ q₁ hq₁ hlow _ rfl has hat
    nodeA nodeE nodeR nodeQ nodeRho hdata hbud

theorem nonempty_kappa_noncollapsing_data_of_native_nodes {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (Cderiv : ℝ≥0)
    (hnode : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, N.params.neckRadius t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        (t : ℝ) - r ^ 2 / 2 ≤ H.time (H.activeStage t) →
        ∃ nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ,
          EventNodeData P g Cderiv H N.params (N.records n) t x r (max A 1)
            nodeA nodeE nodeR nodeQ nodeRho)
    (hure : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, N.params.neckRadius t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        ∀ a : Icc (0 : ℝ) H.horizon, (a : ℝ) = (t : ℝ) - (Real.sqrt 3 * r / 2) ^ 2 →
        ∃ nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ,
          UniformRegularBlockNodeBounds P g Cderiv H N.params (N.records n) t x r A a
            nodeA nodeE nodeR nodeQ nodeRho)
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hact : ∀ n i b, CanonicalInsertion ((N.records n i).static b))
    (hfine : KappaFineScale P g N.params α
      (weightedMinLevel (fun A => cutoffBarrierConst (max A 1))) N.Ctime)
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
  exact nonempty_kappa_noncollapsing_data_of_native_end N
    (weightedMinBoundEnd_of_nodeData N.params N.records Cderiv hnode)
    (seedRegularBlock_of_uniform_regular_block N.params N.records Cderiv hure)
    (fun A _ => ureBlockKappa_pos A) hδ hact hfine hacc hA hκ' hsmallScale ind t p r hlate
    htime hsmall hvol aSeed haT hclock seedTrace s hst y R hR hradii hwin hdist

theorem localKappaWideSupply_of_native_nodes {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} {α : ℝ → ℝ → ℝ}
    (N : CanonicalCurvatureHypotheses (fun n => (F.tower.history n).toHistory))
    (Cderiv : ℝ≥0)
    (hnode : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, N.params.neckRadius t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        (t : ℝ) - r ^ 2 / 2 ≤ H.time (H.activeStage t) →
        ∃ nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ,
          EventNodeData P g Cderiv H N.params (N.records n) t x r (max A 1)
            nodeA nodeE nodeR nodeQ nodeRho)
    (hure : ∀ A, 0 < A → ∀ n, let R := F.tower.history n; let H := R.toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        2 * r ^ 2 < (t : ℝ) → (∀ s ∈ Icc ((t : ℝ) / 2) t, δ s < α A s) →
        hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
        ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) p (A * r),
        ∀ ϱ₀ : ℝ, N.params.neckRadius t / 100 ≤ ϱ₀ → H.isParabolicallyRmControlledBall t x ϱ₀ →
        ∀ a : Icc (0 : ℝ) H.horizon, (a : ℝ) = (t : ℝ) - (Real.sqrt 3 * r / 2) ^ 2 →
        ∃ nodeA nodeE nodeR nodeQ nodeRho : Fin H.eventCount → ℝ,
          UniformRegularBlockNodeBounds P g Cderiv H N.params (N.records n) t x r A a
            nodeA nodeE nodeR nodeQ nodeRho)
    (hδ : ∀ s, 0 ≤ s → N.params.delta s ≤ δ s)
    (hact : ∀ n i b, CanonicalInsertion ((N.records n i).static b))
    (hfine : KappaFineScale P g N.params α
      (weightedMinLevel (fun A => cutoffBarrierConst (max A 1))) N.Ctime) :
    LocalKappaWideSupply F δ α N.params.neckRadius :=
  localKappaWideSupply_of_native_end N
    (weightedMinBoundEnd_of_nodeData N.params N.records Cderiv hnode)
    (seedRegularBlock_of_uniform_regular_block N.params N.records Cderiv hure)
    (fun A _ => ureBlockKappa_pos A) hδ hact hfine

end DifferentialGeometry.RicciFlow.LongTime
