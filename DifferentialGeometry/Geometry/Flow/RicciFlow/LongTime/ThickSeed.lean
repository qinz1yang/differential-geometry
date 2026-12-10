module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickScaleCurvatureRadiusLowerBound
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Seed
public import DifferentialGeometry.Geometry.Metric.Convergence.EinsteinLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitVolumeAlgebra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickLimitSmall
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Transport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickJetsInj
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThickJetsMain

public section

section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem ricci_of_canonical_defect (S : LatePointSequence F) (σ : ℕ → ℕ)
    (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (Φ : Convergence.PointedRiemannianConvergenceMaps S.pointedSeq L σ) (C : Convergence.MetricConvergenceData Φ)
    (hcan : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n)
    (x : L.M) (hdef : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      NormalizedRicciDefect (S.slices (σ n)) (Φ.map n x) < ε) :
    ∀ v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      ricciTensor L.metric x v w = -(1 / 2 : ℝ) * L.metric.inner x v w := by
  have h := DifferentialGeometry.Geometry.Metric.Convergence.ricci_eq_of_ricciDefect_tendsto_zero
    (c := 1) zero_lt_one S.pointedSeq L σ Φ C hcan x (by
      intro ε hε
      filter_upwards [hdef ε hε] with n hn
      simp only [LatePointSequence.pointedSeq, inv_one]
      change sSup (DifferentialGeometry.Geometry.Metric.Convergence.ricciDefectSet (scaleMetric (1 : ℝ) (zero_lt_one)
        ((S.slices (σ n)).normalizedMetric)) (Φ.map n x)) < ε
      have hscale : scaleMetric (1 : ℝ) (zero_lt_one)
          ((S.slices (σ n)).normalizedMetric) = (S.slices (σ n)).normalizedMetric := by
        apply SmoothRiemannianMetric.ext_inner
        intro y v w
        simp
      rw [hscale]
      exact hn)
  simpa only [mul_one, Nat.cast_one] using h


theorem canonical_limit_hyperbolic {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (S : LatePointSequence F) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (L : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (Φ : Convergence.PointedRiemannianConvergenceMaps S.pointedSeq L σ) (C : Convergence.MetricConvergenceData Φ)
    (hcan : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Φ n) :
    RicciEqualsMetricMultiple L.metric (-(1 / 2 : ℝ)) ∧
      hasConstantSectionalCurvature L.metric (-(1 / 4 : ℝ)) := by
  have hric : RicciEqualsMetricMultiple L.metric (-(1 / 2 : ℝ)) := by
    intro x
    apply ricci_of_canonical_defect S σ L Φ C hcan x
    obtain ⟨a, v, ha, hv, hseed⟩ := Convergence.exists_seed_at_limit_point Φ C hcan x
    obtain ⟨N, hN⟩ := eventually_atTop.mp hseed
    let T : LatePointSequence F :=
      { slices := fun n => S.slices (σ (n + N))
        times_tendsto := (S.times_tendsto.comp hσ.tendsto_atTop).comp (tendsto_add_atTop_nat N)
        point := fun n => Φ.map (n + N) x }
    have hs : ∀ n, HasNormalizedSeed (T.slices n) (T.point n) a v :=
      fun n => hN (n + N) (by omega)
    intro ε hε
    have hd := hLTF03 T a v 1 ha hv zero_lt_one hs ε hε
    have hc : ∀ᶠ n in atTop, NormalizedRicciDefect (T.slices n) (T.point n) < ε :=
      hd.mono fun n hn => hn (T.point n) (by
        change riemannianEDistOf (T.slices n).normalizedMetric (T.point n) (T.point n) < ENNReal.ofReal 1
        rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr zero_lt_one)
    obtain ⟨m, hm⟩ := eventually_atTop.mp hc
    refine eventually_atTop.mpr ⟨m + N, fun n hn => ?_⟩
    have h := hm (n - N) (by omega)
    change NormalizedRicciDefect (S.slices (σ (n - N + N))) (Φ.map (n - N + N) x) < ε at h
    rwa [Nat.sub_add_cancel (by omega : N ≤ n)] at h
  refine ⟨hric, ?_⟩
  convert ricciEq_constSec L.metric (-(1 / 2 : ℝ)) hric using 1
  norm_num

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

theorem exists_hyperbolic_subsequence {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (S : LatePointSequence F)
    (hjets : ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound
        (S.pointedSeq.connectedComponent.obj n) (S.pointedSeq.connectedComponent.obj n).basepoint R p C)
    (hinj : ∀ R : ℝ, 0 < R → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      ∀ x : (S.pointedSeq.connectedComponent.obj n).M,
        riemannianEDistOf (S.pointedSeq.connectedComponent.obj n).metric
          (S.pointedSeq.connectedComponent.obj n).basepoint x ≤ ENNReal.ofReal R →
        Bounds.HasInjRadiusAt (S.pointedSeq.connectedComponent.obj n) x η) :
    ∃ σ : ℕ → ℕ, ∃ hσ : StrictMono σ, ∃ H : FiniteVolumeHyperbolicModel.{0},
      PointedSmoothConverges (S.subsequence σ hσ) (uliftModel.{u} H) := by
  obtain ⟨Q, hcan, hconn, _, hsrcconn, hnest⟩ := exists_canonical_limit S hjets hinj
  let : ConnectedSpace Q.limit.M := hconn
  obtain ⟨O⟩ := limit_oriented S Q.subseq Q.limit Q.maps hsrcconn hnest
  have hcurv := (canonical_limit_hyperbolic Hp hdec hneg hLTF03 S Q.subseq Q.strictMono
    Q.limit Q.maps Q.convergence.metrics hcan).2
  obtain ⟨V, _, hV⟩ := canonical_limit_volume_bound Hp
  have hvol := (hV S Q.subseq Q.strictMono Q.limit Q.maps Q.convergence.metrics hcan).trans_lt
    (ENNReal.ofReal_lt_top : ENNReal.ofReal V < ⊤)
  obtain ⟨H, e, hp, hg⟩ := exists_ulift_hyperbolic_model Q.limit O Q.limit_complete hcurv hvol
  let L := modelPointed (uliftModel.{u} H)
  let e' : L.M ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯ Q.limit.M := e
  let Φ := Q.maps.pullback e' hp
  obtain ⟨C, hC⟩ := Q.maps.exists_metricConvergenceData_canonicalSourceData_pullback Q.convergence.metrics hcan e' hp hg
  obtain ⟨C', hC'⟩ := Convergence.exists_canonical_subseq_convergence Φ C hC
  exact ⟨Q.subseq, Q.strictMono, H, Φ.subseq, C', hC'⟩

theorem thickSequenceHasHyperbolicSubsequence {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (w : ℝ)
    (hjets : ∀ S : LatePointSequence F, IsWThickSequence S w →
      ∀ R : ℝ, 0 < R → ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound
          (S.pointedSeq.connectedComponent.obj n) (S.pointedSeq.connectedComponent.obj n).basepoint R p C)
    (hinj : ∀ S : LatePointSequence F, IsWThickSequence S w →
      ∀ R : ℝ, 0 < R → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
        ∀ x : (S.pointedSeq.connectedComponent.obj n).M,
          riemannianEDistOf (S.pointedSeq.connectedComponent.obj n).metric
            (S.pointedSeq.connectedComponent.obj n).basepoint x ≤ ENNReal.ofReal R →
          Bounds.HasInjRadiusAt (S.pointedSeq.connectedComponent.obj n) x η) :
    ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w := by
  intro _ S hS
  obtain ⟨σ, hσ, H, hconv⟩ := exists_hyperbolic_subsequence Hp hdec hneg hLTF03 S
    (hjets S hS) (hinj S hS)
  exact ⟨σ, hσ, uliftModel H, hconv⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end

section

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime
universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}

theorem thickSequenceHasHyperbolicSubsequence_of_tracedRegionSupply_and_seedSupply (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (hW2 : ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric
          (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2))
    (w : ℝ)
    (hQ1 : ∀ w : ℝ, 0 < w → ∃ T a v : ℝ, 0 < a ∧ 0 < v ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r →
        CurvatureRadius.curvatureRadius s.normalizedMetric p = ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
        HasNormalizedSeed s p a v) :
    ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w := by
  intro hw S hS
  obtain ⟨σ, hσ, H, hconv⟩ := exists_hyperbolic_subsequence Hp hdec hneg hLTF03 S
    (hjets_of_supplies Hp hdec hneg hLTF03 hW2 w hw hQ1 S hS)
    (hinj_of_supplies Hp hdec hneg hLTF03 hW2 w hw hQ1 S hS)
  exact ⟨σ, hσ, uliftModel H, hconv⟩

end DifferentialGeometry.RicciFlow.LongTime
end
end

open DifferentialGeometry.Geometry.Comparison.Volume

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.RicciFlow.LongTime Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem thick_seed : ∃ c : ℝ, 0 < c ∧
    ∀ (Q : ThreeManifold.EventData.OrientedThreeStage.{u}) (ĝ : Q.Metric) (p : Q.Carrier) (w r a : ℝ),
      0 < w → 0 < r → CurvatureRadius.curvatureRadius ĝ p = ENNReal.ofReal r →
      ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ĝ p r → 0 < a → a ≤ r →
      (∀ q ∈ riemannianBallOf ĝ p a, SectionalBoundedBelowAt ĝ q (-(a ^ 2)⁻¹)) ∧
        ENNReal.ofReal (c * w * a ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume ĝ p a := by
  obtain ⟨c, hc, hseed⟩ := seed_scale_down.{u}
  refine ⟨c, hc, ?_⟩
  intro Q ĝ p w r a hw hr hcr hvol ha har
  exact hseed Q.Carrier ĝ p w r a hw ha har
    (sec_lower_on_ball_of_curvatureRadius Q ĝ p hr hcr) hvol

theorem hasNormalizedSeed_of_uniformScaleLowerBound {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (hscale : ∀ w : ℝ, 0 < w → ∃ a : ℝ, 0 < a ∧ ∃ T : ℝ,
      ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (p : s.stage.Carrier) (ρ : ℝ), 0 < ρ →
        CurvatureRadius.curvatureRadius s.normalizedMetric p = ENNReal.ofReal ρ →
        ENNReal.ofReal (w * ρ ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p ρ → a ≤ ρ) :
    ∀ w : ℝ, 0 < w → ∃ T a v : ℝ, 0 < a ∧ 0 < v ∧
      ∀ s : RegularSlice F.observation, T ≤ s.time → ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r →
        CurvatureRadius.curvatureRadius s.normalizedMetric p = ENNReal.ofReal r →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
        HasNormalizedSeed s p a v := by
  obtain ⟨c, hc, hseed⟩ := thick_seed.{u}
  intro w hw
  obtain ⟨a, ha, T, hT⟩ := hscale w hw
  refine ⟨T, a, c * w, ha, mul_pos hc hw, ?_⟩
  intro s hs p r hr hcr hvol
  exact hseed s.stage s.normalizedMetric p w r a hw hr hcr hvol ha (hT s hs p r hr hcr hvol)

theorem thickSequenceHasHyperbolicSubsequence_of_curvatureBounds {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hneg : EventuallyNegativeScalar F)
    (hLTF03 : ∀ (S : LatePointSequence F) (a v R : ℝ),
      SeedHyperbolicOnFixedBallsSeq Hp hdec hneg S a v R)
    (hW2 : ∀ w : ℝ, 0 < w → ∃ T Λ b τ C : ℝ, 0 < T ∧ 1 ≤ Λ ∧ 0 < b ∧ 0 < τ ∧ 0 < C ∧
      τ * b ^ 2 < 1 / 2 ∧
      ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
      ∀ (p : (s.history.stageAt (sliceTop s)).Carrier) (r : ℝ), 0 < r →
        r ≤ b * Real.sqrt s.time →
        (∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) p r,
          SectionalBoundedBelowAt (s.history.stageMetric (s.history.activeStage (sliceTop s))
            s.time) q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric
          (s.history.activeStage (sliceTop s)) s.time) p r →
        (∀ n (i : Fin (F.tower.history n).eventCount),
          (F.tower.history n).time i.succ ∈ Icc (s.time / 2) s.time →
          ∀ h, Λ * (Hp.records n i).nominalRadius h ≤ r) →
        s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (C / r ^ 2))
    (K : ℕ)
    (hW1 : ∃ (b T C : ℝ → ℝ), (∀ w : ℝ, 0 < w → 0 < b w) ∧ (∀ w, 0 < C w) ∧
      ∀ w : ℝ, 0 < w → ∀ s : RegularSlice F.observation, T w ≤ s.time →
      ∀ (p : s.stage.Carrier) (r : ℝ), 0 < r → r ≤ b w →
        (∃ z ∈ connectedComponent p,
          ¬ SectionalBoundedBelowAt s.normalizedMetric z 0) →
        (∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          SectionalBoundedBelowAt s.normalizedMetric q (-(r ^ 2)⁻¹)) →
        ENNReal.ofReal (w * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume s.normalizedMetric p r →
        ∀ k : ℕ, k ≤ K → ∀ q ∈ riemannianBallOf s.normalizedMetric p r,
          curvatureDerivativeNorm s.normalizedMetric k q ≤ C w * (r ^ (k + 2))⁻¹)
    (w : ℝ) :
    ThickSequenceHasHyperbolicSubsequence Hp hdec hneg w :=
  thickSequenceHasHyperbolicSubsequence_of_tracedRegionSupply_and_seedSupply Hp hdec hneg hLTF03 hW2 w
    (hasNormalizedSeed_of_uniformScaleLowerBound (thick_scale_lower_bound Hp K hW1))

end DifferentialGeometry.RicciFlow.LongTime
