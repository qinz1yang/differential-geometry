module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.FiniteMetricLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MetricCutCapPresentationInvariants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NoScalarCurvatureBlowupSequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PuncturedConeRay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RescaledConeFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTowerTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckTracedRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelTimeFromRegularSlices.NeckRadiusRegime
public import DifferentialGeometry.Geometry.Metric.ScaleDistance

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

section
set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem hflowNRay_of_PlData
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hPlN' :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              ∀ times : ℕ → Ico (0 : ℝ) rho, Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho) →
                ∀ᶠ m in atTop, ∀ᶠ i in atTop,
                  (F.tower.history (idx' (f i))).toHistory.isTracedRegion (t' (f i))
                    (Phi.map i (ray (times m)))
                    (1 / (2 * Real.sqrt (metricScalarAt
                      ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))))
                    (metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))⁻¹
                    (1200 * metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
        ε ≤ coneAccuracy →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
      ∀ A : ℝ, 0 < A →
      ∀ idx : ℕ → ℕ,
      let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
      ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
        (∀ i, (s i).time = (t i : ℝ)) →
      ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
        (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
        (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
        (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
        (∀ i, x i ∈ riemannianBallOf
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
        Tendsto (fun i => (t i : ℝ)) atTop atTop →
        Tendsto (fun i => metricScalarAt
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
        (∀ i, r i < q.neckRadius (t i)) →
        Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
        Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
      ∃ (rho : ℝ) (hrho : 0 < rho),
        ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
        let _ : EMetricSpace Pl.M := Pl.emetricSpace
        ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
          (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
           (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
             algebraicCurvatureOperatorNonnegativeCone) ∧
           (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
           (∀ R : ℝ, 0 ≤ R → R < rho →
             IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
           Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
           Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
             (cocompact Pl.M) ∧
           (∀ y : Pl.M, ¬ Tendsto ray
             (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
           Tendsto (fun v => metricScalarAt Pl.metric (ray v))
             (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
           ∀ᶠ v : Ico (0 : ℝ) rho in
               comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
             Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
          ∀ W : TopologicalSpace.Opens Pl.M,
          ∀ (xW : ℕ → W),
            (∃ times : ℕ → Ico (0 : ℝ) rho, (∀ n, (xW n : Pl.M) = ray (times n)) ∧
              Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho)) →
          ∀ (R₀ : ℝ), 0 < R₀ →
            (∀ n, 2 ≤ metricScalarAt Pl.metric (xW n : Pl.M)) →
            Tendsto (fun n => metricScalarAt Pl.metric (xW n : Pl.M)) atTop atTop →
            (∀ n, IsCompact (riemannianClosedBallOf (Pl.metric.restrictOpen W) (xW n)
              (4 * R₀ / Real.sqrt (metricScalarAt Pl.metric (xW n : Pl.M))))) →
            ∃ (j : ℕ → ℕ) (_ : StrictMono j) (A₂ : ℕ → ℝ) (hA₂ : ∀ n, 0 < A₂ n),
              Tendsto (fun n => A₂ n / metricScalarAt Pl.metric (xW (j n) : Pl.M)) atTop (𝓝 1) ∧
              ∃ (P₂ : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
                (V : TopologicalSpace.Opens P₂.M)
                (hp : P₂.basepoint ∈ V) (_ : PathConnectedSpace V) (tau : ℝ) (htau : 0 < tau)
                (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V),
                g 0 = P₂.metric.restrictOpen V ∧
                IsSolutionOn ({ metric := g } : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := V)) (Analysis.TimeInterval.RealTimeInterval.closed (-tau) 0 (by linarith)) ∧
                (∀ t ∈ Icc (-tau) 0, ∀ y : V, metricAlgebraicCurvatureTensorAt (g t) y ∈
                  algebraicCurvatureOperatorNonnegativeCone (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)) ∧
                metricScalarAt P₂.metric P₂.basepoint = 1 ∧
                ∃ C : ℕ → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel V W ∞,
                  (∀ n, C n ⟨P₂.basepoint, hp⟩ = xW (j n)) ∧
                  ∃ r : ℝ, 0 < r ∧ IsCompact (riemannianClosedBallOf (g 0) ⟨P₂.basepoint, hp⟩ r) ∧
                  (∀ᶠ n in atTop,
                    riemannianClosedBallOf (g 0) ⟨P₂.basepoint, hp⟩ r ⊆ (C n).source ∧
                    riemannianClosedBallOf (scaleMetric (A₂ n) (hA₂ n) (Pl.metric.restrictOpen W))
                      (xW (j n)) (r / 4) ⊆
                        (C n) '' riemannianClosedBallOf (g 0) ⟨P₂.basepoint, hp⟩ r) ∧
                  ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
                    ∀ a ∈ riemannianClosedBallOf (g 0) ⟨P₂.basepoint, hp⟩ r,
                    ∀ b ∈ riemannianClosedBallOf (g 0) ⟨P₂.basepoint, hp⟩ r,
                      |(riemannianEDistOf
                          (scaleMetric (A₂ n) (hA₂ n) (Pl.metric.restrictOpen W))
                          (C n a) (C n b)).toReal -
                        (riemannianEDistOf (g 0) a b).toReal| < eta := by
  obtain ⟨ε₁, hε₁, hpl⟩ := hPlN'
  refine ⟨ε₁, hε₁, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hb hε hC1 hC2 A hA idx H
    t s hs p x r htime hsmall hvol hx htlim hbad hnat hzero hratio
  obtain ⟨rho, hrho, Pl, ray, hten, A', hA', Hbase, hHbase, hrhoB, idx', t', p', anchor, r', hr',
    htlim', htime', hsmall', hvol', hanchor', Q, hQ, hQeq, f, hf, Phi, M, hcan, hneckR⟩ :=
    hpl S F q hTower hdiag hacc hrad hord hb hε hC1 hC2 A hA idx t s hs p x r htime hsmall hvol
      hx htlim hbad hnat hzero hratio
  refine ⟨rho, hrho, Pl, ray, hten, ?_⟩
  intro W xW hadm R₀ hR₀ hQW hQWlim hcompactW
  obtain ⟨times, hxt, htimes⟩ := hadm
  refine native_coneFlow_of_neckTraced S F hTower hb A' hA' Hbase hHbase rho hrhoB idx' t'
    p' anchor r' hr' htlim' htime' hsmall' hvol' hanchor' Q hQ hQeq f hf Pl Phi M hcan
    hten.2.2.1 W xW R₀ hR₀ hQW hQWlim hcompactW ?_
  filter_upwards [hneckR times htimes] with m hm
  rw [hxt m]
  exact hm

theorem native_hnzero_of_PlData
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hPlN' :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              ∀ times : ℕ → Ico (0 : ℝ) rho, Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho) →
                ∀ᶠ m in atTop, ∀ᶠ i in atTop,
                  (F.tower.history (idx' (f i))).toHistory.isTracedRegion (t' (f i))
                    (Phi.map i (ray (times m)))
                    (1 / (2 * Real.sqrt (metricScalarAt
                      ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))))
                    (metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))⁻¹
                    (1200 * metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
        ε ≤ coneAccuracy →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
      ∀ A : ℝ, 0 < A →
      ∀ idx : ℕ → ℕ,
      let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
      ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
        (∀ i, (s i).time = (t i : ℝ)) →
      ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
        (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
        (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
        (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
        (∀ i, x i ∈ riemannianBallOf
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
        Tendsto (fun i => (t i : ℝ)) atTop atTop →
        Tendsto (fun i => metricScalarAt
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
        (∀ i, r i < q.neckRadius (t i)) →
        Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
        Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
      False :=
  native_hnzero_of_flowRay P g (hflowNRay_of_PlData P g hPlN')

theorem hspineTwoLevelTime_of_PlData
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hPlN' :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              ∀ times : ℕ → Ico (0 : ℝ) rho, Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho) →
                ∀ᶠ m in atTop, ∀ᶠ i in atTop,
                  (F.tower.history (idx' (f i))).toHistory.isTracedRegion (t' (f i))
                    (Phi.map i (ray (times m)))
                    (1 / (2 * Real.sqrt (metricScalarAt
                      ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))))
                    (metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))⁻¹
                    (1200 * metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))) :
    HSpineTwoLevelTime.{u} P g :=
  hspineTwoLevelTime_of_hnreg P g
    (native_hnreg_of_hnzero P g (native_hnzero_of_PlData P g hPlN'))

end DifferentialGeometry.RicciFlow.LongTime

end
end

section
set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow

open DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold

open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Topology.ThreeManifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold CapCore.ThreeSpaceModel ∞ M]
  {g : SmoothRiemannianMetric CapCore.ThreeSpaceModel M} {eps : ℝ} {v : M}

theorem coneAccuracy_lt_twenty_thousandth :
    coneAccuracy < 1 / 20000 := by
  have hu : coneAccuracy ≤
      (1 / 4000000 / 26000 / 64) / (13000 * 13000) := by
    unfold coneAccuracy
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  exact hu.trans_lt (by norm_num)

variable [SigmaCompactSpace M] {C1 C2 : ℝ} {x : M}

omit [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialLocalCap.ball_subset_interior_core {U : Set M}
    (data : Perelman.CanonicalNeighborhood.SpatialLocalCap g eps x U)
    (deep : ∀ y ∈ data.tube, 10000 / Real.sqrt (metricScalarAt g x) ≤ metricDistance g x y)
    (hQ : 0 < metricScalarAt g x) :
    riemannianBallOf g x (1 / Real.sqrt (metricScalarAt g x)) ⊆ interior data.core.carrier := by
  have hroot : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr hQ
  have hconn : IsPreconnected (riemannianBallOf g x (1 / Real.sqrt (metricScalarAt g x))) :=
    (isPathConnected_riemannianBallOf g x
      (div_pos one_pos hroot)).isConnected.isPreconnected
  have hxB : x ∈ riemannianBallOf g x (1 / Real.sqrt (metricScalarAt g x)) := by
    change riemannianEDistOf g x x < _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (div_pos one_pos hroot)
  have hsub : riemannianBallOf g x (1 / Real.sqrt (metricScalarAt g x)) ⊆
      interior data.core.carrier ∪ (closure data.core.carrier)ᶜ := by
    intro z hzB
    by_contra hzuv
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hzuv
    have hzcore : z ∈ frontier data.core.carrier := ⟨hzuv.2, hzuv.1⟩
    have hztube : z ∈ data.tube := by
      rw [← data.overlap_eq] at hzcore
      exact hzcore.2
    have hdeep := deep z hztube
    have hlt : metricDistance g x z < 1 / Real.sqrt (metricScalarAt g x) := by
      change riemannianEDistOf g x z < _ at hzB
      rw [metricDistance]
      exact ENNReal.toReal_lt_of_lt_ofReal hzB
    have hle : 1 / Real.sqrt (metricScalarAt g x) ≤
        10000 / Real.sqrt (metricScalarAt g x) :=
      div_le_div_of_nonneg_right (by norm_num) hroot.le
    linarith
  exact hconn.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset_closure) hsub ⟨x, hxB, data.center_inside⟩

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.alternative_eq_neck_of_near_minimizing
    (W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x)
    (hW : W.capTubeHasNeckChart eps) (heps : eps ≤ coneAccuracy)
    {gamma : ℝ → M} {a t b : ℝ} (hat : a < t) (htb : t < b)
    (hmin : ∀ s ∈ Icc a b, ∀ u ∈ Icc a b,
      riemannianEDistOf g (gamma s) (gamma u) = ENNReal.ofReal |s - u|)
    (hnear : riemannianEDistOf g x (gamma t) <
      ENNReal.ofReal (1 / Real.sqrt (metricScalarAt g x)))
    (hratio : metricScalarAt g x ≤ 2 * metricScalarAt g (gamma t))
    (hleft : C2 * metricScalarAt g (gamma a) < metricScalarAt g x)
    (hright : C2 * metricScalarAt g x < metricScalarAt g (gamma b)) :
    ∃ neck : Perelman.CanonicalNeighborhood.SpatialLocalNeck g eps x W.domain.carrier,
      W.alternative = Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck neck := by
  have hepssmall : eps < 1 / 20000 :=
    heps.trans_lt coneAccuracy_lt_twenty_thousandth
  have hC2 : 0 < C2 := zero_lt_one.trans_le W.one_le_comparison_constant
  have hnotA : gamma a ∉ W.domain.carrier := by
    intro h
    have hlow := mul_le_mul_of_nonneg_left (W.scalar_bounds _ h).1 hC2.le
    rw [← mul_assoc, mul_inv_cancel₀ hC2.ne', one_mul] at hlow
    linarith
  have hnotB : gamma b ∉ W.domain.carrier := by
    intro h
    linarith [(W.scalar_bounds _ h).2]
  have hcomp : gamma a ∈ connectedComponent x := by
    have hfin : riemannianEDistOf g x (gamma a) <
        ENNReal.ofReal (1 / Real.sqrt (metricScalarAt g x) + |t - a| + 1) := by
      calc riemannianEDistOf g x (gamma a)
          ≤ riemannianEDistOf g x (gamma t) + riemannianEDistOf g (gamma t) (gamma a) :=
            riemannianEDistOf_triangle g _ _ _
        _ < ENNReal.ofReal (1 / Real.sqrt (metricScalarAt g x)) +
              ENNReal.ofReal (|t - a| + 1) := by
            rw [hmin t ⟨hat.le, htb.le⟩ a ⟨le_rfl, (hat.trans htb).le⟩]
            exact ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hnear
              (ENNReal.ofReal_le_ofReal (by linarith))
        _ = _ := by
            rw [← ENNReal.ofReal_add (div_nonneg zero_le_one (Real.sqrt_nonneg _))
              (add_nonneg (abs_nonneg _) zero_le_one), add_assoc]
    have hball : gamma a ∈ {y : M | riemannianEDistOf g x y <
        ENNReal.ofReal (1 / Real.sqrt (metricScalarAt g x) + |t - a| + 1)} := hfin
    exact Geometry.Metric.edistOf_ball_subset_connCompOpen g x _ hball
  cases halt : W.alternative with
  | neck data => exact ⟨data, rfl⟩
  | positive whole _ _ => exact (hnotA (whole.symm ▸ hcomp)).elim
  | round whole _ => exact (hnotA (whole.symm ▸ hcomp)).elim
  | cap data deep =>
    exfalso
    obtain ⟨v, nk, hmap⟩ := hW data deep halt
    have hfront : frontier data.core.carrier =
        range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (z, 0)) := by
      rw [← data.inner_boundary]
      ext y
      constructor
      · rintro ⟨⟨z, w⟩, ⟨_, hw⟩, rfl⟩
        have hw0 : w = 0 := hw
        subst w
        exact ⟨z, (hmap _).symm⟩
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, hmap _⟩
    have hcoreU : data.core.carrier ⊆ W.domain.carrier := fun y hy => by
      rw [data.union_eq]
      exact Or.inl hy
    have hxt : gamma t ∈ interior data.core.carrier := by
      apply Perelman.CanonicalNeighborhood.SpatialLocalCap.ball_subset_interior_core data deep W.Q_pos
      exact hnear
    have hband : gamma t ∈ nk.map '' (univ ×ˢ Icc (-50 : ℝ) 50) :=
      minimizer_mem_boundary_neck_band nk hepssmall hfront
        hat htb hmin (fun h => hnotA (hcoreU (interior_subset h)))
        (fun h => hnotB (hcoreU (interior_subset h))) hxt
    have hlen : (50 : ℝ) < eps⁻¹ := by
      apply (lt_inv_comm₀ (by norm_num) nk.eps_pos).mpr
      linarith
    have hwindow : gamma t ∈ nk.map '' (univ ×ˢ Ioo (-eps⁻¹) eps⁻¹) := by
      apply image_mono _ hband
      intro z hz
      exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have hRt : metricScalarAt g (gamma t) ≤ 2 * metricScalarAt g v := by
      have hcoef : 1 + 4323 * eps ≤ 2 := by linarith
      exact (nk.scalar_bounds_on_image_window hwindow).2.trans
        (mul_le_mul_of_nonneg_right hcoef nk.Q_pos.le)
    have hvTube : v ∈ data.tube := by
      rw [← data.tube_eq]
      exact ⟨(nk.center, 0), ⟨mem_univ _, by norm_num⟩, (hmap _).trans nk.center_eq⟩
    have hbound := nk.image_slab_subset_closedBall (by norm_num) hlen hband
    have hsqrt : Real.sqrt (1 + eps) ≤ 2 := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · norm_num
      · linarith [nk.eps_small]
    have hrootv : 0 < Real.sqrt (metricScalarAt g v) := Real.sqrt_pos.mpr nk.Q_pos
    have hrootx : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr W.Q_pos
    have hedist : riemannianEDistOf g v (gamma t) ≤
        ENNReal.ofReal (112 / Real.sqrt (metricScalarAt g v)) := by
      exact hbound.trans (ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (by nlinarith) (Real.sqrt_nonneg _)))
    have hxv : Real.sqrt (metricScalarAt g x) ≤ 2 * Real.sqrt (metricScalarAt g v) := by
      have h4 : metricScalarAt g x ≤ 4 * metricScalarAt g v := by linarith
      calc Real.sqrt (metricScalarAt g x) ≤ Real.sqrt (4 * metricScalarAt g v) :=
            Real.sqrt_le_sqrt h4
        _ = 2 * Real.sqrt (metricScalarAt g v) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
    have h112 : 112 / Real.sqrt (metricScalarAt g v) ≤
        224 / Real.sqrt (metricScalarAt g x) := by
      rw [div_le_div_iff₀ hrootv hrootx]
      nlinarith
    have hvx : riemannianEDistOf g x v ≤
        ENNReal.ofReal (225 / Real.sqrt (metricScalarAt g x)) := by
      calc riemannianEDistOf g x v
          ≤ riemannianEDistOf g x (gamma t) + riemannianEDistOf g (gamma t) v :=
            riemannianEDistOf_triangle g _ _ _
        _ ≤ ENNReal.ofReal (1 / Real.sqrt (metricScalarAt g x)) +
              ENNReal.ofReal (224 / Real.sqrt (metricScalarAt g x)) := by
            refine add_le_add hnear.le ?_
            rw [riemannianEDistOf_comm]
            exact hedist.trans (ENNReal.ofReal_le_ofReal h112)
        _ = _ := by
            rw [← ENNReal.ofReal_add (div_nonneg zero_le_one (Real.sqrt_nonneg _))
              (div_nonneg (by norm_num) (Real.sqrt_nonneg _)), ← add_div]
            norm_num
    have hdist : metricDistance g x v ≤ 225 / Real.sqrt (metricScalarAt g x) := by
      rw [metricDistance]
      exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) hvx
    have hdeep := (deep v hvTube).trans hdist
    have : (10000 : ℝ) ≤ 225 := by
      have := (div_le_div_iff_of_pos_right hrootx).mp hdeep
      exact this
    norm_num at this

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem slice_traced_of_near_segment
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γf : ClosedBirthConstants} {C1 C2 : ℝ}
    (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.neckRadius t = (chainDiagonal S).neckRadius t)
    (hC1 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1) (hC2 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2) :
    ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
      ∀ (Z : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}), s.stage = Z → ∀ h : Z.Metric, HEq s.metric h →
      ∀ (c : ℝ) (hc : 0 < c) (y : Z.Carrier) (gamma : ℝ → Z.Carrier) (L v : ℝ),
        0 < v → v < L →
        (q.neckRadius s.time ^ 2)⁻¹ < metricScalarAt h y →
        (∀ a ∈ Icc (0 : ℝ) L, ∀ b ∈ Icc (0 : ℝ) L,
          riemannianEDistOf (scaleMetric c hc h) (gamma a) (gamma b) =
            ENNReal.ofReal |a - b|) →
        riemannianEDistOf (scaleMetric c hc h) y (gamma v) <
          ENNReal.ofReal (1 / Real.sqrt (metricScalarAt (scaleMetric c hc h) y)) →
        metricScalarAt h y ≤ 2 * metricScalarAt h (gamma v) →
        C2 * metricScalarAt h (gamma 0) < metricScalarAt h y →
        C2 * metricScalarAt h y < metricScalarAt h (gamma L) →
        ∀ yt : (s.history.stageAt ⟨s.time, s.positive.le, le_rfl⟩).Carrier, HEq yt y →
          s.history.isTracedRegion ⟨s.time, s.positive.le, le_rfl⟩ yt
            (1 / (2 * Real.sqrt (metricScalarAt h y))) (metricScalarAt h y)⁻¹
            (1200 * metricScalarAt h y) := by
  obtain ⟨T, hT⟩ := native_chosen_neck_traced_of_chain S F hTower q hdiag hC1 hC2
  refine ⟨T, ?_⟩
  intro s hs Z hZ h hh c hc y gamma L v hv hvL hR hmin hnear hratio hleft hright yt hyt
  subst hZ
  cases hh
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hQy : 0 < metricScalarAt s.metric y :=
    lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR
  obtain ⟨W, hW, hneck⟩ := hT s hs y hR
  have hg0 : gamma (Real.sqrt c * 0) = gamma 0 := by rw [mul_zero]
  have hgv : gamma (Real.sqrt c * (v / Real.sqrt c)) = gamma v := by
    rw [mul_div_cancel₀ _ hsc.ne']
  have hgL : gamma (Real.sqrt c * (L / Real.sqrt c)) = gamma L := by
    rw [mul_div_cancel₀ _ hsc.ne']
  have hmin' := DifferentialGeometry.edist_reparam_of_scaled s.metric hc gamma hmin
  have hnear' : riemannianEDistOf s.metric y (gamma (Real.sqrt c * (v / Real.sqrt c))) <
      ENNReal.ofReal (1 / Real.sqrt (metricScalarAt s.metric y)) := by
    rw [hgv]
    rw [edistOf_scale, metricScalarAt_scaleMetric] at hnear
    have hrw : 1 / Real.sqrt (c⁻¹ * metricScalarAt s.metric y) =
        Real.sqrt c * (1 / Real.sqrt (metricScalarAt s.metric y)) := by
      rw [Real.sqrt_mul (inv_nonneg.mpr hc.le), Real.sqrt_inv]
      field_simp
    rw [hrw, ENNReal.ofReal_mul hsc.le] at hnear
    refine lt_of_not_ge fun hge => ?_
    exact (not_lt.mpr (mul_le_mul' le_rfl hge)) hnear
  have hv0 : (0 : ℝ) < v / Real.sqrt c := div_pos hv hsc
  have hvL' : v / Real.sqrt c < L / Real.sqrt c := div_lt_div_of_pos_right hvL hsc
  obtain ⟨nk, hnk⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.alternative_eq_neck_of_near_minimizing W
    (gamma := fun σ => gamma (Real.sqrt c * σ)) hW Γf.epsilon_cone
    hv0 hvL' hmin' hnear' (by rw [hgv]; exact hratio) (by rw [hg0]; exact hleft)
    (by rw [hgL]; exact hright)
  exact hneck nk hnk yt hyt

theorem near_conditions_of_scaled {C2 Q Rx Rg Rg0 Rgl c0 Lv : ℝ} (hQ : 0 < Q)
    (hL : max 2 (|C2| * (|c0| + 1) + 1) < Lv)
    (hx : Rx / Q ∈ Ioo (Lv - 1 / 2) (Lv + 1 / 2)) (hg : Rg / Q ∈ Ioo (Lv - 1 / 2) (Lv + 1 / 2))
    (hg0 : Rg0 / Q ∈ Ioo (c0 - 1 / 2) (c0 + 1 / 2)) (hgl : |C2| * (Lv + 1) < Rgl / Q) :
    Rx ≤ 2 * Rg ∧ C2 * Rg0 < Rx ∧ C2 * Rx < Rgl ∧ 1 < Rx / Q ∧ Rx / Q < Lv + 1 := by
  have h2 : 2 < Lv := (le_max_left _ _).trans_lt hL
  have hC : |C2| * (|c0| + 1) + 1 < Lv := (le_max_right _ _).trans_lt hL
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hg1, hg2⟩ := hg
  obtain ⟨h01, h02⟩ := hg0
  have hRx : Rx = Q * (Rx / Q) := by field_simp
  have hRg : Rg = Q * (Rg / Q) := by field_simp
  have hRg0 : Rg0 = Q * (Rg0 / Q) := by field_simp
  have hRgl : Rgl = Q * (Rgl / Q) := by field_simp
  have habs0 : |Rg0 / Q| ≤ |c0| + 1 := by
    rw [abs_le]
    constructor <;> linarith [neg_abs_le c0, le_abs_self c0]
  have habsx : |Rx / Q| ≤ Lv + 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hC2abs : 0 ≤ |C2| := abs_nonneg C2
  have hleft' : C2 * (Rg0 / Q) < Rx / Q := by
    calc C2 * (Rg0 / Q) ≤ |C2 * (Rg0 / Q)| := le_abs_self _
      _ = |C2| * |Rg0 / Q| := abs_mul _ _
      _ ≤ |C2| * (|c0| + 1) := mul_le_mul_of_nonneg_left habs0 hC2abs
      _ < Rx / Q := by linarith
  have hright' : C2 * (Rx / Q) < Rgl / Q := by
    calc C2 * (Rx / Q) ≤ |C2 * (Rx / Q)| := le_abs_self _
      _ = |C2| * |Rx / Q| := abs_mul _ _
      _ ≤ |C2| * (Lv + 1) := mul_le_mul_of_nonneg_left habsx hC2abs
      _ < Rgl / Q := hgl
  refine ⟨?_, ?_, ?_, by linarith, by linarith⟩
  · rw [hRx, hRg]
    nlinarith
  · rw [hRx, hRg0]
    nlinarith
  · rw [hRx, hRgl]
    nlinarith

theorem rayNeck_of_segment
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γf : ClosedBirthConstants} {C1 C2 : ℝ}
    (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.neckRadius t = (chainDiagonal S).neckRadius t)
    (hC1 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1) (hC2 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2)
    (idx : ℕ → ℕ) (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).toHistory.horizon)
    (anchor : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
    (htlim : Tendsto (fun i => (t i : ℝ)) atTop atTop)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQnr : ∀ i, (q.neckRadius (t i) ^ 2)⁻¹ ≤ Q i)
    (sl : ℕ → RegularSlice F.observation) (hsl : ∀ i, (sl i).time = (t i : ℝ))
    (hbr : ∀ i, SliceTowerTraceAt F (sl i) (idx i) (t i))
    (f : ℕ → ℕ) (hf : StrictMono f) (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (Phi : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier
            basepoint := anchor i
            metric := scaleMetric (Q i) (hQ i)
              ((F.tower.history (idx i)).toHistory.stageMetric
                ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n)
    {rho : ℝ} (hrho : 0 < rho) (ray : Ico (0 : ℝ) rho → Pl.M)
    (hblow : Tendsto (fun v => metricScalarAt Pl.metric (ray v))
      (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop)
    (ell : ℕ → ℝ)
    (γ : ∀ n, ℝ → ((F.tower.history (idx (f n))).toHistory.stageAt (t (f n))).Carrier)
    (hell : Tendsto ell atTop (𝓝 rho))
    (hmin : ∀ n, ∀ v ∈ Icc (0 : ℝ) (ell n), ∀ w ∈ Icc (0 : ℝ) (ell n),
      riemannianEDistOf (scaleMetric (Q (f n)) (hQ (f n))
        ((F.tower.history (idx (f n))).toHistory.stageMetric
          ((F.tower.history (idx (f n))).toHistory.activeStage (t (f n))) (t (f n))))
        (γ n v) (γ n w) = ENNReal.ofReal |v - w|)
    (hstay : ∀ v : Ico (0 : ℝ) rho, ∀ᶠ n in atTop, γ n v ∈ Phi.target n)
    (hconv : ∀ v : Ico (0 : ℝ) rho,
      Tendsto (fun n => (Phi.partialDiffeomorph n).symm (γ n v)) atTop (𝓝 (ray v)))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((F.tower.history (idx (f n))).toHistory.stageMetric
        ((F.tower.history (idx (f n))).toHistory.activeStage (t (f n))) (t (f n)))
      (γ n (ell n)) / Q (f n)) atTop atTop) :
    ∀ times : ℕ → Ico (0 : ℝ) rho, Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho) →
      ∀ᶠ m in atTop, ∀ᶠ i in atTop,
        (F.tower.history (idx (f i))).toHistory.isTracedRegion (t (f i))
          (Phi.map i (ray (times m)))
          (1 / (2 * Real.sqrt (metricScalarAt
            ((F.tower.history (idx (f i))).toHistory.stageMetric
              ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
            (Phi.map i (ray (times m))))))
          (metricScalarAt ((F.tower.history (idx (f i))).toHistory.stageMetric
              ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
            (Phi.map i (ray (times m))))⁻¹
          (1200 * metricScalarAt ((F.tower.history (idx (f i))).toHistory.stageMetric
              ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
            (Phi.map i (ray (times m)))) := by
  obtain ⟨T, hT⟩ := slice_traced_of_near_segment S F hTower q hdiag hC1 hC2
  intro times htimes
  have htimes' : Tendsto times atTop (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) :=
    tendsto_comap_iff.mpr htimes
  let G : ∀ n, ((F.tower.history (idx (f n))).toHistory.stageAt (t (f n))).Metric :=
    fun n => (F.tower.history (idx (f n))).toHistory.stageMetric
      ((F.tower.history (idx (f n))).toHistory.activeStage (t (f n))) (t (f n))
  have hnorm (n : ℕ) (z : ((F.tower.history (idx (f n))).toHistory.stageAt (t (f n))).Carrier) :
      metricScalarAt (scaleMetric (Q (f n)) (hQ (f n)) (G n)) z =
        metricScalarAt (G n) z / Q (f n) := by
    rw [metricScalarAt_scaleMetric, inv_mul_eq_div]
  have hsx (v : Ico (0 : ℝ) rho) : Tendsto (fun n => metricScalarAt (G n) (Phi.map n (ray v)) /
      Q (f n)) atTop (𝓝 (metricScalarAt Pl.metric (ray v))) := by
    have h := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_tendsto_of_metricCG_canonical_domains
      M hcanonical (ray v)
    exact h.congr fun n => hnorm n _
  have hsg (v : Ico (0 : ℝ) rho) : Tendsto (fun n => metricScalarAt (G n) (γ n v) /
      Q (f n)) atTop (𝓝 (metricScalarAt Pl.metric (ray v))) := by
    have h := Convergence.pointedScalar_tendsto_of_inverse_tendsto M hcanonical (fun n => γ n v)
      (hstay v) (hconv v)
    exact h.congr fun n => hnorm n _
  have hdist (v : Ico (0 : ℝ) rho) : Tendsto (fun n => riemannianEDistOf
      (scaleMetric (Q (f n)) (hQ (f n)) (G n)) (Phi.map n (ray v)) (γ n v)) atTop (𝓝 0) :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.tendsto_edist_map_of_inverse M hcanonical (fun n => γ n v) (hstay v) (hconv v)
  let v0 : Ico (0 : ℝ) rho := ⟨0, le_rfl, hrho⟩
  let c0 : ℝ := metricScalarAt Pl.metric (ray v0)
  have hvpos : ∀ᶠ v : Ico (0 : ℝ) rho in comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
      0 < (v : ℝ) :=
    (tendsto_comap : Tendsto (Subtype.val : Ico (0 : ℝ) rho → ℝ) _ (𝓝 rho)).eventually
      (Ioi_mem_nhds hrho)
  have hev : ∀ᶠ v : Ico (0 : ℝ) rho in comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
      ∀ᶠ n in atTop,
        (F.tower.history (idx (f n))).toHistory.isTracedRegion (t (f n)) (Phi.map n (ray v))
          (1 / (2 * Real.sqrt (metricScalarAt (G n) (Phi.map n (ray v)))))
          (metricScalarAt (G n) (Phi.map n (ray v)))⁻¹
          (1200 * metricScalarAt (G n) (Phi.map n (ray v))) := by
    filter_upwards [hblow.eventually_gt_atTop (max 2 (|C2| * (|c0| + 1) + 1)), hvpos]
      with v hv hv0
    set Lv := metricScalarAt Pl.metric (ray v) with hLv
    have hL2 : 2 < Lv := (le_max_left _ _).trans_lt hv
    have hLpos : 0 < Lv + 1 := by linarith
    have hroot : 0 < Real.sqrt (Lv + 1) := Real.sqrt_pos.mpr hLpos
    filter_upwards [(hsx v).eventually (Ioo_mem_nhds (show Lv - 1 / 2 < Lv by linarith)
        (show Lv < Lv + 1 / 2 by linarith)),
      (hsg v).eventually (Ioo_mem_nhds (show Lv - 1 / 2 < Lv by linarith)
        (show Lv < Lv + 1 / 2 by linarith)),
      (hsg v0).eventually (Ioo_mem_nhds (show c0 - 1 / 2 < c0 by linarith)
        (show c0 < c0 + 1 / 2 by linarith)),
      hhigh.eventually_gt_atTop (|C2| * (Lv + 1)),
      (hdist v).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (div_pos one_pos hroot))),
      hell.eventually_const_lt v.property.2,
      ((htlim.comp hf.tendsto_atTop).eventually_ge_atTop T : ∀ᶠ n in atTop, T ≤ (t (f n) : ℝ))]
      with n hx hg hg0 hgl hd hvell hTn
    obtain ⟨h1, h2, h3, h4, h5⟩ := near_conditions_of_scaled (Q := Q (f n)) (hQ (f n))
      hv hx hg hg0 hgl
    have hQx : Q (f n) < metricScalarAt (G n) (Phi.map n (ray v)) :=
      (one_lt_div (hQ (f n))).mp h4
    have hR : (q.neckRadius (sl (f n)).time ^ 2)⁻¹ <
        metricScalarAt (G n) (Phi.map n (ray v)) := by
      rw [hsl]
      exact (hQnr (f n)).trans_lt hQx
    have hpos : 0 < metricScalarAt (G n) (Phi.map n (ray v)) / Q (f n) := by linarith
    have hnear : riemannianEDistOf (scaleMetric (Q (f n)) (hQ (f n)) (G n)) (Phi.map n (ray v))
        (γ n v) < ENNReal.ofReal (1 / Real.sqrt (metricScalarAt
          (scaleMetric (Q (f n)) (hQ (f n)) (G n)) (Phi.map n (ray v)))) := by
      rw [hnorm]
      refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
      apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hpos)
      exact Real.sqrt_le_sqrt h5.le
    have hTs : T ≤ (sl (f n)).time := by
      rw [hsl]
      exact hTn
    obtain ⟨hZ, hh, htr⟩ := hbr (f n)
    have key := hT (sl (f n)) hTs _ hZ _ hh (Q (f n)) (hQ (f n)) (Phi.map n (ray v)) (γ n)
      (ell n) v hv0 hvell hR (hmin n) hnear h1 h2 h3
    exact htr (cast (congrArg DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.Carrier hZ.symm) (Phi.map n (ray v)))
      (Phi.map n (ray v)) (cast_heq _ _) _ _ _ (fun xt hxt => key xt (hxt.trans (cast_heq _ _)))
  exact htimes'.eventually hev

theorem hPlN'_of_PlSeg
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hPlSeg :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              (∀ i, r' i < q.neckRadius (t' i)) ∧
              (∃ sl : ℕ → RegularSlice F.observation, (∀ i, (sl i).time = (t' i : ℝ)) ∧
                ∀ i, SliceTowerTraceAt F (sl i) (idx' i) (t' i)) ∧
              ∃ (ell : ℕ → ℝ) (γ : ∀ n, ℝ →
                  ((F.tower.history (idx' (f n))).toHistory.stageAt (t' (f n))).Carrier),
                Tendsto ell atTop (𝓝 rho) ∧
                (∀ n, ∀ v ∈ Icc (0 : ℝ) (ell n), ∀ w ∈ Icc (0 : ℝ) (ell n),
                  riemannianEDistOf (scaleMetric (Q (f n)) (hQ (f n))
                    ((F.tower.history (idx' (f n))).toHistory.stageMetric
                      ((F.tower.history (idx' (f n))).toHistory.activeStage (t' (f n)))
                      (t' (f n)))) (γ n v) (γ n w) = ENNReal.ofReal |v - w|) ∧
                (∀ v : Ico (0 : ℝ) rho, ∀ᶠ n in atTop, γ n v ∈ Phi.target n) ∧
                (∀ v : Ico (0 : ℝ) rho, Tendsto (fun n => (Phi.partialDiffeomorph n).symm (γ n v))
                  atTop (𝓝 (ray v))) ∧
                Tendsto (fun n => metricScalarAt
                  ((F.tower.history (idx' (f n))).toHistory.stageMetric
                    ((F.tower.history (idx' (f n))).toHistory.activeStage (t' (f n))) (t' (f n)))
                  (γ n (ell n)) / Q (f n)) atTop atTop) :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              ∀ times : ℕ → Ico (0 : ℝ) rho, Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho) →
                ∀ᶠ m in atTop, ∀ᶠ i in atTop,
                  (F.tower.history (idx' (f i))).toHistory.isTracedRegion (t' (f i))
                    (Phi.map i (ray (times m)))
                    (1 / (2 * Real.sqrt (metricScalarAt
                      ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))))
                    (metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))⁻¹
                    (1200 * metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m)))) := by
  obtain ⟨ε₀, hε₀, h⟩ := hPlSeg
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hcore hε hC1 hC2 A hA idx H t s hs
    p x r htime hsmall hvol hx htlim hblowx hnr hrnr hrt
  obtain ⟨rho, hrho, Pl, ray, hten, A', hA', Hbase, hHbase, hfit, idx', t', p', anchor, r', hr',
    ht', htime', hsmall', hvol', hanchor', Q, hQ, hQdef, f, hf, Phi, M, hcan, hnr', hsl,
    ell, γ, hell, hmin, hstay, hconv, hhigh⟩ := h S F q hTower hdiag hacc hrad hord hcore hε hC1
    hC2 A hA idx t s hs p x r htime hsmall hvol hx htlim hblowx hnr hrnr hrt
  obtain ⟨sl, hsl, hbr⟩ := hsl
  have hQnr (i : ℕ) : (q.neckRadius (t' i) ^ 2)⁻¹ ≤ Q i := by
    rw [hQdef i]
    have hr0 := hr' i
    have hnr0 : 0 < q.neckRadius (t' i) := hr0.trans (hnr' i)
    have hsq : r' i ^ 2 ≤ q.neckRadius (t' i) ^ 2 := by
      rw [sq, sq]
      exact mul_le_mul (hnr' i).le (hnr' i).le hr0.le hnr0.le
    have h1 : (q.neckRadius (t' i) ^ 2)⁻¹ ≤ (r' i ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hr0 2) hsq
    have h2 : (r' i ^ 2)⁻¹ ≤ Hbase * (r' i ^ 2)⁻¹ :=
      le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg _))
        ((by norm_num : (1 : ℝ) ≤ 4).trans hHbase)
    exact h1.trans h2
  refine ⟨rho, hrho, Pl, ray, hten, A', hA', Hbase, hHbase, hfit, idx', t', p', anchor, r', hr',
    ht', htime', hsmall', hvol', hanchor', Q, hQ, hQdef, f, hf, Phi, M, hcan, ?_⟩
  exact rayNeck_of_segment S F hTower q (fun t ht => (hdiag t ht).2) hC1 hC2 idx' t' anchor
    ht' Q hQ hQnr sl hsl hbr f hf Pl Phi M hcan hrho ray hten.2.2.2.2.2.2.2.2.1 ell γ hell hmin
    hstay hconv hhigh

theorem native_hnzero_of_PlSeg
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hPlSeg :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              (∀ i, r' i < q.neckRadius (t' i)) ∧
              (∃ sl : ℕ → RegularSlice F.observation, (∀ i, (sl i).time = (t' i : ℝ)) ∧
                ∀ i, SliceTowerTraceAt F (sl i) (idx' i) (t' i)) ∧
              ∃ (ell : ℕ → ℝ) (γ : ∀ n, ℝ →
                  ((F.tower.history (idx' (f n))).toHistory.stageAt (t' (f n))).Carrier),
                Tendsto ell atTop (𝓝 rho) ∧
                (∀ n, ∀ v ∈ Icc (0 : ℝ) (ell n), ∀ w ∈ Icc (0 : ℝ) (ell n),
                  riemannianEDistOf (scaleMetric (Q (f n)) (hQ (f n))
                    ((F.tower.history (idx' (f n))).toHistory.stageMetric
                      ((F.tower.history (idx' (f n))).toHistory.activeStage (t' (f n)))
                      (t' (f n)))) (γ n v) (γ n w) = ENNReal.ofReal |v - w|) ∧
                (∀ v : Ico (0 : ℝ) rho, ∀ᶠ n in atTop, γ n v ∈ Phi.target n) ∧
                (∀ v : Ico (0 : ℝ) rho, Tendsto (fun n => (Phi.partialDiffeomorph n).symm (γ n v))
                  atTop (𝓝 (ray v))) ∧
                Tendsto (fun n => metricScalarAt
                  ((F.tower.history (idx' (f n))).toHistory.stageMetric
                    ((F.tower.history (idx' (f n))).toHistory.activeStage (t' (f n))) (t' (f n)))
                  (γ n (ell n)) / Q (f n)) atTop atTop) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
        ε ≤ coneAccuracy →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
      ∀ A : ℝ, 0 < A →
      ∀ idx : ℕ → ℕ,
      let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
      ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
        (∀ i, (s i).time = (t i : ℝ)) →
      ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
        (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
        (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
        (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
        (∀ i, x i ∈ riemannianBallOf
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
        Tendsto (fun i => (t i : ℝ)) atTop atTop →
        Tendsto (fun i => metricScalarAt
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
        (∀ i, r i < q.neckRadius (t i)) →
        Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
        Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
      False :=
  native_hnzero_of_PlData P g (hPlN'_of_PlSeg P g hPlSeg)

end DifferentialGeometry.RicciFlow.LongTime

end
end

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

theorem rayNeck_of_segment_slices
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γf : ClosedBirthConstants} {C1 C2 : ℝ}
    (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.neckRadius t = (chainDiagonal S).neckRadius t)
    (hC1 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1) (hC2 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2)
    (idx : ℕ → ℕ) (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).toHistory.horizon)
    (anchor : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
    (htlim : Tendsto (fun i => (t i : ℝ)) atTop atTop)
    (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (hQnr : ∀ i, (q.neckRadius (t i) ^ 2)⁻¹ ≤ Q i)
    (sl : ℕ → RegularSlice F.observation) (hsl : ∀ i, (sl i).time = (t i : ℝ))
    (f : ℕ → ℕ) (hf : StrictMono f) (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (Phi : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier
            basepoint := anchor i
            metric := scaleMetric (Q i) (hQ i)
              ((F.tower.history (idx i)).toHistory.stageMetric
                ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData Phi)
    (hcanonical : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n)
    {rho : ℝ} (hrho : 0 < rho) (ray : Ico (0 : ℝ) rho → Pl.M)
    (hblow : Tendsto (fun v => metricScalarAt Pl.metric (ray v))
      (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop)
    (ell : ℕ → ℝ)
    (γ : ∀ n, ℝ → ((F.tower.history (idx (f n))).toHistory.stageAt (t (f n))).Carrier)
    (hell : Tendsto ell atTop (𝓝 rho))
    (hmin : ∀ n, ∀ v ∈ Icc (0 : ℝ) (ell n), ∀ w ∈ Icc (0 : ℝ) (ell n),
      riemannianEDistOf (scaleMetric (Q (f n)) (hQ (f n))
        ((F.tower.history (idx (f n))).toHistory.stageMetric
          ((F.tower.history (idx (f n))).toHistory.activeStage (t (f n))) (t (f n))))
        (γ n v) (γ n w) = ENNReal.ofReal |v - w|)
    (hstay : ∀ v : Ico (0 : ℝ) rho, ∀ᶠ n in atTop, γ n v ∈ Phi.target n)
    (hconv : ∀ v : Ico (0 : ℝ) rho,
      Tendsto (fun n => (Phi.partialDiffeomorph n).symm (γ n v)) atTop (𝓝 (ray v)))
    (hhigh : Tendsto (fun n => metricScalarAt
      ((F.tower.history (idx (f n))).toHistory.stageMetric
        ((F.tower.history (idx (f n))).toHistory.activeStage (t (f n))) (t (f n)))
      (γ n (ell n)) / Q (f n)) atTop atTop) :
    ∀ times : ℕ → Ico (0 : ℝ) rho, Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho) →
      ∀ᶠ m in atTop, ∀ᶠ i in atTop,
        (F.tower.history (idx (f i))).toHistory.isTracedRegion (t (f i))
          (Phi.map i (ray (times m)))
          (1 / (2 * Real.sqrt (metricScalarAt
            ((F.tower.history (idx (f i))).toHistory.stageMetric
              ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
            (Phi.map i (ray (times m))))))
          (metricScalarAt ((F.tower.history (idx (f i))).toHistory.stageMetric
              ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
            (Phi.map i (ray (times m))))⁻¹
          (1200 * metricScalarAt ((F.tower.history (idx (f i))).toHistory.stageMetric
              ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
            (Phi.map i (ray (times m)))) :=
  rayNeck_of_segment S F hTower q hdiag hC1 hC2 idx t anchor htlim Q hQ hQnr sl hsl
    (sliceTowerTraceAt_seq F idx t sl hsl) f hf Pl Phi M hcanonical hrho ray hblow ell γ hell
    hmin hstay hconv hhigh

theorem hneckRaySeg (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₁ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
        ∀ A : ℝ, 0 < A → ∀ Hbase : ℝ, 4 ≤ Hbase → ∀ rho : ℝ, 0 < rho →
          rho + 2 ≤ A * Real.sqrt Hbase + 3 →
        ∀ (idx : ℕ → ℕ)
          (t : ∀ i, Icc (0 : ℝ) (F.tower.history (idx i)).toHistory.horizon)
          (s : ℕ → RegularSlice F.observation)
          (p anchor : ∀ i, ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier)
          (r : ℕ → ℝ), (∀ i, (s i).time = (t i : ℝ)) → (∀ i, 0 < r i) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (F.tower.history (idx i)).toHistory (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx i)).toHistory.stageMetric
              ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, r i < q.neckRadius (t i)) →
          (∀ i, riemannianEDistOf ((F.tower.history (idx i)).toHistory.stageMetric
              ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) (p i) (anchor i) ≤
            ENNReal.ofReal (A * r i)) →
        ∀ (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i), (∀ i, Q i = Hbase * (r i ^ 2)⁻¹) →
        ∀ (f : ℕ → ℕ), StrictMono f →
        ∀ (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (Phi : Convergence.PointedRiemannianConvergenceMaps
            ({ obj := fun i =>
                { M := ((F.tower.history (idx i)).toHistory.stageAt (t i)).Carrier
                  basepoint := anchor i
                  metric := scaleMetric (Q i) (hQ i)
                    ((F.tower.history (idx i)).toHistory.stageMetric
                      ((F.tower.history (idx i)).toHistory.activeStage (t i)) (t i)) } } :
              PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
          (M : Convergence.MetricConvergenceData Phi),
          (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) →
          (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) →
        let _ : EMetricSpace Pl.M := Pl.emetricSpace
        ∀ ray : C(Ico (0 : ℝ) rho, Pl.M), Isometry ray →
          Tendsto (fun v => metricScalarAt Pl.metric (ray v))
            (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop →
        ∀ (ell : ℕ → ℝ) (γ : ∀ n, ℝ →
            ((F.tower.history (idx (f n))).toHistory.stageAt (t (f n))).Carrier),
          Tendsto ell atTop (𝓝 rho) →
          (∀ n, ∀ v ∈ Icc (0 : ℝ) (ell n), ∀ w ∈ Icc (0 : ℝ) (ell n),
            riemannianEDistOf (scaleMetric (Q (f n)) (hQ (f n))
              ((F.tower.history (idx (f n))).toHistory.stageMetric
                ((F.tower.history (idx (f n))).toHistory.activeStage (t (f n))) (t (f n))))
              (γ n v) (γ n w) = ENNReal.ofReal |v - w|) →
          (∀ v : Ico (0 : ℝ) rho, ∀ᶠ n in atTop, γ n v ∈ Phi.target n) →
          (∀ v : Ico (0 : ℝ) rho, Tendsto (fun n => (Phi.partialDiffeomorph n).symm (γ n v))
            atTop (𝓝 (ray v))) →
          Tendsto (fun n => metricScalarAt
            ((F.tower.history (idx (f n))).toHistory.stageMetric
              ((F.tower.history (idx (f n))).toHistory.activeStage (t (f n))) (t (f n)))
            (γ n (ell n)) / Q (f n)) atTop atTop →
        ∀ times : ℕ → Ico (0 : ℝ) rho, Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho) →
          ∀ᶠ m in atTop, ∀ᶠ i in atTop,
            (F.tower.history (idx (f i))).toHistory.isTracedRegion (t (f i))
              (Phi.map i (ray (times m)))
              (1 / (2 * Real.sqrt (metricScalarAt
                ((F.tower.history (idx (f i))).toHistory.stageMetric
                  ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
                (Phi.map i (ray (times m))))))
              (metricScalarAt ((F.tower.history (idx (f i))).toHistory.stageMetric
                  ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
                (Phi.map i (ray (times m))))⁻¹
              (1200 * metricScalarAt ((F.tower.history (idx (f i))).toHistory.stageMetric
                  ((F.tower.history (idx (f i))).toHistory.activeStage (t (f i))) (t (f i)))
                (Phi.map i (ray (times m)))) := by
  refine ⟨1, one_pos, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag _hacc _hrad _hord _hcore A _hA Hbase hHbase rho
    hrho _hfit idx t s p anchor r hs hr htlim _htime _hsmall _hvol hrnr _hanchor Q hQ hQdef f hf
    Pl Phi M hcan _hrad' _em ray _hiso hblow ell γ hell hmin hstay hconv hhigh
  have hQnr (i : ℕ) : (q.neckRadius (t i) ^ 2)⁻¹ ≤ Q i := by
    rw [hQdef i]
    have hr0 := hr i
    have hlt : r i ^ 2 < q.neckRadius (t i) ^ 2 := by
      have := hrnr i
      nlinarith
    have h1 : (q.neckRadius (t i) ^ 2)⁻¹ ≤ (r i ^ 2)⁻¹ := inv_anti₀ (by positivity) hlt.le
    have h2 : (r i ^ 2)⁻¹ ≤ Hbase * (r i ^ 2)⁻¹ :=
      le_mul_of_one_le_left (by positivity) (by linarith)
    exact h1.trans h2
  exact rayNeck_of_segment_slices S F hTower q (fun t ht => (hdiag t ht).2)
    (le_refl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf)) (le_refl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf)) idx t anchor htlim Q hQ hQnr
    s hs f hf Pl Phi M hcan hrho ray hblow ell γ hell hmin hstay hconv hhigh

theorem hPlN'_of_PlSegSlices
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hPlSeg :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              (∀ i, r' i < q.neckRadius (t' i)) ∧
              (∃ sl : ℕ → RegularSlice F.observation, ∀ i, (sl i).time = (t' i : ℝ)) ∧
              ∃ (ell : ℕ → ℝ) (γ : ∀ n, ℝ →
                  ((F.tower.history (idx' (f n))).toHistory.stageAt (t' (f n))).Carrier),
                Tendsto ell atTop (𝓝 rho) ∧
                (∀ n, ∀ v ∈ Icc (0 : ℝ) (ell n), ∀ w ∈ Icc (0 : ℝ) (ell n),
                  riemannianEDistOf (scaleMetric (Q (f n)) (hQ (f n))
                    ((F.tower.history (idx' (f n))).toHistory.stageMetric
                      ((F.tower.history (idx' (f n))).toHistory.activeStage (t' (f n)))
                      (t' (f n)))) (γ n v) (γ n w) = ENNReal.ofReal |v - w|) ∧
                (∀ v : Ico (0 : ℝ) rho, ∀ᶠ n in atTop, γ n v ∈ Phi.target n) ∧
                (∀ v : Ico (0 : ℝ) rho, Tendsto (fun n => (Phi.partialDiffeomorph n).symm (γ n v))
                  atTop (𝓝 (ray v))) ∧
                Tendsto (fun n => metricScalarAt
                  ((F.tower.history (idx' (f n))).toHistory.stageMetric
                    ((F.tower.history (idx' (f n))).toHistory.activeStage (t' (f n))) (t' (f n)))
                  (γ n (ell n)) / Q (f n)) atTop atTop) :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              ∀ times : ℕ → Ico (0 : ℝ) rho, Tendsto (fun n => (times n : ℝ)) atTop (𝓝 rho) →
                ∀ᶠ m in atTop, ∀ᶠ i in atTop,
                  (F.tower.history (idx' (f i))).toHistory.isTracedRegion (t' (f i))
                    (Phi.map i (ray (times m)))
                    (1 / (2 * Real.sqrt (metricScalarAt
                      ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))))
                    (metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m))))⁻¹
                    (1200 * metricScalarAt ((F.tower.history (idx' (f i))).toHistory.stageMetric
                        ((F.tower.history (idx' (f i))).toHistory.activeStage (t' (f i)))
                        (t' (f i))) (Phi.map i (ray (times m)))) := by
  apply hPlN'_of_PlSeg P g
  obtain ⟨ε₀, hε₀, h⟩ := hPlSeg
  refine ⟨ε₀, hε₀, ?_⟩
  intro pBase Γf ε C1 C2 Ctime S F q hTower hdiag hacc hrad hord hcore hε hC1 hC2 A hA idx H t s hs
    p x r htime hsmall hvol hx htlim hblowx hnr hrnr hrt
  rcases h S F q hTower hdiag hacc hrad hord hcore hε hC1 hC2 A hA idx t s hs p x r htime
    hsmall hvol hx htlim hblowx hnr hrnr hrt with ⟨rho, hrho, Pl, ray, hten, hdata⟩
  refine ⟨rho, hrho, Pl, ray, hten, ?_⟩
  rcases hdata with ⟨A', hA', Hbase, hHbase, hfit, idx', hdata⟩
  refine ⟨A', hA', Hbase, hHbase, hfit, idx', ?_⟩
  rcases hdata with ⟨t', p', anchor, r', hr', ht', htime', hsmall', hvol', hanchor', hdata⟩
  refine ⟨t', p', anchor, r', hr', ht', htime', hsmall', hvol', hanchor', ?_⟩
  rcases hdata with ⟨Q, hQ, hQdef, f, hf, Phi, M, hcan, hnr', hsl, hseg⟩
  refine ⟨Q, hQ, hQdef, f, hf, Phi, M, hcan, hnr', ?_, hseg⟩
  rcases hsl with ⟨sl, hsl⟩
  exact ⟨sl, hsl, sliceTowerTraceAt_seq F idx' t' sl hsl⟩

theorem native_hnzero_of_PlSegSlices
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hPlSeg :
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
          {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
          (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
          (q : CutoffParameters), F.tower = S.tower →
          (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
            q.neckRadius t = (chainDiagonal S).neckRadius t) →
          pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
          2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
          ε ≤ coneAccuracy →
          DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
        ∀ A : ℝ, 0 < A →
        ∀ idx : ℕ → ℕ,
        let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
        ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
          (∀ i, (s i).time = (t i : ℝ)) →
        ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
          (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
          (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
          (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
          (∀ i, x i ∈ riemannianBallOf
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
          Tendsto (fun i => (t i : ℝ)) atTop atTop →
          Tendsto (fun i => metricScalarAt
            ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
          (∀ i, r i < q.neckRadius (t i)) →
          Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
          Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
        ∃ (rho : ℝ) (hrho : 0 < rho),
          ∃ Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel,
          let _ : EMetricSpace Pl.M := Pl.emetricSpace
          ∃ ray : C(Ico (0 : ℝ) rho, Pl.M),
            (metricScalarAt Pl.metric Pl.basepoint = 1 ∧
             (∀ z : Pl.M, metricAlgebraicCurvatureTensorAt Pl.metric z ∈
               algebraicCurvatureOperatorNonnegativeCone) ∧
             (∀ y : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint y < ENNReal.ofReal rho) ∧
             (∀ R : ℝ, 0 ≤ R → R < rho →
               IsCompact (riemannianClosedBallOf Pl.metric Pl.basepoint R)) ∧
             Isometry ray ∧ ray ⟨0, le_rfl, hrho⟩ = Pl.basepoint ∧
             Tendsto ray (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho))
               (cocompact Pl.M) ∧
             (∀ y : Pl.M, ¬ Tendsto ray
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) (𝓝 y)) ∧
             Tendsto (fun v => metricScalarAt Pl.metric (ray v))
               (comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho)) atTop ∧
             ∀ᶠ v : Ico (0 : ℝ) rho in
                 comap (Subtype.val : Ico (0 : ℝ) rho → ℝ) (𝓝 rho),
               Nonempty (Geometry.Neck.SpatialNeck Pl.metric (1 / 4000000) (ray v))) ∧
            ∃ (A' : ℝ) (_ : 0 < A') (Hbase : ℝ) (_ : 4 ≤ Hbase)
              (_ : rho + 2 ≤ A' * Real.sqrt Hbase + 3) (idx' : ℕ → ℕ)
              (t' : ∀ i, Icc (0 : ℝ) (F.tower.history (idx' i)).toHistory.horizon)
              (p' anchor : ∀ i, ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier)
              (r' : ℕ → ℝ) (_ : ∀ i, 0 < r' i) (_ : Tendsto (fun i => (t' i : ℝ)) atTop atTop)
              (_ : ∀ i, 2 * r' i ^ 2 < (t' i : ℝ))
              (_ : ∀ i, hasSmallParabolicCurvature (F.tower.history (idx' i)).toHistory (t' i)
                (p' i) (r' i))
              (_ : ∀ i, ENNReal.ofReal (A'⁻¹ * r' i ^ 3) ≤
                DifferentialGeometry.Geometry.Measure.ballVolume ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i) (r' i))
              (_ : ∀ i, riemannianEDistOf ((F.tower.history (idx' i)).toHistory.stageMetric
                  ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) (p' i)
                  (anchor i) ≤ ENNReal.ofReal (A' * r' i))
              (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) (_ : ∀ i, Q i = Hbase * (r' i ^ 2)⁻¹)
              (f : ℕ → ℕ) (_ : StrictMono f)
              (Phi : Convergence.PointedRiemannianConvergenceMaps
                ({ obj := fun i =>
                    { M := ((F.tower.history (idx' i)).toHistory.stageAt (t' i)).Carrier
                      basepoint := anchor i
                      metric := scaleMetric (Q i) (hQ i)
                        ((F.tower.history (idx' i)).toHistory.stageMetric
                          ((F.tower.history (idx' i)).toHistory.activeStage (t' i)) (t' i)) } } :
                  PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
              (M : Convergence.MetricConvergenceData Phi),
              (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n) ∧
              (∀ i, r' i < q.neckRadius (t' i)) ∧
              (∃ sl : ℕ → RegularSlice F.observation, ∀ i, (sl i).time = (t' i : ℝ)) ∧
              ∃ (ell : ℕ → ℝ) (γ : ∀ n, ℝ →
                  ((F.tower.history (idx' (f n))).toHistory.stageAt (t' (f n))).Carrier),
                Tendsto ell atTop (𝓝 rho) ∧
                (∀ n, ∀ v ∈ Icc (0 : ℝ) (ell n), ∀ w ∈ Icc (0 : ℝ) (ell n),
                  riemannianEDistOf (scaleMetric (Q (f n)) (hQ (f n))
                    ((F.tower.history (idx' (f n))).toHistory.stageMetric
                      ((F.tower.history (idx' (f n))).toHistory.activeStage (t' (f n)))
                      (t' (f n)))) (γ n v) (γ n w) = ENNReal.ofReal |v - w|) ∧
                (∀ v : Ico (0 : ℝ) rho, ∀ᶠ n in atTop, γ n v ∈ Phi.target n) ∧
                (∀ v : Ico (0 : ℝ) rho, Tendsto (fun n => (Phi.partialDiffeomorph n).symm (γ n v))
                  atTop (𝓝 (ray v))) ∧
                Tendsto (fun n => metricScalarAt
                  ((F.tower.history (idx' (f n))).toHistory.stageMetric
                    ((F.tower.history (idx' (f n))).toHistory.activeStage (t' (f n))) (t' (f n)))
                  (γ n (ell n)) / Q (f n)) atTop atTop) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {pBase : CutoffParameters} {Γf : ClosedBirthConstants}
        {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
        (S : History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
        (q : CutoffParameters), F.tower = S.tower →
        (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
          q.neckRadius t = (chainDiagonal S).neckRadius t) →
        pBase.modelAccuracy ≤ ε₀ → capWindowRadius + 1 ≤ pBase.modelRadius →
        2 ≤ pBase.modelOrder → CanonicalLateTimeCore F ε C1 C2 Ctime →
        ε ≤ coneAccuracy →
        DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
      ∀ A : ℝ, 0 < A →
      ∀ idx : ℕ → ℕ,
      let H : ℕ → EventData.ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
      ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → RegularSlice F.observation),
        (∀ i, (s i).time = (t i : ℝ)) →
      ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
        (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
        (∀ i, hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
        (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
        (∀ i, x i ∈ riemannianBallOf
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
        Tendsto (fun i => (t i : ℝ)) atTop atTop →
        Tendsto (fun i => metricScalarAt
          ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
        (∀ i, r i < q.neckRadius (t i)) →
        Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
        Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
      False :=
  native_hnzero_of_PlData P g (hPlN'_of_PlSegSlices P g hPlSeg)

end DifferentialGeometry.RicciFlow.LongTime

end
