module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaScalarWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.TracedTerminalCompactnessWindow
public import DifferentialGeometry.Topology.Compactness.GuardWindow
public import DifferentialGeometry.Analysis.Asymptotics.Thresholds
import all DifferentialGeometry.Geometry.Metric.Sphere.Isometry.KillingHopf

@[expose] public section

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

attribute [local instance] DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.topology DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.charts
  DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.smooth DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.hausdorff DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.compact

private local instance opensTopology {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : TopologicalSpace ↥U := inferInstance

private local instance opensCharted {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ↥U := inferInstance

private local instance opensManifold {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ↥U := inferInstance

private local instance opensLocallyCompact {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (U : TopologicalSpace.Opens P.Carrier) : LocallyCompactSpace ↥U :=
  ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace U

private local instance manifoldOne_of_infty {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 M :=
  IsManifold.of_le (n := ∞) (by decide)

def ScalarBackwardTimeGuard {M : Type*} (Rt : M → ℝ) (q Ct t v : ℝ) (z : M) : Prop :=
  2 * Ct * max (Rt z) q * (t - v) ≤ 1

theorem scalarBackwardTimeGuard_self {M : Type*} (Rt : M → ℝ) (q Ct t : ℝ) (z : M) :
    ScalarBackwardTimeGuard Rt q Ct t t z := by
  unfold ScalarBackwardTimeGuard
  simp

theorem ScalarBackwardTimeGuard.mono {M : Type*} {Rt : M → ℝ} {q Ct t v v' : ℝ} {z : M}
    (hCt : 0 ≤ Ct) (hq : 0 ≤ q) (h : ScalarBackwardTimeGuard Rt q Ct t v z) (hv : v ≤ v') :
    ScalarBackwardTimeGuard Rt q Ct t v' z := by
  unfold ScalarBackwardTimeGuard at *
  have hm : 0 ≤ max (Rt z) q := le_trans hq (le_max_right _ _)
  have h0 : 0 ≤ 2 * Ct * max (Rt z) q := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_left hv t) h0]

def GuardedShortTimeScalarBound (θ : ℝ) : Prop :=
  ∀ {ε : ℝ}, ε ≤ RicciFlow.Surgery.Topology.coneAccuracy → ∀ (κ C1 C2 : ℝ), 0 < κ → ∀ (Ctime Cgrad : ℝ≥0) {phi : ℝ → ℝ},
    DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi → ∀ (A : ℝ), 0 < A → ∀ Cq : ℝ,
    ∃ Q Λ Dcap Rrad ζ₀ Rad : ℝ, 1 ≤ Q ∧ 1 ≤ Λ ∧ Neck.transitionEnd < Dcap ∧
    Dcap ≤ Rrad ∧ 0 < ζ₀ ∧
    ∀ (H : RicciFlow.Surgery.Topology.RetainedCoreHistory.{u})
      (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount))
      {t : ℝ} (_ : H.time (Fin.last H.eventCount) < t) (_ : t < s)
        (y : (H.stage (Fin.last H.eventCount)).Carrier) (q ρ : ℝ),
      0 < q → q ≤ Cq * G.flow.scalar t y → Λ ≤ G.flow.scalar t y →
      Λ ≤ G.flow.scalar t y * t →
      ∀ {p : RicciFlow.Surgery.Topology.CutoffParameters} (T₀ : ℝ), T₀ ≤ t - θ / G.flow.scalar t y →
      ∀ (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
        RicciFlow.Surgery.Topology.GeometricCutoffRecord H.toHistory i p),
      (∀ i hT b, ((records i hT).static b).hasCanonicalWindow) →
      Rrad ≤ p.modelRadius → 2 ≤ p.modelOrder → p.modelAccuracy ≤ ζ₀ →
      ∀ (U : Set (H.stage (Fin.last H.eventCount)).Carrier),
      (∀ w ∈ riemannianBallOf (G.flow.metric t) y (Rad / Real.sqrt (G.flow.scalar t y)),
        w ∈ U) →
      (∀ x ∈ U, q < G.flow.scalar t x →
        ∃ W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (G.flow.metric t) ε C1 C2 x,
          W.capTubeHasNeckChart ε) →
      (∀ j : Fin H.eventCount,
        ∀ (first : Fin (H.eventCount + 1)) (hf : first ≤ j.castSucc),
        ∀ z ∈ U, ∀ B : RicciFlow.Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
          (Fin.le_last first) z,
        ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ), t - θ / G.flow.scalar t y ≤ v →
        q < (H.toHistory.event j).incoming.flow.scalar v
          (B.point j.castSucc hf (Fin.le_last _)) →
        ScalarBackwardTimeGuard (G.flow.scalar t) q Ctime t v z →
        |derivWithin (fun w => (H.toHistory.event j).incoming.flow.scalar w
          (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar v
            (B.point j.castSucc hf (Fin.le_last _)) ^ 2) →
      (∀ x ∈ U, ∀ v ∈ Ioo (H.time (Fin.last H.eventCount)) t, t - θ / G.flow.scalar t y ≤ v →
        q < G.flow.scalar v x → ScalarBackwardTimeGuard (G.flow.scalar t) q Ctime t v x →
        |derivWithin (fun w => G.flow.scalar w x) (Iic v) v| ≤ Ctime * G.flow.scalar v x ^ 2) →
      (∀ x ∈ U, ∀ v ∈ Ioo (H.time (Fin.last H.eventCount)) t, t - θ / G.flow.scalar t y ≤ v →
        q < G.flow.scalar v x → ScalarBackwardTimeGuard (G.flow.scalar t) q Ctime t v x →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
          |RicciFlow.Evolution.Curvature.scalarDifferential G.flow v x w| ≤
            Cgrad * G.flow.scalar v x * Real.sqrt (G.flow.scalar v x) *
              Real.sqrt ((G.flow.metric v).inner x w w)) →
      (∀ j : Fin H.eventCount, RicciFlow.Perelman.PhiAlmostNonnegative (H.toHistory.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici (t - θ / G.flow.scalar t y)) phi) →
      RicciFlow.Perelman.PhiAlmostNonnegative G.flow
        (Ico (H.time (Fin.last H.eventCount)) s ∩ Ici (t - θ / G.flow.scalar t y)) phi →
      (∀ (T : ℝ) (hT : H.time (Fin.last H.eventCount) < T) (hTs : T < s), T ≤ t →
        t - θ / G.flow.scalar t y ≤ T →
        let B := H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG
        let tm : Icc (0 : ℝ) B.horizon := ⟨T, H.horizon_nonneg.trans (hend ▸ hT.le), le_rfl⟩
        ∀ z ∈ U, ScalarBackwardTimeGuard (G.flow.scalar t) q Ctime t T z →
        ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
        ∀ (b : ℝ), 0 < b → b ≤ ρ →
          B.toHistory.isParabolicallyRmControlledBall tm yy b →
            ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
                (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
                  yy b)) →
      Λ ≤ ρ * Real.sqrt (G.flow.scalar t y) →
      (¬ ∃ (j : Fin H.eventCount) (hT : T₀ ≤ H.time j.succ) (hl : j.succ ≤ Fin.last H.eventCount)
        (B : RicciFlow.Surgery.Topology.BackwardPointTrace H.toHistory j.succ (Fin.last H.eventCount) hl y)
        (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow p.modelRadius),
        B.point j.succ le_rfl hl = ((records j hT).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
          t - H.time j.succ ≤ θ * (((records j hT).static b).neck.scale)⁻¹) →
      ∀ z ∈ riemannianBallOf (G.flow.metric t) y (A / Real.sqrt (G.flow.scalar t y)),
        G.flow.scalar t z ≤ Q * G.flow.scalar t y

theorem shortTimeScalarBound_of_guarded {θ : ℝ} (h : GuardedShortTimeScalarBound.{u} θ) :
    RicciFlow.LongTime.ShortTimeScalarBound.{u} θ := by
  intro ε hε κ C1 C2 hκ Ctime Cgrad phi hphi A hA Cq
  obtain ⟨Q, Λ, Dcap, Rrad, ζ₀, Rad, hrest⟩ :=
    h hε κ C1 C2 hκ Ctime Cgrad hphi A hA Cq
  obtain ⟨hQ, hΛ, hD, hDR, hζ, hmain⟩ := hrest
  refine ⟨Q, Λ, Dcap, Rrad, ζ₀, Rad, hQ, hΛ, hD, hDR, hζ, ?_⟩
  intro H hend s G hG t h1 h2 y q ρ hq hqy hΛy hΛt p T₀ hT₀ records hcan hR hord hζ' U hU hW
    hslabs hder hgrad hpinch hpinchG hnc hρ hnot
  refine hmain H hend G hG h1 h2 y q ρ hq hqy hΛy hΛt T₀ hT₀ records hcan hR hord hζ' U hU hW
    (fun j first hf z hz B v hv hav hqv _ => hslabs j first hf z hz B v hv hav hqv)
    (fun x hx v hv hav hqv _ => hder x hx v hv hav hqv)
    (fun x hx v hv hav hqv _ => hgrad x hx v hv hav hqv) hpinch hpinchG ?_ hρ hnot
  intro T hT hTs hTt haT _ _ z hz _
  exact hnc T hT hTs hTt haT z hz

def GuardedRebaseLeaf : Prop :=
  ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {a T : ℝ} (A : P.ClosedSlab a T) (Cgrad Ct : ℝ≥0) {q : ℝ} (_ : 0 < q)
    (U : Set P.Carrier) (c : ℝ) (_ : c < T)
    (_ : ∀ y ∈ U, ∀ t ∈ Ioo a T, c ≤ t → q < A.flow.scalar t y →
      ScalarBackwardTimeGuard (A.flow.scalar T) q Ct T t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |RicciFlow.Evolution.Curvature.scalarDifferential (A.restrictIncoming le_rfl A.lt le_rfl).flow t y v| ≤
          Cgrad * A.flow.scalar t y * Real.sqrt (A.flow.scalar t y) *
            Real.sqrt ((A.flow.metric t).inner y v v))
    (y z : P.Carrier) {r : ℝ}
    (_ : riemannianEDistOf (A.flow.metric T) y z < ENNReal.ofReal r)
    (_ : max q (A.flow.scalar T y) ≤ A.flow.scalar T z)
    (_ : ∀ w, riemannianEDistOf (A.flow.metric T) y w < ENNReal.ofReal r →
      riemannianBallOf (A.flow.metric T) w
        (2 * (2 * (localPropagationRadius Cgrad /
          Real.sqrt (2 * max q (A.flow.scalar T y))))) ⊆ U),
    ∃ (x : P.Carrier) (Nc : ℕ) (pc : ℕ → P.Carrier),
      A.flow.scalar T x = max q (A.flow.scalar T y) ∧
      riemannianEDistOf (A.flow.metric T) y x < ENNReal.ofReal r ∧
      pc 0 = y ∧ pc Nc = x ∧
      (∀ k < Nc, pc (k + 1) ∈ riemannianBallOf (A.flow.metric T) (pc k)
        (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y))))) ∧
      (∀ k < Nc, ∀ w ∈ riemannianBallOf (A.flow.metric T) (pc k)
        (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y)))),
        A.flow.scalar T w ≤ 6 * max q (A.flow.scalar T y)) ∧
      (Nc : ℝ) *
          (localPropagationRadius Cgrad / (2 * Real.sqrt (2 * max q (A.flow.scalar T y)))) ≤
        2 * r + 2 * (localPropagationRadius Cgrad /
          (2 * Real.sqrt (2 * max q (A.flow.scalar T y))))

def GuardedChainTracesLeaf : Prop :=
  ∀
    (H : RicciFlow.Surgery.Topology.RetainedCoreHistory.{u}) (_ : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (_ : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {t : ℝ} (ht : H.time (Fin.last H.eventCount) < t) (hts : t < s)
    {p : RicciFlow.Surgery.Topology.CutoffParameters}
    {T₀ : ℝ} (records : ∀ i : Fin H.eventCount, T₀ ≤ H.time i.succ →
      RicciFlow.Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (_ : ∀ i hi b, ((records i hi).static b).hasCanonicalWindow)
    (_ : ∀ i hi b z, ((records i hi).static b).neck.scale / 2 ≤
      metricScalarAt ((records i hi).static b).witness.metric
        (((records i hi).static b).witness.cap z))
    (_ : p.modelAccuracy ≤ 1 / 2)
    {Ctime : ℝ≥0} {qcan Dcap Dstar θ : ℝ} {phi : ℝ → ℝ}
    (_ : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (a : ℝ) (_ : T₀ ≤ a)
    (_ : ∀ j : Fin H.eventCount, RicciFlow.Perelman.PhiAlmostNonnegative
      (H.toHistory.event j).incoming.flow (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici a) phi)
    (_ : RicciFlow.Perelman.PhiAlmostNonnegative G.flow
      (Ico (H.time (Fin.last H.eventCount)) s ∩ Ici a) phi)
    (U : Set (H.stage (Fin.last H.eventCount)).Carrier)
    (_ : ∀ j : Fin H.eventCount,
      ∀ (first : Fin (H.eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U, ∀ B : RicciFlow.Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
        (Fin.le_last first) z,
      ∀ v ∈ Ioo (H.time j.castSucc) (H.time j.succ), a ≤ v →
      qcan < (H.toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _)) →
      ScalarBackwardTimeGuard (G.flow.scalar t) qcan Ctime t v z →
      |derivWithin (fun w => (H.toHistory.event j).incoming.flow.scalar w
        (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
        Ctime * (H.toHistory.event j).incoming.flow.scalar v
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (_ : ∀ y ∈ U, ∀ v ∈ Ioo (H.time (Fin.last H.eventCount)) t, a ≤ v →
      qcan < G.flow.scalar v y → ScalarBackwardTimeGuard (G.flow.scalar t) qcan Ctime t v y →
      |derivWithin (fun w => G.flow.scalar w y) (Iic v) v| ≤ Ctime * G.flow.scalar v y ^ 2)
    (_ : Dcap ≤ Dstar) (_ : Dstar ≤ p.modelRadius)
    (y : (H.stage (Fin.last H.eventCount)).Carrier)
    (_ : ¬ ∃ (j : Fin H.eventCount) (hT : T₀ ≤ H.time j.succ)
      (hl : j.succ ≤ Fin.last H.eventCount)
      (A : RicciFlow.Surgery.Topology.BackwardPointTrace H.toHistory j.succ (Fin.last H.eventCount) hl y)
      (b : (H.toHistory.event j).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point j.succ le_rfl hl = ((records j hT).static b).window x ∧ ‖x.val‖ < Dcap + 1 ∧
        t - H.time j.succ ≤ θ * (((records j hT).static b).neck.scale)⁻¹)
    {Nc : ℕ} (pc : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δc : ℕ → ℝ) (_ : pc 0 = y)
    (_ : ∀ k < Nc, 0 < δc k)
    (_ : ∀ k < Nc, pc (k + 1) ∈
      riemannianBallOf ((G.closedPrefix t ht hts).flow.metric t) (pc k) (δc k))
    (_ : ∀ k < Nc, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.metric t)
      (pc k) (δc k), z ∈ U)
    {Mc lamc : ℝ}
    (_ : ∀ k < Nc, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.metric t)
      (pc k) (δc k), (G.closedPrefix t ht hts).flow.scalar t z ≤ Mc)
    (_ : ∑ k ∈ Finset.range Nc, δc k ≤ lamc),
    ∀ (N : ℕ) (pp : ℕ → (H.stage (Fin.last H.eventCount)).Carrier) (δ : ℕ → ℝ) (M τ : ℝ),
      pp 0 = pc Nc → (∀ k ≤ N, 0 < δ k) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.metric t)
        (pp k) (δ k), z ∈ U) →
      (∀ k < N, pp (k + 1) ∈
        riemannianBallOf ((G.closedPrefix t ht hts).flow.metric t) (pp k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.metric t)
        (pp k) (δ k), (G.closedPrefix t ht hts).flow.scalar t z ≤ M) →
      Mc ≤ M → qcan ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ t → a ≤ t - τ →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * Neck.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) * τ) *
          (lamc + ∑ k ∈ Finset.range (N + 1), δ k) < Dcap →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf ((G.closedPrefix t ht hts).flow.metric t)
        (pp k) (δ k),
        ∃ first : Fin (H.eventCount + 1), H.time first ≤ t - τ ∧
          Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace H.toHistory first (Fin.last H.eventCount)
            (Fin.le_last first) z)

def NormalizedTerminalScalarBound : Prop :=
  ∀
    (H : ℕ → RicciFlow.Surgery.Topology.RetainedCoreHistory.{u}) (time : ℕ → ℝ)
    (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
      ((H i).time (Fin.last (H i).eventCount)) (time i))
    (hinit : ∀ i, (A i).flow.metric ((H i).time (Fin.last (H i).eventCount)) =
      (H i).initialMetric (Fin.last (H i).eventCount))
    (_ : ∀ i, (H i).horizon < time i) (Ctime Cgrad : ℝ≥0) (q : ℕ → ℝ) (_ : ∀ i, 0 < q i)
    (U : ∀ i, Set ((H i).stage (Fin.last (H i).eventCount)).Carrier)
    (a : ℕ → ℝ) (_ : ∀ i, a i < time i)
    (_ : ∀ i, ∀ j : Fin (H i).eventCount,
      ∀ (first : Fin ((H i).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U i, ∀ B : RicciFlow.Surgery.Topology.BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
        (Fin.le_last first) z,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ), a i ≤ t →
      q i < ((H i).toHistory.event j).incoming.flow.scalar t
        (B.point j.castSucc hf (Fin.le_last _)) →
      ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t z →
      |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _))) (Iic t) t| ≤
        Ctime * ((H i).toHistory.event j).incoming.flow.scalar t
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (_ : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (A i).flow.scalar t y →
      ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t y →
      |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤
        Ctime * (A i).flow.scalar t y ^ 2)
    (_ : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (A i).flow.scalar t y →
      ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |RicciFlow.Evolution.Curvature.scalarDifferential
            ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow t y v| ≤
          Cgrad * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
            Real.sqrt (((A i).flow.metric t).inner y v v))
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val)
    (_ : ∀ i, q i ≤ (A i).flow.scalar (time i) (x i).val)
    (_ : ∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop,
      β ≤ (A i).flow.scalar (time i) (x i).val * (time i - a i))
    (Rad : ℝ) (_ : ∀ i, ∀ y ∈ riemannianBallOf
      (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
        ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric)
      (x i) Rad, y.val ∈ U i)
    (_ : Tendsto (fun i => (A i).flow.scalar (time i) (x i).val) atTop atTop)
    {Phi : ℝ → ℝ} (_ : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (_ : ∀ i j, RicciFlow.Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ) ∩ Ici (a i)) Phi)
    (_ : ∀ i, RicciFlow.Perelman.PhiAlmostNonnegative
      ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow
      (Ico ((H i).time (Fin.last (H i).eventCount)) (time i) ∩ Ici (a i)) Phi)
    {κ σ₀ : ℝ} (σ : ℕ → ℝ) (_ : 0 < κ) (_ : 0 < σ₀)
    (_ : ∀ i, σ₀ ≤ σ i * Real.sqrt ((A i).flow.scalar (time i) (x i).val))
    (_ : ∀ i (t : ℝ) (ht : (H i).horizon < t) (hts : t < time i), a i ≤ t →
      let B := (H i).extendHorizon t ht.le
        (((A i).restrictIncoming le_rfl (A i).lt le_rfl).closedPrefix t
          ((H i).time_le_horizon.trans_lt ht) hts) (hinit i)
      let tm : Icc (0 : ℝ) B.horizon := ⟨t, (H i).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ z ∈ U i, ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t z →
      ∀ (y : (B.toHistory.stageAt tm).Carrier), HEq y z →
      ∀ (b : ℝ), 0 < b → b ≤ σ i →
        B.toHistory.isParabolicallyRmControlledBall tm y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
              (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
              (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) y b))
    {eps C1 C2 : ℝ}
    (_ : 13000 * (13000 * eps) ≤
      min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64))
    (_ : ∀ i, ∀ y ∈ U i, q i < (A i).flow.scalar (time i) y →
      ∃ W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((A i).flow.metric (time i)) eps C1 C2 y,
        W.capTubeHasNeckChart eps)
    (_ : Tendsto (fun i => (A i).flow.scalar (time i) (x i).val * time i) atTop atTop)
    {Kc lam θ : ℝ} (_ : 0 ≤ lam) (_ : 0 < θ) (D : ℕ → ℝ) (_ : Tendsto D atTop atTop)
    (_ : ∀ i (N : ℕ) (p : ℕ → ((H i).stage (Fin.last (H i).eventCount)).Carrier)
      (δ : ℕ → ℝ) (M τ : ℝ), p 0 = (x i).val → (∀ k ≤ N, 0 < δ k) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (p k) (δ k), z ∈ U i) →
      (∀ k < N, p (k + 1) ∈ riemannianBallOf ((A i).flow.metric (time i)) (p k) (δ k)) →
      (∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (p k) (δ k),
        (A i).flow.scalar (time i) z ≤ M) →
      Kc * (A i).flow.scalar (time i) (x i).val ≤ M → 1 ≤ M → 0 ≤ τ → τ ≤ time i →
      (Ctime : ℝ) * M * τ ≤ 1 / 2 → 4 * M * τ ≤ θ →
      2 * Neck.transitionEnd + Real.sqrt (8 * M) *
        Real.exp (9 * (8 * Real.sqrt 3 * (1 + Phi 1 + Phi 0) * M) * τ) *
          (lam / Real.sqrt ((A i).flow.scalar (time i) (x i).val) +
            ∑ k ∈ Finset.range (N + 1), δ k) < D i →
      ∀ k ≤ N, ∀ z ∈ riemannianBallOf ((A i).flow.metric (time i)) (p k) (δ k),
        ∃ first : Fin ((H i).eventCount + 1), (H i).time first ≤ time i - τ ∧
          Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
            (Fin.le_last first) z)),
    ∀ R : ℝ, 0 < R → R + 2 ≤ Rad → ∃ B : ℝ, ∀ᶠ i in atTop,
      ∀ y : ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen,
        riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val)
          (zero_lt_one.trans_le (hQ i))
          ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric)
          (x i) y < ENNReal.ofReal R →
        metricScalarAt
          ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric y /
            (A i).flow.scalar (time i) (x i).val ≤ B

private theorem terminal_scalar_pos {n K R : ℝ} (hn : 0 ≤ n) (hK : 1 ≤ K)
    (hR : n + K + 1 ≤ R) : 0 < R := by
  linarith only [hn, hK, hR]

private theorem terminal_scalar_max_le {n K R q Z : ℝ} (hn : 0 ≤ n) (hK : 1 ≤ K)
    (hR : 0 < R) (hq : q ≤ K * R) (hbad : (n + K + 1) * R < Z) : max q R ≤ Z := by
  refine max_le ?_ ?_
  · nlinarith only [hbad, hq, hR, hn]
  · nlinarith only [hbad, hR, hn, hK]

private theorem terminal_scalar_one_le {n K R Q : ℝ} (hn : 0 ≤ n) (hK : 1 ≤ K)
    (hR : n + K + 1 ≤ R) (hRQ : R ≤ Q) : 1 ≤ Q := by
  linarith only [hn, hK, hR, hRQ]

private theorem terminal_scalar_lower_nat {n K R Q : ℝ} (hK : 1 ≤ K)
    (hR : n + K + 1 ≤ R) (hRQ : R ≤ Q) : n + 1 ≤ Q := by
  linarith only [hK, hR, hRQ]

private theorem terminal_radius_margins {A S Rad : ℝ} (hA : 0 < A) (hS : 0 ≤ S)
    (hRad : 3 * A + 2 * A * S + 4 ≤ Rad) :
    A + 1 ≤ Rad ∧ 2 * A + 1 ≤ Rad ∧ A + (2 * A * S + 3) ≤ Rad := by
  have hAS : 0 ≤ 2 * A * S := by positivity
  exact ⟨by linarith only [hRad, hA, hAS], by linarith only [hRad, hA, hAS],
    by linarith only [hRad, hA]⟩

private theorem terminal_sigma_mono {ρ R Q : ℝ} (h1 : 1 ≤ ρ * Real.sqrt R)
    (hRQ : R ≤ Q) : 1 ≤ ρ * Real.sqrt Q := by
  have hρ : 0 ≤ ρ := by
    by_contra hneg
    have hm := mul_nonpos_of_nonpos_of_nonneg (not_le.mp hneg).le (Real.sqrt_nonneg R)
    linarith only [hm, h1]
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hRQ) hρ)

private theorem terminal_backward_budget {R M τ θ Bw : ℝ} (hM : 6 * R ≤ M)
    (hτ : 0 ≤ τ) (h4 : 4 * M * τ ≤ θ) (hBw : θ ≤ Bw) (hθ : 0 < θ) : τ * R ≤ Bw := by
  have h24 : 24 * (R * τ) ≤ 4 * M * τ := by
    nlinarith only [mul_nonneg hτ (sub_nonneg.mpr hM)]
  nlinarith only [h24, h4, hBw, mul_comm τ R, hθ]

private theorem terminal_scaled_radius_le {A K Q R : ℝ} (hA : 0 ≤ A) (hR : 0 < R)
    (hratio : Real.sqrt Q ≤ Real.sqrt K * Real.sqrt R) :
    Real.sqrt Q * (2 * (A / Real.sqrt R)) ≤ 2 * A * Real.sqrt K := by
  rw [show Real.sqrt Q * (2 * (A / Real.sqrt R)) =
    2 * A * (Real.sqrt Q / Real.sqrt R) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hR)).mpr hratio

private theorem terminal_scalar_contradiction {n K R Q Z B : ℝ} (hn : 0 ≤ n)
    (hK : 1 ≤ K) (hR : 0 < R) (hRQ : R ≤ Q) (hQK : Q ≤ K * R) (hceil : B * K ≤ n)
    (hle : Z ≤ B * Q) (hbad : (n + K + 1) * R < Z) : False := by
  rcases le_or_gt 0 B with hB0 | hB0
  · have h1 : B * Q ≤ B * (K * R) := mul_le_mul_of_nonneg_left hQK hB0
    have h2 : B * K * R ≤ n * R := mul_le_mul_of_nonneg_right hceil hR.le
    linarith only [hle, hbad, h1, h2, hR, mul_nonneg (zero_le_one.trans hK) hR.le]
  · have h1 : B * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hB0.le (hR.le.trans hRQ)
    linarith only [hle, hbad, h1, hR, mul_nonneg (zero_le_one.trans hK) hR.le,
      mul_nonneg hn hR.le]

theorem false_of_terminal_counterexamples_guarded
    (hL1 : GuardedRebaseLeaf.{u}) (hL2 : GuardedChainTracesLeaf.{u})
    (hL3 : NormalizedTerminalScalarBound.{u}) {ε : ℝ}
    (heps : 13000 * (13000 * ε) ≤
      min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64))
    {κ C1 C2 : ℝ} (hκ : 0 < κ) {Ctime Cgrad : ℝ≥0} {phi : ℝ → ℝ}
    (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) {A Cq θ : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    {K : ℝ} (hK : K = max Cq 1) (Dn : ℕ → ℝ) (hDn : Tendsto Dn atTop atTop)
    (Bw : ℕ → ℝ) (hBwθ : ∀ n, θ ≤ Bw n)
    (H : ℕ → RicciFlow.Surgery.Topology.RetainedCoreHistory.{u})
    (hend : ∀ n, (H n).time (Fin.last (H n).eventCount) = (H n).horizon) (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (hG : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    {p : ℕ → RicciFlow.Surgery.Topology.CutoffParameters} {T₀ : ℕ → ℝ}
    (records : ∀ n (i : Fin (H n).eventCount), T₀ n ≤ (H n).time i.succ →
      RicciFlow.Surgery.Topology.GeometricCutoffRecord (H n).toHistory i (p n))
    (hcan : ∀ n i hi b, ((records n i hi).static b).hasCanonicalWindow)
    (hscale : ∀ n i hi b z, ((records n i hi).static b).neck.scale / 2 ≤
      metricScalarAt ((records n i hi).static b).witness.metric
        (((records n i hi).static b).witness.cap z))
    (hacc : ∀ n, (p n).modelAccuracy ≤ 1 / 2) (hradius : ∀ n, Dn n ≤ (p n).modelRadius)
    (t : ℕ → ℝ) (ht : ∀ n, (H n).time (Fin.last (H n).eventCount) < t n)
    (hts : ∀ n, t n < s n) (y : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier)
    (q ρ : ℕ → ℝ) (hq : ∀ n, 0 < q n)
    (hqy : ∀ n, q n ≤ Cq * (G n).flow.scalar (t n) (y n))
    (hΛ : ∀ n : ℕ, (n : ℝ) + K + 1 ≤ (G n).flow.scalar (t n) (y n))
    (hΛt : ∀ n : ℕ, (n : ℝ) + K + 1 ≤ (G n).flow.scalar (t n) (y n) * t n)
    (hT0 : ∀ n, T₀ n ≤ t n - Bw n / (G n).flow.scalar (t n) (y n))
    (U : ∀ n, Set ((H n).stage (Fin.last (H n).eventCount)).Carrier) {Rad : ℝ}
    (hRad : 3 * A + 2 * A * Real.sqrt K + 4 ≤ Rad)
    (hUy : ∀ n, ∀ w ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
      (Rad / Real.sqrt ((G n).flow.scalar (t n) (y n))), w ∈ U n)
    (hW : ∀ n, ∀ x ∈ U n, q n < (G n).flow.scalar (t n) x →
      ∃ W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((G n).flow.metric (t n)) ε C1 C2 x,
        W.capTubeHasNeckChart ε)
    (hslabs : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U n, ∀ B : RicciFlow.Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
        (Fin.le_last first) z,
      ∀ v ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ),
      t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ v →
      q n < ((H n).toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _)) →
      ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (q n) Ctime (t n) v z →
      |derivWithin (fun w => ((H n).toHistory.event j).incoming.flow.scalar w
        (B.point j.castSucc hf (Fin.le_last _))) (Iic v) v| ≤
        Ctime * ((H n).toHistory.event j).incoming.flow.scalar v
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (hder : ∀ n, ∀ x ∈ U n, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
      t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ v →
      q n < (G n).flow.scalar v x → ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (q n) Ctime (t n) v x →
      |derivWithin (fun w => (G n).flow.scalar w x) (Iic v) v| ≤
        Ctime * (G n).flow.scalar v x ^ 2)
    (hgrad : ∀ n, ∀ x ∈ U n, ∀ v ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (t n),
      t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ v →
      q n < (G n).flow.scalar v x → ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (q n) Ctime (t n) v x →
      ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        |RicciFlow.Evolution.Curvature.scalarDifferential (G n).flow v x w| ≤
          Cgrad * (G n).flow.scalar v x * Real.sqrt ((G n).flow.scalar v x) *
            Real.sqrt (((G n).flow.metric v).inner x w w))
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, RicciFlow.Perelman.PhiAlmostNonnegative
      ((H n).toHistory.event j).incoming.flow
      (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩
        Ici (t n - Bw n / (G n).flow.scalar (t n) (y n))) phi)
    (hpinchG : ∀ n, RicciFlow.Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩
        Ici (t n - Bw n / (G n).flow.scalar (t n) (y n))) phi)
    (hnc : ∀ n (T : ℝ) (hT : (H n).time (Fin.last (H n).eventCount) < T) (hTs : T < s n),
      T ≤ t n → t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ T →
      let B := (H n).extendHorizon T ((hend n) ▸ hT.le) ((G n).closedPrefix T hT hTs) (hG n)
      let tm : Icc (0 : ℝ) B.horizon :=
        ⟨T, (H n).horizon_nonneg.trans ((hend n) ▸ hT.le), le_rfl⟩
      ∀ z ∈ U n, ScalarBackwardTimeGuard ((G n).flow.scalar (t n)) (q n) Ctime (t n) T z →
      ∀ (yy : (B.toHistory.stageAt tm).Carrier), HEq yy z →
      ∀ (b : ℝ), 0 < b → b ≤ ρ n →
        B.toHistory.isParabolicallyRmControlledBall tm yy b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
              (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
              (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) yy b))
    (hρ : ∀ n : ℕ, (n : ℝ) + K + 1 ≤ ρ n * Real.sqrt ((G n).flow.scalar (t n) (y n)))
    (hnot : ∀ n, ¬ ∃ (j : Fin (H n).eventCount) (hT : T₀ n ≤ (H n).time j.succ)
      (hl : j.succ ≤ Fin.last (H n).eventCount)
      (B : RicciFlow.Surgery.Topology.BackwardPointTrace (H n).toHistory j.succ (Fin.last (H n).eventCount) hl (y n))
      (b : ((H n).toHistory.event j).RetainedBoundaryIndex)
      (x : Neck.StaticCap.standardCapWindow (p n).modelRadius),
      B.point j.succ le_rfl hl = ((records n j hT).static b).window x ∧
        ‖x.val‖ < Dn n + 1 ∧
        t n - (H n).time j.succ ≤ θ * (((records n j hT).static b).neck.scale)⁻¹)
    (z : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier)
    (hz : ∀ n, z n ∈ riemannianBallOf ((G n).flow.metric (t n)) (y n)
      (A / Real.sqrt ((G n).flow.scalar (t n) (y n))))
    (hbad : ∀ n : ℕ, ((n : ℝ) + K + 1) * (G n).flow.scalar (t n) (y n) <
      (G n).flow.scalar (t n) (z n)) : False := by
  have hK1 : 1 ≤ K := hK ▸ le_max_right _ _
  have hn0 (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  have hRpos (n : ℕ) : 0 < (G n).flow.scalar (t n) (y n) :=
    terminal_scalar_pos (hn0 n) hK1 (hΛ n)
  have hBwpos (n : ℕ) : 0 < Bw n := hθ.trans_le (hBwθ n)
  let a : ℕ → ℝ := fun n => t n - Bw n / (G n).flow.scalar (t n) (y n)
  have hat (n : ℕ) : a n < t n := sub_lt_self _ (div_pos (hBwpos n) (hRpos n))
  have hqK (n : ℕ) : q n ≤ K * (G n).flow.scalar (t n) (y n) :=
    (hqy n).trans (mul_le_mul_of_nonneg_right (hK ▸ le_max_left _ _) (hRpos n).le)
  let Asl : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).ClosedSlab
      ((H n).time (Fin.last (H n).eventCount)) (t n) := fun n =>
    (G n).closedPrefix (t n) (ht n) (hts n)
  have hzmax (n : ℕ) : max (q n) ((G n).flow.scalar (t n) (y n)) ≤
      (G n).flow.scalar (t n) (z n) :=
    terminal_scalar_max_le (hn0 n) hK1 (hRpos n) (hqK n) (hbad n)
  have hlpr := localPropagationRadius_pos Cgrad.coe_nonneg
  have hlpr' := localPropagationRadius_le Cgrad.coe_nonneg
  obtain ⟨hRadA, hRad2, hRad3⟩ := terminal_radius_margins hA (Real.sqrt_nonneg K) hRad
  have hUreb (n : ℕ) := RicciFlow.LongTime.rebase_ball_subset ((G n).flow.metric (t n)) (U n) (y n) hA
    (hRpos n) (le_max_right (q n) ((G n).flow.scalar (t n) (y n))) hlpr hlpr' hRadA (hUy n)
  choose xc Nc pc hxc hxy hpc0 hpcN hchainc hMc hNc using fun n =>
    hL1 (Asl n) Cgrad Ctime (hq n) (U n) (a n) (hat n)
      (fun y' hy' t' ht' hat' hq' hg' v => hgrad n y' hy' t' ht' hat' hq' hg' v)
      (y n) (z n) (hz n) (hzmax n) (hUreb n)
  have hQy (n : ℕ) : (G n).flow.scalar (t n) (y n) ≤ max (q n) ((G n).flow.scalar (t n) (y n)) :=
    le_max_right _ _
  have hQK (n : ℕ) : max (q n) ((G n).flow.scalar (t n) (y n)) ≤
      K * (G n).flow.scalar (t n) (y n) :=
    max_le (hqK n) (le_mul_of_one_le_left (hRpos n).le hK1)
  have hU (n : ℕ) (w : ((H n).stage (Fin.last (H n).eventCount)).Carrier) :
      w ∈ ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularOpen := by
    change w ∈ ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularRegion
    rw [(Asl n).terminalRegularRegion_eq_univ _]
    trivial
  let x : ∀ n, ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularOpen :=
    fun n => ⟨xc n, hU n (xc n)⟩
  have hxQ (n : ℕ) : (Asl n).flow.scalar (t n) (x n).val =
      max (q n) ((G n).flow.scalar (t n) (y n)) := hxc n
  have hQ1 (n : ℕ) : 1 ≤ (Asl n).flow.scalar (t n) (x n).val := by
    rw [hxQ n]
    exact terminal_scalar_one_le (hn0 n) hK1 (hΛ n) (hQy n)
  have hr₀ (n : ℕ) : 0 < localPropagationRadius Cgrad /
      (2 * Real.sqrt (2 * max (q n) ((G n).flow.scalar (t n) (y n)))) := by
    have : 0 < max (q n) ((G n).flow.scalar (t n) (y n)) := (hq n).trans_le (le_max_left _ _)
    positivity
  have hlamc (n : ℕ) : ∑ k ∈ Finset.range (Nc n), (fun _ : ℕ => localPropagationRadius Cgrad /
      (2 * Real.sqrt (2 * max (q n) ((G n).flow.scalar (t n) (y n))))) k ≤
      (2 * A * Real.sqrt K + localPropagationRadius Cgrad) /
        Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hxQ n]
    exact Analysis.Estimates.rebase_lam_bound hA hK1 (hRpos n) (hQy n) (hQK n) hlpr rfl (hNc n)
  have hchainUc (n : ℕ) := RicciFlow.LongTime.chain_ball_subset ((G n).flow.metric (t n)) (U n) (y n)
    (pc n) (hRpos n) (le_max_right (q n) ((G n).flow.scalar (t n) (y n))) hlpr hlpr' (hpc0 n)
    (hchainc n) (hNc n) hRad2 (hUy n)
  have htr (n : ℕ) :=
    hL2 (H n) (hend n) (G n) (hG n) (ht n) (hts n) (records n) (hcan n) (hscale n) (hacc n) hphi
    (a n) (hT0 n) (hpinch n) (hpinchG n) (U n) (hslabs n) (hder n) le_rfl (hradius n) (y n)
    (hnot n) (pc n)
    (fun _ => localPropagationRadius Cgrad /
      (2 * Real.sqrt (2 * max (q n) ((G n).flow.scalar (t n) (y n))))) (hpc0 n)
    (fun _ _ => hr₀ n) (hchainc n) (hchainUc n) (hMc n) (hlamc n)
  have hUTP (n : ℕ) := RicciFlow.LongTime.scaled_ball_subset_of_base_ball.{u} (Asl n)
    (zero_lt_one.trans_le (hQ1 n)) (hRpos n)
    (by rw [hxQ n]; exact le_max_right _ _) (x n) (y n) (U n) (hxy n) hA.le
    (by positivity : (0 : ℝ) ≤ 2 * A * Real.sqrt K + 3) hRad3 (hUy n)
  have hlam : 0 ≤ 2 * A * Real.sqrt K + localPropagationRadius Cgrad := by positivity
  have hDn' : Tendsto Dn atTop atTop := hDn
  have hQlim : Tendsto (fun n => (Asl n).flow.scalar (t n) (x n).val) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    rw [hxQ n]
    exact terminal_scalar_lower_nat hK1 (hΛ n) (hQy n)
  have htime : Tendsto (fun n => (Asl n).flow.scalar (t n) (x n).val * t n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_)
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have ht0 : 0 ≤ t n := ((H n).toHistory.time_nonneg _).trans (ht n).le
    rw [hxQ n]
    exact terminal_scalar_lower_nat hK1 (hΛt n)
      (mul_le_mul_of_nonneg_right (hQy n) ht0)
  have hσQ (n : ℕ) : 1 ≤ ρ n * Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) := by
    have h1 : 1 ≤ ρ n * Real.sqrt ((G n).flow.scalar (t n) (y n)) :=
      terminal_scalar_one_le (hn0 n) hK1 (hρ n) le_rfl
    rw [hxQ n]
    exact terminal_sigma_mono h1 (hQy n)
  have hQa : ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop,
      β ≤ (Asl n).flow.scalar (t n) (x n).val * (t n - a n) := by
    refine ⟨θ, hθ, Eventually.of_forall fun n => ?_⟩
    have hsub : t n - a n = Bw n / (G n).flow.scalar (t n) (y n) := sub_sub_cancel _ _
    rw [hxQ n, hsub, mul_div_assoc', le_div_iff₀ (hRpos n)]
    calc θ * (G n).flow.scalar (t n) (y n)
        ≤ Bw n * (G n).flow.scalar (t n) (y n) :=
          mul_le_mul_of_nonneg_right (hBwθ n) (hRpos n).le
      _ ≤ Bw n * max (q n) ((G n).flow.scalar (t n) (y n)) :=
          mul_le_mul_of_nonneg_left (hQy n) (hBwpos n).le
      _ = max (q n) ((G n).flow.scalar (t n) (y n)) * Bw n := mul_comm _ _
  obtain ⟨B, hB⟩ := hL3
    H t Asl (fun n => hG n) (fun n => (hend n) ▸ ht n) Ctime Cgrad q hq U a hat
    hslabs
    (fun n y' hy' t' ht' hat' hq' hg' => hder n y' hy' t' ht' hat' hq' hg')
    (fun n y' hy' t' ht' hat' hq' hg' v => hgrad n y' hy' t' ht' hat' hq' hg' v) x hQ1
    (fun n => by rw [hxQ n]; exact le_max_left _ _) hQa (2 * A * Real.sqrt K + 3) hUTP hQlim hphi
    (fun n => hpinch n)
    (fun n τ hτ w => hpinchG n τ ⟨⟨hτ.1.1, hτ.1.2.trans (hts n)⟩, hτ.2⟩ w) ρ hκ one_pos hσQ
    (fun n T hT hTt haT => by
      intro _ tm zz hzz hgz yy hyy b hb hbρ hball
      exact hnc n T (by rw [hend n]; exact hT) (hTt.trans (hts n)) hTt.le haT zz hzz hgz yy hyy b
        hb hbρ hball)
    heps (fun n => hW n) htime (Kc := 6) hlam hθ Dn hDn'
    (fun n N pp δ M τ h0 hδ hUm hch hb hKc h1 hτ0 hτt hC h4 hDD => by
      have hKc' : 6 * max (q n) ((G n).flow.scalar (t n) (y n)) ≤ M := by
        rw [hxQ n] at hKc
        exact hKc
      have hM6 : 6 * (G n).flow.scalar (t n) (y n) ≤ M :=
        le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) hKc'
      have hτB : τ * (G n).flow.scalar (t n) (y n) ≤ Bw n :=
        terminal_backward_budget hM6 hτ0 h4 (hBwθ n) hθ
      have haτ : a n ≤ t n - τ := by
        have : τ ≤ Bw n / (G n).flow.scalar (t n) (y n) := (le_div_iff₀ (hRpos n)).mpr hτB
        change t n - Bw n / (G n).flow.scalar (t n) (y n) ≤ t n - τ
        exact sub_le_sub_left this (t n)
      exact htr n N pp δ M τ (h0.trans (hpcN n).symm) hδ hUm hch hb hKc' (by
          have := le_max_left (q n) ((G n).flow.scalar (t n) (y n))
          linarith only [this, hKc', hq n]) h1 hτ0 hτt haτ hC h4 hDD)
    (2 * A * Real.sqrt K + 1) (by positivity) (by linarith only [])
  obtain ⟨n, hn, hnB⟩ := (hB.and (eventually_gt_atTop ⌈B * K⌉₊)).exists
  let z' : ((Asl n).restrictIncoming le_rfl (Asl n).lt le_rfl).terminalRegularOpen :=
    ⟨z n, hU n (z n)⟩
  have hsx : 0 < Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) :=
    Real.sqrt_pos.mpr (zero_lt_one.trans_le (hQ1 n))
  have hratio : Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) ≤
      Real.sqrt K * Real.sqrt ((G n).flow.scalar (t n) (y n)) := by
    rw [← Real.sqrt_mul (zero_le_one.trans hK1), hxQ n]
    exact Real.sqrt_le_sqrt (hQK n)
  have hxz : riemannianEDistOf ((G n).flow.metric (t n)) (xc n) (z n) <
      ENNReal.ofReal (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))) := by
    calc riemannianEDistOf ((G n).flow.metric (t n)) (xc n) (z n)
        ≤ riemannianEDistOf ((G n).flow.metric (t n)) (xc n) (y n) +
          riemannianEDistOf ((G n).flow.metric (t n)) (y n) (z n) :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (A / Real.sqrt ((G n).flow.scalar (t n) (y n))) +
          ENNReal.ofReal (A / Real.sqrt ((G n).flow.scalar (t n) (y n))) := by
          rw [riemannianEDistOf_comm]
          exact ENNReal.add_lt_add (hxy n) (hz n)
      _ = ENNReal.ofReal (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))) := by
          rw [← ENNReal.ofReal_add (div_nonneg hA.le (Real.sqrt_nonneg _))
            (div_nonneg hA.le (Real.sqrt_nonneg _))]
          rw [two_mul]
  have hdist : riemannianEDistOf (scaleMetric ((Asl n).flow.scalar (t n) (x n).val)
      (zero_lt_one.trans_le (hQ1 n))
      ((Asl n).endpointTerminalLimitMetric _).metric) (x n) z' <
        ENNReal.ofReal (2 * A * Real.sqrt K + 1) := by
    rw [(Asl n).scaled_endpoint_edist_eq]
    calc ENNReal.ofReal (Real.sqrt ((Asl n).flow.scalar (t n) (x n).val)) *
          riemannianEDistOf ((Asl n).flow.metric (t n)) (x n).val z'.val <
        ENNReal.ofReal (Real.sqrt ((Asl n).flow.scalar (t n) (x n).val)) *
          ENNReal.ofReal (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n)))) :=
          ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hsx).ne' ENNReal.ofReal_ne_top hxz
      _ = ENNReal.ofReal (Real.sqrt ((Asl n).flow.scalar (t n) (x n).val) *
          (2 * (A / Real.sqrt ((G n).flow.scalar (t n) (y n))))) :=
          (ENNReal.ofReal_mul hsx.le).symm
      _ ≤ ENNReal.ofReal (2 * A * Real.sqrt K) := by
          apply ENNReal.ofReal_le_ofReal
          exact terminal_scaled_radius_le hA.le (hRpos n) hratio
      _ < ENNReal.ofReal (2 * A * Real.sqrt K + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith only [])
  have hle := hn z' hdist
  have hscal : metricScalarAt ((Asl n).endpointTerminalLimitMetric _).metric z' =
      (G n).flow.scalar (t n) (z n) := RicciRestriction.metricScalarAt_restrictOpen _ _ _
  rw [hscal, div_le_iff₀ (zero_lt_one.trans_le (hQ1 n)), hxQ n] at hle
  have hceil : B * K ≤ (n : ℝ) := (Nat.le_ceil (B * K)).trans (by exact_mod_cast hnB.le)
  exact terminal_scalar_contradiction (hn0 n) hK1 (hRpos n) (hQy n) (hQK n)
    hceil hle (hbad n)

theorem guardedShortTimeScalarBound_of_guardedRebase_guardedChainTraces_normalizedTerminalScalarBound (hL1 : GuardedRebaseLeaf.{u})
    (hL2 : GuardedChainTracesLeaf.{u}) (hL3 : NormalizedTerminalScalarBound.{u}) {θ : ℝ}
    (hθ : 0 < θ) : GuardedShortTimeScalarBound.{u} θ := by
  intro ε hεle κ C1 C2 hκ Ctime Cgrad phi hphi A hA Cq
  have heps : 13000 * (13000 * ε) ≤
      min (Geometry.Neck.neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) := by
    unfold RicciFlow.Surgery.Topology.coneAccuracy at hεle
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 13000 * 13000)).mp hεle
    linarith only [h]
  have hn0 (n : ℕ) : (0 : ℝ) ≤ n := n.cast_nonneg
  have hDn (n : ℕ) : Neck.transitionEnd < Neck.transitionEnd + 1 + n := by
    linarith only [hn0 n]
  have hK1 : (1 : ℝ) ≤ max Cq 1 := le_max_right _ _
  choose ε₀ hε₀ hsc using fun n : ℕ =>
    RicciFlow.Surgery.Topology.exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u}
      (Neck.transitionEnd + 1 + n) (hDn n)
  by_contra hcon
  choose H hHres using fun n : ℕ =>
    Classical.not_forall.mp (by
      intro hH
      exact hcon ⟨(n : ℝ) + max Cq 1 + 1, (n : ℝ) + max Cq 1 + 1,
        Neck.transitionEnd + 1 + n, Neck.transitionEnd + 1 + n,
        min (1 / 2) (ε₀ n), 3 * A + 2 * A * Real.sqrt (max Cq 1) + 4,
        ⟨by linarith only [hn0 n, hK1], by linarith only [hn0 n, hK1],
          hDn n, le_rfl, lt_min (by norm_num) (hε₀ n), hH⟩⟩)
  choose hend hhend using fun n : ℕ => Classical.not_forall.mp (hHres n)
  choose s hsres using fun n : ℕ => Classical.not_forall.mp (hhend n)
  choose G hGres using fun n : ℕ => Classical.not_forall.mp (hsres n)
  choose hG hGres' using fun n : ℕ => Classical.not_forall.mp (hGres n)
  choose t htres using fun n : ℕ => Classical.not_forall.mp (hGres' n)
  choose ht htres' using fun n : ℕ => Classical.not_forall.mp (htres n)
  choose hts htsres using fun n : ℕ => Classical.not_forall.mp (htres' n)
  choose y hyres using fun n : ℕ => Classical.not_forall.mp (htsres n)
  choose q hqres using fun n : ℕ => Classical.not_forall.mp (hyres n)
  choose ρ hρres using fun n : ℕ => Classical.not_forall.mp (hqres n)
  have hq (n : ℕ) := (Classical.not_imp.mp (hρres n)).1
  have hqyRes (n : ℕ) := (Classical.not_imp.mp (hρres n)).2
  have hqy (n : ℕ) := (Classical.not_imp.mp (hqyRes n)).1
  have hΛRes (n : ℕ) := (Classical.not_imp.mp (hqyRes n)).2
  have hΛ (n : ℕ) := (Classical.not_imp.mp (hΛRes n)).1
  have hΛtRes (n : ℕ) := (Classical.not_imp.mp (hΛRes n)).2
  have hΛt (n : ℕ) := (Classical.not_imp.mp (hΛtRes n)).1
  have hpRes (n : ℕ) := (Classical.not_imp.mp (hΛtRes n)).2
  choose p hpRes' using fun n : ℕ => Classical.not_forall.mp (hpRes n)
  choose T₀ hT0res using fun n : ℕ => Classical.not_forall.mp (hpRes' n)
  have hT0 (n : ℕ) := (Classical.not_imp.mp (hT0res n)).1
  have hrecRes (n : ℕ) := (Classical.not_imp.mp (hT0res n)).2
  choose records hcanRes using fun n : ℕ => Classical.not_forall.mp (hrecRes n)
  have hcan (n : ℕ) := (Classical.not_imp.mp (hcanRes n)).1
  have hRres (n : ℕ) := (Classical.not_imp.mp (hcanRes n)).2
  have hRrad (n : ℕ) := (Classical.not_imp.mp (hRres n)).1
  have hordRes (n : ℕ) := (Classical.not_imp.mp (hRres n)).2
  have hord (n : ℕ) := (Classical.not_imp.mp (hordRes n)).1
  have hζRes (n : ℕ) := (Classical.not_imp.mp (hordRes n)).2
  have hζ (n : ℕ) := (Classical.not_imp.mp (hζRes n)).1
  have hUforall (n : ℕ) := (Classical.not_imp.mp (hζRes n)).2
  choose U hUyRes using fun n : ℕ => Classical.not_forall.mp (hUforall n)
  have hUy (n : ℕ) := (Classical.not_imp.mp (hUyRes n)).1
  have hWRes (n : ℕ) := (Classical.not_imp.mp (hUyRes n)).2
  have hW (n : ℕ) := (Classical.not_imp.mp (hWRes n)).1
  have hslabsRes (n : ℕ) := (Classical.not_imp.mp (hWRes n)).2
  have hslabs (n : ℕ) := (Classical.not_imp.mp (hslabsRes n)).1
  have hderRes (n : ℕ) := (Classical.not_imp.mp (hslabsRes n)).2
  have hder (n : ℕ) := (Classical.not_imp.mp (hderRes n)).1
  have hgradRes (n : ℕ) := (Classical.not_imp.mp (hderRes n)).2
  have hgrad (n : ℕ) := (Classical.not_imp.mp (hgradRes n)).1
  have hpinchRes (n : ℕ) := (Classical.not_imp.mp (hgradRes n)).2
  have hpinch (n : ℕ) := (Classical.not_imp.mp (hpinchRes n)).1
  have hpinchGRes (n : ℕ) := (Classical.not_imp.mp (hpinchRes n)).2
  have hpinchG (n : ℕ) := (Classical.not_imp.mp (hpinchGRes n)).1
  have hncRes (n : ℕ) := (Classical.not_imp.mp (hpinchGRes n)).2
  have hnc (n : ℕ) := (Classical.not_imp.mp (hncRes n)).1
  have hρhypRes (n : ℕ) := (Classical.not_imp.mp (hncRes n)).2
  have hρ (n : ℕ) := (Classical.not_imp.mp (hρhypRes n)).1
  have hnotRes (n : ℕ) := (Classical.not_imp.mp (hρhypRes n)).2
  have hnot (n : ℕ) := (Classical.not_imp.mp (hnotRes n)).1
  have hzForall (n : ℕ) := (Classical.not_imp.mp (hnotRes n)).2
  choose z hzRes using fun n : ℕ => Classical.not_forall.mp (hzForall n)
  have hz (n : ℕ) := (Classical.not_imp.mp (hzRes n)).1
  have hbad (n : ℕ) := not_le.mp ((Classical.not_imp.mp (hzRes n)).2)
  have hradius (n : ℕ) : Neck.transitionEnd + 1 + n ≤ (p n).modelRadius := by
    exact hRrad n
  have hacc (n : ℕ) : (p n).modelAccuracy ≤ 1 / 2 := by
    exact (hζ n).trans (min_le_left _ _)
  have hscale (n : ℕ) (i : Fin (H n).eventCount) (hi : T₀ n ≤ (H n).time i.succ)
      (b : ((H n).toHistory.event i).RetainedBoundaryIndex) (w : Topology.Manifold.ThreeBall) :
      ((records n i hi).static b).neck.scale / 2 ≤
      metricScalarAt ((records n i hi).static b).witness.metric
        (((records n i hi).static b).witness.cap w) :=
    hsc n ((H n).toHistory.event i) (hradius n) ((hζ n).trans (min_le_right _ _)) (hord n)
      ((records n i hi).static b) (hcan n i hi b) w
  refine false_of_terminal_counterexamples_guarded.{u} hL1 hL2 hL3 heps hκ hphi hA hθ rfl
    (fun n => Neck.transitionEnd + 1 + n) ?_ (fun _ => θ)
    (fun _ => le_rfl) H hend s G hG records hcan hscale hacc
    hradius t ht hts y q ρ hq hqy hΛ hΛt hT0 U le_rfl hUy hW hslabs hder hgrad hpinch hpinchG hnc
    hρ hnot z hz hbad
  exact tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop

theorem scalarBackwardTimeGuard_of_scalar_ceiling {M : Type*} {Rt : M → ℝ} {q Ct t v Mc τ : ℝ} {z : M}
    (hCt : 0 ≤ Ct) (hz : Rt z ≤ Mc) (hq : q ≤ Mc) (hvt : v ≤ t) (hv : t - τ ≤ v)
    (hb : Ct * Mc * τ ≤ 1 / 2) : ScalarBackwardTimeGuard Rt q Ct t v z := by
  unfold ScalarBackwardTimeGuard
  have hm : max (Rt z) q ≤ Mc := max_le hz hq
  have hd0 : 0 ≤ t - v := sub_nonneg.mpr hvt
  have hdτ : t - v ≤ τ := by linarith
  rcases le_or_gt 0 (max (Rt z) q) with h0 | h0
  · have h1 : max (Rt z) q * (t - v) ≤ Mc * τ := mul_le_mul hm hdτ hd0 (h0.trans hm)
    nlinarith [mul_le_mul_of_nonneg_left h1 hCt]
  · have h1 : max (Rt z) q * (t - v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0.le hd0
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hCt h1]

theorem guardedChainTracesLeaf : GuardedChainTracesLeaf.{u} := by
  intro H hend s G hG t ht hts p T₀ records hcan hscale hacc Ctime qcan Dcap Dstar θ phi hphi a
    hTa hpinch hpinchG U hslabs hderG hDstar hDmodel y hnot Nc pc δc hpc0 hδc hchainc hchainUc
    Mc lamc hMc hlamc N pp δ M τ h0 hδ hUpp hch hb hMcM hq hM1 hτ0 hτt haτ hC h4 hD
  let U' : Set (H.stage (Fin.last H.eventCount)).Carrier :=
    {z | z ∈ U ∧ (G.closedPrefix t ht hts).flow.scalar t z ≤ M}
  have hgd : ∀ z ∈ U', ∀ v, v ≤ t → t - τ ≤ v →
      ScalarBackwardTimeGuard (G.flow.scalar t) qcan Ctime t v z :=
    fun z hz v hvt hv => scalarBackwardTimeGuard_of_scalar_ceiling Ctime.coe_nonneg hz.2 hq hvt hv hC
  have hvt : ∀ (j : Fin H.eventCount) (v : ℝ),
      v ∈ Ioo (H.time j.castSucc) (H.time j.succ) → v ≤ t :=
    fun j v hv => (hv.2.le.trans (H.time_strictMono.monotone (Fin.le_last _))).trans ht.le
  have hsub : Ici (t - τ) ⊆ Ici a := Ici_subset_Ici.mpr haτ
  exact RicciFlow.Surgery.Topology.RetainedCoreHistory.chain_traces_of_not_capWindowPoint_of_incomingSlab_late
    H hend G hG ht hts records hcan hscale hacc hphi (t - τ) (hTa.trans haτ)
    (fun j => RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinch j)
      (inter_subset_inter_right _ hsub))
    (RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono hpinchG (inter_subset_inter_right _ hsub))
    U'
    (fun j first hf z hz B v hv hav hqv =>
      hslabs j first hf z hz.1 B v hv (haτ.trans hav) hqv (hgd z hz v (hvt j v hv) hav))
    (fun z hz v hv hav hqv => hderG z hz.1 v hv (haτ.trans hav) hqv (hgd z hz v hv.2.le hav))
    hDstar hDmodel y hnot pc δc hpc0 hδc hchainc
    (fun k hk z hz => ⟨hchainUc k hk z hz, (hMc k hk z hz).trans hMcM⟩) hMc hlamc
    N pp δ M τ h0 hδ (fun k hk z hz => ⟨hUpp k hk z hz, hb k hk z hz⟩) hch hb hMcM hq hM1
    hτ0 hτt le_rfl hC h4 hD

theorem guardedRebaseLeaf : GuardedRebaseLeaf.{u} := by
  intro P a T A Cgrad Ct q hq U c hc hgradient y z r hyz hz hU
  have hTmem : T ∈ (Analysis.TimeInterval.RealTimeInterval.closed a T A.lt.le).carrier := by
    change T ∈ Icc a T
    exact ⟨A.lt.le, le_rfl⟩
  have h1 : Continuous (fun x : P.Carrier => ((T, x) : ℝ × P.Carrier)) :=
    continuous_const.prodMk continuous_id
  have h2 := A.equation.scalarCont.comp_continuous h1 (fun x => ⟨hTmem, mem_univ x⟩)
  obtain ⟨Mb, hMb⟩ := isCompact_univ.bddAbove_image h2.continuousOn
  have hMb' : ∀ x, A.flow.scalar T x ≤ Mb := fun x => hMb ⟨x, mem_univ x, rfl⟩
  have hMc : 0 < |Mb| + |q| + 1 := by positivity
  have hden : 0 < 2 * ((Ct : ℝ) + 1) * (|Mb| + |q| + 1) := by positivity
  obtain ⟨τ, hτ, hb⟩ : ∃ τ : ℝ, 0 < τ ∧ (Ct : ℝ) * (|Mb| + |q| + 1) * τ ≤ 1 / 2 := by
    refine ⟨1 / (2 * ((Ct : ℝ) + 1) * (|Mb| + |q| + 1)), by positivity, ?_⟩
    rw [mul_one_div, div_le_iff₀ hden]
    nlinarith [Ct.coe_nonneg]
  refine A.exists_rebase_chain_window Cgrad hq U (max c (T - τ))
    (max_lt hc (by linarith)) ?_ y z hyz hz hU
  intro y' hy' t' ht' hct' hq' v
  have hR : A.flow.scalar T y' ≤ |Mb| + |q| + 1 := by
    have := le_abs_self Mb
    linarith [hMb' y', abs_nonneg q]
  have hqM : q ≤ |Mb| + |q| + 1 := by
    have := le_abs_self q
    linarith [abs_nonneg Mb]
  exact hgradient y' hy' t' ht' ((le_max_left _ _).trans hct') hq'
    (scalarBackwardTimeGuard_of_scalar_ceiling Ct.coe_nonneg hR hqM ht'.2.le ((le_max_right _ _).trans hct') hb) v

theorem guardedShortTimeScalarBound_of_normalizedTerminalScalarBound (hL3 : NormalizedTerminalScalarBound.{u}) {θ : ℝ} (hθ : 0 < θ) :
    GuardedShortTimeScalarBound.{u} θ :=
  guardedShortTimeScalarBound_of_guardedRebase_guardedChainTraces_normalizedTerminalScalarBound guardedRebaseLeaf guardedChainTracesLeaf hL3 hθ

theorem exists_guard_window {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a T : ℝ} (A : P.ClosedSlab a T)
    (q : ℝ) (Ct : ℝ≥0) (c : ℝ) (hc : c < T) :
    ∃ c' : ℝ, c ≤ c' ∧ c' < T ∧ ∀ (y : P.Carrier) (t : ℝ), c' ≤ t → t ≤ T →
      ScalarBackwardTimeGuard (A.flow.scalar T) q Ct T t y := by
  have hTmem : T ∈ (Analysis.TimeInterval.RealTimeInterval.closed a T A.lt.le).carrier := by
    change T ∈ Icc a T
    exact ⟨A.lt.le, le_rfl⟩
  have hfun : Continuous (fun x : P.Carrier => ((T, x) : ℝ × P.Carrier)) :=
    continuous_const.prodMk continuous_id
  have h2 := A.equation.scalarCont.comp_continuous hfun (fun x => ⟨hTmem, mem_univ x⟩)
  obtain ⟨c', hcc', hc'T, hbound⟩ :=
    DifferentialGeometry.exists_guard_window_of_compact
      (R := fun y : P.Carrier => A.flow.scalar T y) h2
      (q := q) (Ct := (Ct : ℝ)) (T := T) (c := c) Ct.coe_nonneg hc
  refine ⟨c', hcc', hc'T, ?_⟩
  intro y t hct htT
  simpa only [ScalarBackwardTimeGuard] using hbound y t hct htT

def PointedTerminalCompactness : Prop :=
  ∀ (H : ℕ → RicciFlow.Surgery.Topology.RetainedCoreHistory.{u}) (time : ℕ → ℝ)
    (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
      ((H i).time (Fin.last (H i).eventCount)) (time i)),
    let G := fun i => (A i).restrictIncoming le_rfl (A i).lt le_rfl;
    let L := fun i => (A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount));
    ∀ (hinit : ∀ i, (A i).flow.metric ((H i).time (Fin.last (H i).eventCount)) =
      (H i).initialMetric (Fin.last (H i).eventCount)),
    (∀ i, (H i).horizon < time i) →
    ∀ (Ctime Cgrad : ℝ≥0) (q : ℕ → ℝ), (∀ i, 0 < q i) →
    ∀ (U : ∀ i, Set ((H i).stage (Fin.last (H i).eventCount)).Carrier),
    ∀ (a : ℕ → ℝ), (∀ i, a i < time i) →
    (∀ i, ∀ j : Fin (H i).eventCount,
      ∀ (first : Fin ((H i).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U i, ∀ B : RicciFlow.Surgery.Topology.BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
        (Fin.le_last first) z,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ), a i ≤ t →
      q i < ((H i).toHistory.event j).incoming.flow.scalar t
        (B.point j.castSucc hf (Fin.le_last _)) →
      ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t z →
      |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _))) (Iic t) t| ≤
        Ctime * ((H i).toHistory.event j).incoming.flow.scalar t
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2) →
    (∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (A i).flow.scalar t y →
      ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t y →
      |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤
        Ctime * (A i).flow.scalar t y ^ 2) →
    (∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (G i).flow.scalar t y →
      ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t y →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |RicciFlow.Evolution.Curvature.scalarDifferential (G i).flow t y v| ≤
          Cgrad * (G i).flow.scalar t y * Real.sqrt ((G i).flow.scalar t y) *
            Real.sqrt (((G i).flow.metric t).inner y v v)) →
    ∀ (x : ∀ i, (G i).terminalRegularOpen) (hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val),
    (∀ i, q i ≤ (A i).flow.scalar (time i) (x i).val) →
    (∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop,
      β ≤ (A i).flow.scalar (time i) (x i).val * (time i - a i)) →
    ∀ (Rad : ℝ), (∀ i, ∀ y ∈ riemannianBallOf
      (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
        (L i).metric) (x i) Rad, y.val ∈ U i) →
    (∀ R ε B : ℝ, 0 < R → 0 < ε → (∀ᶠ i in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
          (L i).metric) (x i) (R + ε),
        metricScalarAt (L i).metric y ≤ B * (A i).flow.scalar (time i) (x i).val) →
      ∃ θ : ℝ, 0 < θ ∧ ∀ᶠ i in atTop, ∃ first : Fin ((H i).eventCount + 1),
        (H i).time first ≤ time i - θ / (A i).flow.scalar (time i) (x i).val ∧
        ∀ y ∈ riemannianClosedBallOf
          (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
            (L i).metric) (x i) R,
          Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
            (Fin.le_last first) y.val)) →
    (∃ R : ℝ, 0 < R ∧ R + 2 ≤ Rad ∧ ¬ ∃ B : ℝ, ∀ᶠ i in atTop,
      ∀ y : (G i).terminalRegularOpen,
        riemannianEDistOf (scaleMetric ((A i).flow.scalar (time i) (x i).val)
          (zero_lt_one.trans_le (hQ i)) (L i).metric) (x i) y < ENNReal.ofReal R →
        metricScalarAt (L i).metric y / (A i).flow.scalar (time i) (x i).val ≤ B) →
    ∀ (Phi : ℝ → ℝ), DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi →
    (∀ i j, RicciFlow.Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ) ∩ Ici (a i)) Phi) →
    (∀ i, RicciFlow.Perelman.PhiAlmostNonnegative (G i).flow
      (Ico ((H i).time (Fin.last (H i).eventCount)) (time i) ∩ Ici (a i)) Phi) →
    ∀ (κ σ₀ : ℝ) (σ : ℕ → ℝ), 0 < κ → 0 < σ₀ →
    (∀ i, σ₀ ≤ σ i * Real.sqrt ((A i).flow.scalar (time i) (x i).val)) →
    (∀ i (t : ℝ) (ht : (H i).horizon < t) (hts : t < time i), a i ≤ t →
      let B := (H i).extendHorizon t ht.le
        (((A i).restrictIncoming le_rfl (A i).lt le_rfl).closedPrefix t
          ((H i).time_le_horizon.trans_lt ht) hts) (hinit i);
      let tm : Icc (0 : ℝ) B.horizon := ⟨t, (H i).horizon_nonneg.trans ht.le, le_rfl⟩;
      ∀ z ∈ U i, ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t z →
      ∀ (y : (B.toHistory.stageAt tm).Carrier), HEq y z →
      ∀ (b : ℝ), 0 < b → b ≤ σ i →
        B.toHistory.isParabolicallyRmControlledBall tm y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
              (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
              (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) y b)) →
    ∃ (rho : ℝ), 0 < rho ∧ rho + 2 ≤ Rad ∧ ∃ (ind : ℕ → ℕ), StrictMono ind ∧
      ∃ z : ∀ i, (G (ind i)).terminalRegularOpen,
      let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
        { obj := fun i =>
            { M := (G (ind i)).terminalRegularOpen
              basepoint := x (ind i)
              metric := scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
                (zero_lt_one.trans_le (hQ (ind i))) (L (ind i)).metric } };
      ∃ (f : ℕ → ℕ), StrictMono f ∧
        ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
        ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
          let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint;
          let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i);
          let F' := F.liftTargetOpen U hp;
          ∃ M : Convergence.MetricConvergenceData F',
            metricScalarAt P.metric P.basepoint = 1 ∧
            (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
            (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
            (∀ R : ℝ, 0 ≤ R → R < rho →
              IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
            (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆
              F'.target n) ∧
            (∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ y ∈ F'.source n,
              ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
              (1 - eps) * P.metric.inner y v v ≤
                  (X.obj (f n)).metric.inner (F'.map n y)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v)
                    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) ∧
                (X.obj (f n)).metric.inner (F'.map n y)
                  (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v)
                  (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) y v) ≤
                    (1 + eps) * P.metric.inner y v v) ∧
            (∀ n, riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint (z (f n)) ≠ ⊤) ∧
            Tendsto (fun n => (riemannianEDistOf (X.obj (f n)).metric (X.obj (f n)).basepoint
              (z (f n))).toReal) atTop (𝓝 rho) ∧
            Tendsto (fun n => metricScalarAt (L (ind (f n))).metric (z (f n)) /
              (A (ind (f n))).flow.scalar (time (ind (f n))) (x (ind (f n))).val)
              atTop atTop

def TerminalConeExclusion : Prop :=
  ∀
    (H : ℕ → RicciFlow.Surgery.Topology.RetainedCoreHistory.{u}) (time : ℕ → ℝ)
    (A : ∀ i, ((H i).stage (Fin.last (H i).eventCount)).ClosedSlab
      ((H i).time (Fin.last (H i).eventCount)) (time i))
    (hinit : ∀ i, (A i).flow.metric ((H i).time (Fin.last (H i).eventCount)) =
      (H i).initialMetric (Fin.last (H i).eventCount))
    (_ : ∀ i, (H i).horizon < time i) (Ctime : ℝ≥0) (q : ℕ → ℝ) (_ : ∀ i, 0 < q i)
    (U : ∀ i, Set ((H i).stage (Fin.last (H i).eventCount)).Carrier) (a : ℕ → ℝ)
    (_ : ∀ i, ∀ j : Fin (H i).eventCount,
      ∀ (first : Fin ((H i).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U i, ∀ B : RicciFlow.Surgery.Topology.BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
        (Fin.le_last first) z,
      ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ), a i ≤ t →
      q i < ((H i).toHistory.event j).incoming.flow.scalar t
        (B.point j.castSucc hf (Fin.le_last _)) →
      ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t z →
      |derivWithin (fun v => ((H i).toHistory.event j).incoming.flow.scalar v
        (B.point j.castSucc hf (Fin.le_last _))) (Iic t) t| ≤
        Ctime * ((H i).toHistory.event j).incoming.flow.scalar t
          (B.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (_ : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      a i ≤ t → q i < (A i).flow.scalar t y →
      ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t y →
      |derivWithin (fun v => (A i).flow.scalar v y) (Iic t) t| ≤
        Ctime * (A i).flow.scalar t y ^ 2)
    (x : ∀ i, ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen)
    (hQ : ∀ i, 1 ≤ (A i).flow.scalar (time i) (x i).val)
    (_ : ∀ i, q i ≤ (A i).flow.scalar (time i) (x i).val)
    (_ : ∃ β : ℝ, 0 < β ∧ ∀ᶠ i in atTop,
      β ≤ (A i).flow.scalar (time i) (x i).val * (time i - a i))
    (Rad : ℝ) (_ : ∀ i, ∀ y ∈ riemannianBallOf
      (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
        ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric)
      (x i) Rad, y.val ∈ U i)
    {Phi : ℝ → ℝ} (_ : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (_ : ∀ i j, RicciFlow.Perelman.PhiAlmostNonnegative ((H i).toHistory.event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ) ∩ Ici (a i)) Phi)
    (_ : ∀ i, RicciFlow.Perelman.PhiAlmostNonnegative
      ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow
      (Ico ((H i).time (Fin.last (H i).eventCount)) (time i) ∩ Ici (a i)) Phi)
    {κ σ₀ : ℝ} (σ : ℕ → ℝ) (_ : 0 < κ) (_ : 0 < σ₀)
    (_ : ∀ i, σ₀ ≤ σ i * Real.sqrt ((A i).flow.scalar (time i) (x i).val))
    (_ : ∀ i (t : ℝ) (ht : (H i).horizon < t) (hts : t < time i), a i ≤ t →
      let B := (H i).extendHorizon t ht.le
        (((A i).restrictIncoming le_rfl (A i).lt le_rfl).closedPrefix t
          ((H i).time_le_horizon.trans_lt ht) hts) (hinit i)
      let tm : Icc (0 : ℝ) B.horizon := ⟨t, (H i).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ z ∈ U i, ScalarBackwardTimeGuard ((A i).flow.scalar (time i)) (q i) Ctime (time i) t z →
      ∀ (y : (B.toHistory.stageAt tm).Carrier), HEq y z →
      ∀ (b : ℝ), 0 < b → b ≤ σ i →
        B.toHistory.isParabolicallyRmControlledBall tm y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (B.toHistory.stageAt tm).Carrier
              (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm)
              (riemannianBallOf (B.toHistory.stageMetric (B.toHistory.activeStage tm) tm) y b))
    {eps C1 C2 : ℝ}
    (_ : ∀ i, ∀ y ∈ U i, q i < (A i).flow.scalar (time i) y →
      ∃ W : Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((A i).flow.metric (time i)) eps C1 C2 y,
        W.capTubeHasNeckChart eps)
    {f : ℕ → ℕ} (_ : StrictMono f) (Pl : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (F : Convergence.PointedRiemannianConvergenceMaps
      ({ obj := fun i =>
          { M := ((A i).restrictIncoming le_rfl (A i).lt le_rfl).terminalRegularOpen
            basepoint := x i
            metric := scaleMetric ((A i).flow.scalar (time i) (x i).val)
              (zero_lt_one.trans_le (hQ i))
              ((A i).endpointTerminalLimitMetric
                ((H i).stage (Fin.last (H i).eventCount))).metric } } :
        PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Pl f)
    (M : Convergence.MetricConvergenceData F)
    (_ : ∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {rho : ℝ}
    (_ : ∀ z : Pl.M, riemannianEDistOf Pl.metric Pl.basepoint z < ENNReal.ofReal rho)
    (_ : rho + 2 ≤ Rad)
    (W : TopologicalSpace.Opens Pl.M) (hWc : PathConnectedSpace W),
    let _ : PathConnectedSpace W := hWc
    let _ : PseudoMetricSpace W := (Pl.metric.restrictOpen W).toPseudoMetricSpace
    let _ : MetricSpace W := MetricSpace.ofT0PseudoMetricSpace W
    ∀ (qW : UniformSpace.Completion W) (delta : ℝ), 0 < delta →
      IsCompact (Metric.closedBall qW delta) →
      Metric.closedBall qW delta ⊆
        insert qW (range (fun z : W => (z : UniformSpace.Completion W))) →
      Nonempty (DifferentialGeometry.Toponogov.PuncturedConeApproximation qW delta) →
      ∀ xW : ℕ → W, Tendsto (fun n => (xW n : UniformSpace.Completion W)) atTop (𝓝 qW) →
      Tendsto (fun n => metricScalarAt Pl.metric (xW n : Pl.M)) atTop atTop →
      ∀ θ₂ : ℝ, 0 < θ₂ → (∀ m, ∀ᶠ n in atTop, ∃ first : Fin ((H (f n)).eventCount + 1),
        (H (f n)).time first ≤ time (f n) - θ₂ /
          (A (f n)).flow.scalar (time (f n)) (F.map n (xW m : Pl.M)).val ∧
        ∀ z ∈ riemannianBallOf ((A (f n)).flow.metric (time (f n)))
          (F.map n (xW m : Pl.M)).val
          (Real.sqrt ((A (f n)).flow.scalar (time (f n))
            (F.map n (xW m : Pl.M)).val))⁻¹,
          Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H (f n)).toHistory first
            (Fin.last (H (f n)).eventCount) (Fin.le_last first) z)) →
      ∀ c : ℝ, 0 < c →
      (∀ᶠ n in atTop, c ≤ metricScalarAt Pl.metric (xW n : Pl.M) *
        dist (xW n : UniformSpace.Completion W) qW ^ 2) →
      (∃ B : ℝ, ∀ᶠ n in atTop, metricScalarAt Pl.metric (xW n : Pl.M) *
        dist (xW n : UniformSpace.Completion W) qW ^ 2 ≤ B) → False

theorem guardedScalarBoundLeaf_of_traceLocalLimit_traceChain (hT1 : PointedTerminalCompactness.{u})
    (hT4 : TerminalConeExclusion.{u}) : NormalizedTerminalScalarBound.{u} := by
  intro H time A hinit hs Ctime Cgrad q hq U a ha hderiv hfinal hgradient x hQ hqQ hQa Rad hU hQlim
    Phi hPhi hpinch hpinchFinal κ σ₀ σ hκ hσ₀ hσQ htested eps C1 C2 heps hW htime Kc lam θ hlam hθ D
    hD htrace
  choose c' hac' hc' hg' using fun i => exists_guard_window (A i) (q i) Ctime (a i) (ha i)
  have hgr' : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      c' i ≤ t → q i < (A i).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |RicciFlow.Evolution.Curvature.scalarDifferential
            ((A i).restrictIncoming le_rfl (A i).lt le_rfl).flow t y v| ≤
          Cgrad * (A i).flow.scalar t y * Real.sqrt ((A i).flow.scalar t y) *
            Real.sqrt (((A i).flow.metric t).inner y v v) :=
    fun i y hy t ht hct hqt v =>
      hgradient i y hy t ht ((hac' i).trans hct) hqt (hg' i y t hct ht.2.le) v
  intro R hR hRRad
  by_contra hB
  have hbuf : ∀ R' ε' B' : ℝ, 0 < R' → 0 < ε' → (∀ᶠ i in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
          ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric)
          (x i) (R' + ε'),
        metricScalarAt ((A i).endpointTerminalLimitMetric
          ((H i).stage (Fin.last (H i).eventCount))).metric y ≤
          B' * (A i).flow.scalar (time i) (x i).val) →
      ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∀ᶠ i in atTop, ∃ first : Fin ((H i).eventCount + 1),
        (H i).time first ≤ time i - θ₁ / (A i).flow.scalar (time i) (x i).val ∧
        ∀ y ∈ riemannianClosedBallOf
          (scaleMetric ((A i).flow.scalar (time i) (x i).val) (zero_lt_one.trans_le (hQ i))
            ((A i).endpointTerminalLimitMetric ((H i).stage (Fin.last (H i).eventCount))).metric)
          (x i) R',
          Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
            (Fin.le_last first) y.val) := by
    intro R' ε' B' hR' hε' hB'
    by_cases hlt : R' + ε' < R
    · exact RicciFlow.Surgery.Topology.RetainedCoreHistory.traced_buffer_of_chain_traces_on_region H time A x hQ U Rad hU hθ D hD
        htime htrace R' ε' B' hR' hε' (by linarith only [hlt, hRRad]) hB'
    · exfalso
      apply hB
      refine ⟨B', hB'.mono fun i hi y hy => ?_⟩
      rw [div_le_iff₀ (zero_lt_one.trans_le (hQ i))]
      exact hi y (hy.trans_le (ENNReal.ofReal_le_ofReal (not_lt.mp hlt))).le
  have hL1 :=
    hT1
    H time A hinit hs Ctime Cgrad q hq U a ha hderiv hfinal hgradient x hQ hqQ hQa Rad hU hbuf
    ⟨R, hR, hRRad, hB⟩ Phi hPhi hpinch hpinchFinal κ σ₀ σ hκ hσ₀ hσQ htested
  obtain ⟨rho, hrho, hrhoRad, ind, hind, z, f, hf, r, hr, hrlim, Pl, F₀, M, _, hcan, hradial,
      hcompact, hcapture, hmetric, hfinite, hdist, hescape⟩ := hL1
  let F := Convergence.PointedRiemannianConvergenceMaps.liftTargetOpen
    (S := { obj := fun i =>
          { M := ((A (ind i)).restrictIncoming le_rfl (A (ind i)).lt le_rfl).terminalRegularOpen
            basepoint := x (ind i)
            metric := scaleMetric ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)
              (zero_lt_one.trans_le (hQ (ind i)))
              ((A (ind i)).endpointTerminalLimitMetric
                ((H (ind i)).stage (Fin.last (H (ind i)).eventCount))).metric } })
    (fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (x (ind i)))
    (fun i => (mem_connectedComponent : x (ind i) ∈
      connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (x (ind i)))) F₀
  have halpha : (0 : ℝ) < 1 / 4000000 := by norm_num
  obtain ⟨g, hg, hg0, hblow, hnecks⟩ :=
    RicciFlow.LongTime.Local.exists_isometric_ray_with_spatialNecks_of_bounded_threshold_window
    (fun i => (H (ind i)).stage (Fin.last (H (ind i)).eventCount))
    (fun i => (H (ind i)).time (Fin.last (H (ind i)).eventCount)) (fun i => time (ind i))
    (fun i => A (ind i)) Cgrad (fun i => q (ind i)) (fun i => U (ind i))
    (fun i => c' (ind i)) (fun i => hc' (ind i)) (fun i => hgr' (ind i))
    (fun i => x (ind i)) (fun i => hQ (ind i)) (fun i => hqQ (ind i)) halpha (by norm_num) heps
    (fun i => hW (ind i)) hrho f hf r (fun n => (hr n).1) hrlim Pl F M hcan hradial hcompact
    hcapture (fun ε hε => (hmetric ε hε).mono fun n hn y hy v => (hn y hy v).1)
    (fun n => z (f n)) hfinite hdist hescape (Rad := rho + 1) (by linarith only [hrho, hrhoRad]) (fun i y hy => by
      have hQi : 0 < (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val :=
        zero_lt_one.trans_le (hQ (ind i))
      have hlpr := RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius_pos Cgrad.coe_nonneg
      have hlpr' := RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius_le Cgrad.coe_nonneg
      have hsQ : 0 < Real.sqrt ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) :=
        Real.sqrt_pos.mpr hQi
      have hs2 : Real.sqrt ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) ≤
          Real.sqrt (2 * (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) :=
        Real.sqrt_le_sqrt (by linarith only [hQi])
      have hs2pos := hsQ.trans_le hs2
      have h1 : Real.sqrt ((A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val) *
          (RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
            Real.sqrt (2 * (A (ind i)).flow.scalar (time (ind i)) (x (ind i)).val)) ≤
          RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad := by
        rw [mul_div_assoc', div_le_iff₀ hs2pos]
        exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hs2 hlpr.le)
      refine (A (ind i)).eventually_moving_ball_subset_of_terminal_ball (U (ind i)) y.val
        (by positivity) ?_
      exact (A (ind i)).ball_subset_of_scaled_dist_lt hQi (x (ind i)) y (U (ind i))
        (by linarith) (by positivity) hy (by nlinarith) (hU (ind i)))
  have hsec := RicciFlow.LongTime.Local.metricRm04StandardAt_nonneg_of_normalized_terminal_pinching_window
    (fun i => (H (ind i)).stage (Fin.last (H (ind i)).eventCount))
    (fun i => (H (ind i)).time (Fin.last (H (ind i)).eventCount)) (fun i => time (ind i))
    (fun i => A (ind i)) (fun i => a (ind i)) (fun i => ha (ind i)) (fun i => x (ind i))
    (fun i => hQ (ind i)) hPhi (fun i => hpinchFinal (ind i)) Pl F M hcan
    (hQlim.comp (hind.comp hf).tendsto_atTop)
  let _ : EMetricSpace Pl.M := Pl.emetricSpace
  have hfin : ∀ a b : Pl.M, edist a b ≠ ⊤ := by
    intro a b
    apply ne_top_of_le_ne_top _ (edist_triangle_left a b Pl.basepoint)
    exact ENNReal.add_ne_top.mpr ⟨(hradial a).ne_top, (hradial b).ne_top⟩
  let _ : MetricSpace Pl.M := EMetricSpace.toMetricSpace hfin
  obtain ⟨qc, hqc, _⟩ :=
    DifferentialGeometry.Geometry.exists_completion_endpoint_of_isometry hrho hg
  obtain ⟨W, hWc, hrest⟩ := Geometry.Neck.exists_punctured_cone_end_of_spatial_necks_with_ray_scalar_bound
    Pl.metric (fun _ _ => rfl) hrho halpha (by norm_num) hsec g hg hblow qc hqc hnecks
  let _ : PathConnectedSpace W := hWc
  let mW : MetricSpace W :=
    let _ : PseudoMetricSpace W := (Pl.metric.restrictOpen W).toPseudoMetricSpace
    MetricSpace.ofT0PseudoMetricSpace W
  let _ : MetricSpace W := mW
  let _ : PseudoMetricSpace W := mW.toPseudoMetricSpace
  let _ : UniformSpace W := mW.toPseudoMetricSpace.toUniformSpace
  let eW : PseudoEMetricSpace W :=
    @PseudoMetricSpace.toPseudoEMetricSpace W mW.toPseudoMetricSpace
  let _ : WeakPseudoEMetricSpace W :=
    @PseudoEMetricSpace.toWeakPseudoEMetricSpace W eW
  obtain ⟨qW, delta, hdelta, _, _, hK, hcover, xW, times, hux, _, hxW, _, hQW, hlowerW, hupperW,
    hcone, Kr, hKr1, hKr⟩ := hrest
  have hQW' : Tendsto (fun n => metricScalarAt Pl.metric (xW n : Pl.M)) atTop atTop := by
    simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hQW
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hKr.and (hQW'.eventually_ge_atTop 3))
  have hlower' : ∀ᶠ n in atTop, ((2 * (1 / 4000000 : ℝ))⁻¹) ^ 2 / 8 ≤
      metricScalarAt Pl.metric (xW (n + m₀) : Pl.M) *
        dist (xW (n + m₀) : UniformSpace.Completion W) qW ^ 2 :=
    Eventually.of_forall fun n => by
      simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hlowerW (n + m₀)
  have hupper' : ∃ B : ℝ, ∀ᶠ n in atTop, metricScalarAt Pl.metric (xW (n + m₀) : Pl.M) *
      dist (xW (n + m₀) : UniformSpace.Completion W) qW ^ 2 ≤ B := by
    obtain ⟨B, _, hB⟩ := hupperW
    have hB' : ∀ᶠ n in atTop, metricScalarAt Pl.metric (xW n : Pl.M) *
        dist (xW n : UniformSpace.Completion W) qW ^ 2 ≤ B := by
      simpa only [RicciRestriction.metricScalarAt_restrictOpen] using hB
    exact ⟨B, (tendsto_add_atTop_nat m₀).eventually hB'⟩
  have hux' (m : ℕ) : (xW (m + m₀) : Pl.M) = g (times (m + m₀)) := hux (m + m₀)
  obtain ⟨θ₂, hθ₂, htr₂⟩ :=
    RicciFlow.Surgery.Topology.RetainedCoreHistory.eventually_second_level_traces_of_chain_traces_window
    (fun i => H (ind i)) (fun i => time (ind i)) (fun i => A (ind i))
    Cgrad (fun i => q (ind i)) (fun i => U (ind i)) (fun i => c' (ind i)) (fun i => hc' (ind i))
    (fun i => hgr' (ind i)) (fun i => x (ind i)) (fun i => hQ (ind i)) (fun i => hqQ (ind i))
    Rad (fun i => hU (ind i))
    (fun i => hW (ind i)) hlam hθ hPhi
    (fun i => D (ind i)) (hD.comp hind.tendsto_atTop) (htime.comp hind.tendsto_atTop)
    (fun i => htrace (ind i)) hf Pl F M hcan g (fun s t => (hg.edist_eq s t : _)) hrhoRad
    ⟨0, le_rfl, hrho⟩ rfl hg0 (fun m => times (m + m₀)) (fun m => (xW (m + m₀) : Pl.M)) hux'
    hKr1 (fun m => by
      have h := (hm₀ (m + m₀) (Nat.le_add_left _ _)).1
      intro s hs
      rw [← hux (m + m₀)] at h ⊢
      exact h s hs)
    (fun m => by
      rw [← hux (m + m₀)]
      exact (hm₀ (m + m₀) (Nat.le_add_left _ _)).2)
  exact hT4
    (fun i => H (ind i)) (fun i => time (ind i)) (fun i => A (ind i)) (fun i => hinit (ind i))
    (fun i => hs (ind i)) Ctime (fun i => q (ind i)) (fun i => hq _) (fun i => U (ind i))
    (fun i => a (ind i)) (fun i => hderiv (ind i))
    (fun i => hfinal (ind i)) (fun i => x (ind i)) (fun i => hQ _) (fun i => hqQ _)
    (DifferentialGeometry.Analysis.exists_pos_eventually_le_comp_of_tendsto_atTop hQa hind.tendsto_atTop) Rad (fun i => hU (ind i)) hPhi (fun i => hpinch _)
    (fun i => hpinchFinal _) (fun i => σ (ind i)) hκ hσ₀ (fun i => hσQ _)
    (fun i => htested (ind i)) (fun i => hW (ind i)) hf Pl F M hcan hradial hrhoRad W hWc qW
    delta hdelta hK
    hcover hcone (fun n => xW (n + m₀)) (hxW.comp (tendsto_add_atTop_nat m₀))
    (hQW'.comp (tendsto_add_atTop_nat m₀)) θ₂ hθ₂ htr₂ _ (by norm_num) hlower' hupper'

theorem guardedShortTimeScalarBound_of_pointedTerminalCompactness_terminalConeExclusion (hT1 : PointedTerminalCompactness.{u})
    (hT4 : TerminalConeExclusion.{u}) {θ : ℝ} (hθ : 0 < θ) : GuardedShortTimeScalarBound.{u} θ :=
  guardedShortTimeScalarBound_of_normalizedTerminalScalarBound (guardedScalarBoundLeaf_of_traceLocalLimit_traceChain hT1 hT4) hθ

def GuardedConeLeaf : Prop :=
  ∀
    (Phi : ℝ → ℝ) (_ : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → RicciFlow.Surgery.Topology.RetainedCoreHistory.{u})
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).IncomingSlab
      ((H n).time (Fin.last (H n).eventCount)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (Fin.last (H n).eventCount)) =
      (H n).initialMetric (Fin.last (H n).eventCount))
    (_ : ∀ n, (H n).horizon < s n)
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (Rtop : ∀ n, ((H n).stage (Fin.last (H n).eventCount)).Carrier → ℝ)
    (_ : ∀ n (y : (G n).terminalRegularOpen), metricScalarAt (L n).metric y = Rtop n y.val)
    (_ : ∀ n, 0 < q n) (_ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (U : ∀ n, Set ((H n).stage (Fin.last (H n).eventCount)).Carrier) (c : ℕ → ℝ)
    (_ : ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, β ≤ Q n * (s n - c n))
    (_ : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ (first : Fin ((H n).eventCount + 1)) (hf : first ≤ j.castSucc),
      ∀ z ∈ U n, ∀ A : RicciFlow.Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
        (Fin.le_last first) z,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ), c n ≤ t →
      q n < ((H n).toHistory.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (Fin.le_last _)) →
      ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z →
      |derivWithin (fun v => ((H n).toHistory.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (Fin.le_last _))) (Iic t) t| ≤
        C * ((H n).toHistory.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (Fin.le_last _)) ^ 2)
    (_ : ∀ n, ∀ y ∈ U n,
      ∀ t ∈ Ioo ((H n).time (Fin.last (H n).eventCount)) (s n), c n ≤ t →
      q n < (G n).flow.scalar t y → ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (_ : ∀ n, ∀ j : Fin (H n).eventCount,
      RicciFlow.Perelman.PhiAlmostNonnegative ((H n).toHistory.event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (c n)) Phi)
    (_ : ∀ n, RicciFlow.Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (Fin.last (H n).eventCount)) (s n) ∩ Ici (c n)) Phi)
    {rho : ℝ}
    (_ : ∀ n, ∀ y ∈ riemannianBallOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) rho, y.val ∈ U n)
    (_ : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ first : Fin ((H n).eventCount + 1),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H n).toHistory first (Fin.last (H n).eventCount)
              (Fin.le_last first) y.val)) ∧
          (H n).time first ≤ s n - θ / Q n)
    {κ σ₀ : ℝ} (σ : ℕ → ℝ) (_ : 0 < κ) (_ : 0 < σ₀)
    (_ : ∀ n, σ₀ ≤ σ n * Real.sqrt (Q n))
    (_ : ∀ n (t : ℝ) (ht : (H n).horizon < t) (hts : t < s n), c n ≤ t →
      let A := (H n).extendHorizon t ht.le
        ((G n).closedPrefix t ((H n).time_le_horizon.trans_lt ht) hts) (hinit n)
      let time : Icc (0 : ℝ) A.horizon := ⟨t, (H n).horizon_nonneg.trans ht.le, le_rfl⟩
      ∀ z ∈ U n, ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z →
      ∀ (y : (A.toHistory.stageAt time).Carrier), HEq y z →
      ∀ (b : ℝ), 0 < b → b ≤ σ n →
        A.toHistory.isParabolicallyRmControlledBall time y b →
          ENNReal.ofReal κ * ENNReal.ofReal b ^ 3 ≤
            riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (A.toHistory.stageAt time).Carrier
              (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
              (riemannianBallOf (A.toHistory.stageMetric (A.toHistory.activeStage time) time)
                y b)),
    ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ J : ℝ, 0 ≤ J →
      ∃ a κ' : ℝ, 0 < a ∧ 0 < κ' ∧ r + a ≤ R ∧ a ^ 4 * J ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) r,
        ENNReal.ofReal (κ' * a ^ 3) ≤ riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G n).terminalRegularOpen
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric)
          (riemannianBallOf (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric)
            y a)

def TerminalTraceCompactness : Prop :=
  ∀
    (Phi : ℝ → ℝ) (_ : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → RicciFlow.EventData.ObservedHistory.{u})
    (last : ∀ n, Fin ((H n).eventCount + 1))
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (last n)).IncomingSlab ((H n).time (last n)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (_ : ∀ n, (G n).flow.metric ((H n).time (last n)) = (H n).initialMetric (last n))
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (Rtop : ∀ n, ((H n).stage (last n)).Carrier → ℝ)
    (_ : ∀ n (y : (G n).terminalRegularOpen), metricScalarAt (L n).metric y = Rtop n y.val)
    (_ : ∀ n, 0 < q n) (_ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (U : ∀ n, Set ((H n).stage (last n)).Carrier) (a : ℕ → ℝ)
    (_ : ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, β ≤ Q n * (s n - a n))
    (_ : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
      ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last n,
      ∀ z ∈ U n, ∀ A : RicciFlow.Surgery.Topology.BackwardPointTrace (H n) first (last n) hle z,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ), a n ≤ t →
      q n < ((H n).event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (_ : ∀ n, ∀ y ∈ U n,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), a n ≤ t → q n < (G n).flow.scalar t y →
      ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (_ : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      RicciFlow.Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (a n)) Phi)
    (_ : ∀ n, RicciFlow.Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n) ∩ Ici (a n)) Phi)
    {rho : ℝ} (_ : 0 < rho)
    (_ : ∀ n, ∀ y ∈ riemannianBallOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) rho, y.val ∈ U n)
    (_ : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H n) first (last n) hle y.val)) ∧
          (H n).time first ≤ s n - θ / Q n)
    (_ : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf
        (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) r,
        ENNReal.ofReal (κ * a ^ 3) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (G n).terminalRegularOpen
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric)
            (riemannianBallOf (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric)
              y a)),
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (r : ℕ → ℝ), (∀ n, 0 < r n ∧ r n < rho) ∧ Tendsto r atTop (𝓝 rho) ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (F : Convergence.PointedRiemannianConvergenceMaps X.connectedComponent P f),
        let U := fun i => connectedComponentOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (X.obj i).basepoint
        let hp := fun i => (mem_connectedComponent : (X.obj i).basepoint ∈ U i)
        let F' := F.liftTargetOpen U hp
        ∃ M : Convergence.MetricConvergenceData F',
        (∀ n, M.domain n = CanonicalMetricCompactness.canonicalSourceData F' n) ∧
        (∀ z : P.M, riemannianEDistOf P.metric P.basepoint z < ENNReal.ofReal rho) ∧
        (∀ R : ℝ, 0 ≤ R → R < rho → IsCompact (riemannianClosedBallOf P.metric P.basepoint R)) ∧
        (∀ n, riemannianClosedBallOf (X.obj (f n)).metric (X.obj (f n)).basepoint (r n) ⊆
          F'.target n) ∧
        ∀ eps : ℝ, 0 < eps → ∀ᶠ n in atTop, ∀ z ∈ F'.source n, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z,
          (1 - eps) * P.metric.inner z v v ≤
            (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ∧
          (X.obj (f n)).metric.inner (F'.map n z)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (F'.map n) z v) ≤
            (1 + eps) * P.metric.inner z v v

theorem pointedTerminalCompactness_of_cone_terminalTraceCompactness (hS1 : GuardedConeLeaf.{u})
    (hS2 : TerminalTraceCompactness.{u}) : PointedTerminalCompactness.{u} := by
  intro H time A G L hinit hs Ctime Cgrad q hq U a ha hderiv hfinal hgradient x hQ hqQ hQa Rad hU
    htrace hfailure Phi hPhi hpinch hpinchFinal κ σ₀ σ hκ hσ₀ hσQ htested
  let Q : ℕ → ℝ := fun i => (A i).flow.scalar (time i) (x i).val
  choose c' hac' hc' hg' using fun i => exists_guard_window.{u} (A i) (q i) Ctime (a i) (ha i)
  have hgr' : ∀ i, ∀ y ∈ U i, ∀ t ∈ Ioo ((H i).time (Fin.last (H i).eventCount)) (time i),
      c' i ≤ t → q i < (G i).flow.scalar t y → ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
        |RicciFlow.Evolution.Curvature.scalarDifferential (G i).flow t y v| ≤
          Cgrad * (G i).flow.scalar t y * Real.sqrt ((G i).flow.scalar t y) *
            Real.sqrt (((G i).flow.metric t).inner y v v) :=
    fun i y hy t ht hct hqt v =>
      hgradient i y hy t ht ((hac' i).trans hct) hqt (hg' i y t hct ht.2.le) v
  have hQpos : ∀ i, 0 < Q i :=
    fun i => zero_lt_one.trans_le (hQ i)
  obtain ⟨R₀, hR₀, hR₀Rad, hfail₀⟩ := hfailure
  have hUt : ∀ i, ∀ᶠ t in 𝓝[<] time i, riemannianBallOf ((G i).flow.metric t) (x i).val
      (2 * (RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
        Real.sqrt (2 * Q i))) ⊆ U i := by
    intro i
    have hlpr := RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius_pos Cgrad.coe_nonneg
    have hlpr' := RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius_le Cgrad.coe_nonneg
    have hsQ : 0 < Real.sqrt (Q i) :=
      Real.sqrt_pos.mpr (hQpos i)
    have hs2 : Real.sqrt (Q i) ≤
        Real.sqrt (2 * Q i) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_left (hQpos i).le (by norm_num))
    have h1 := div_le_div_of_nonneg_left hlpr.le hsQ hs2
    have h2 : Real.sqrt (Q i) *
        (RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
          Real.sqrt (Q i)) =
        RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad :=
      mul_div_cancel₀ _ hsQ.ne'
    have h3 := mul_le_mul_of_nonneg_left h1 hsQ.le
    have hrad : Real.sqrt (Q i) *
        (2 * (2 * (RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
          Real.sqrt (2 * Q i)))) ≤ Rad := by
      calc
        _ = 4 * (Real.sqrt (Q i) *
            (RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
              Real.sqrt (2 * Q i))) := by ring
        _ ≤ 4 * RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad :=
          mul_le_mul_of_nonneg_left (h3.trans_eq h2) (by norm_num)
        _ ≤ 2 := by linarith only [hlpr']
        _ ≤ R₀ + 2 := le_add_of_nonneg_left hR₀.le
        _ ≤ Rad := hR₀Rad
    have hρ : 0 < 2 * (RicciFlow.Perelman.CanonicalNeighborhood.localPropagationRadius Cgrad /
        Real.sqrt (2 * Q i)) :=
      mul_pos (by norm_num) (div_pos hlpr (hsQ.trans_le hs2))
    exact (A i).eventually_moving_ball_subset_of_terminal_ball (U i) (x i).val hρ
      (RicciFlow.LongTime.endpoint_ball_subset_of_scaled_limit_ball.{u} (A i) (hQpos i) (x i) (U i) hrad (hU i))
  obtain ⟨rho, ind, htail⟩ :=
    RicciFlow.LongTime.Local.exists_terminal_scalar_escape_radius_of_derivative_bounds_window.{u}
      (fun i => (H i).stage (Fin.last (H i).eventCount))
      (fun i => (H i).time (Fin.last (H i).eventCount)) time G L x
      (fun i => Q i) hQpos Cgrad q hqQ U c' hc' hgr' hUt
      (fun i => (RicciFlow.LongTime.endpoint_scalar_eq_limit.{u} (A i) (x i)).le) ⟨R₀, hR₀, hfail₀⟩
  have hrho := htail.1
  have hind := htail.2.1
  have hinner := htail.2.2.1
  obtain ⟨z, hz⟩ := htail.2.2.2
  have hfinite := hz.1
  have hdist := hz.2.1
  have hscalarEscape := hz.2.2
  have hrhoR : rho ≤ R₀ := by
    by_contra hlt
    have hlt : R₀ < rho := lt_of_not_ge hlt
    obtain ⟨B, hB⟩ := hinner ((R₀ + rho) / 2)
      (by linarith only [hR₀, hlt]) (by linarith only [hlt])
    apply hfail₀
    refine ⟨B, hB.mono fun i hi y hy => hi.2 y ?_⟩
    exact (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hlt]))).le
  have hUrho : ∀ i, ∀ y ∈ riemannianBallOf
      (scaleMetric (Q i) (zero_lt_one.trans_le (hQ i))
        (L i).metric) (x i) rho, y.val ∈ U i :=
    fun i y hy => hU i y (DifferentialGeometry.riemannianBallOf_mono _ _
      (by linarith only [hrhoR, hR₀Rad]) hy)
  have hbuf : ∀ R : ℝ, 0 < R → R < rho → ∃ r Amax θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * Ctime * (Amax * θ) ≤ 1 ∧
      ∀ᶠ i in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q i) (hQpos i) (L i).metric)
            (x i) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q i) (hQpos i) (L i).metric)
            (x i) (R + r),
          metricScalarAt (L i).metric y ≤ 2 * (Amax * Q i)) ∧
        ∃ first : Fin ((H i).eventCount + 1),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q i) (hQpos i) (L i).metric)
              (x i) (R + r),
            Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H i).toHistory first (Fin.last (H i).eventCount)
              (Fin.le_last first) y.val)) ∧
          (H i).time first ≤ time i - θ / Q i := by
    intro R hR hRrho
    let r := (rho - R) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hRrho)
    have hRr : R + r < rho := by dsimp [r]; linarith only [hRrho]
    obtain ⟨B, hB⟩ := hinner (R + r) (add_pos hR hr) hRr
    let Amax := max 1 B
    have hAmax : 1 ≤ Amax := le_max_left _ _
    have hApos : 0 < Amax := zero_lt_one.trans_le hAmax
    have hBA : B ≤ Amax := le_max_right _ _
    obtain ⟨B', hB'⟩ := hinner (R + r + r / 2) (add_pos (add_pos hR hr) (half_pos hr))
      (by dsimp only [r]; linarith only [hRrho])
    obtain ⟨θ₀, hθ₀, htr⟩ := htrace (R + r) (r / 2) (max 1 B') (add_pos hR hr) (half_pos hr)
      (hB'.mono fun i hi y hy => by
        have hb := (div_le_iff₀ (hQpos i)).mp (hi.2 y hy)
        exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right 1 B') (hQpos i).le))
    let θ := min θ₀ (1 / (6 * ((Ctime : ℝ) + 1) * Amax))
    have hdenpos : 0 < 6 * ((Ctime : ℝ) + 1) * Amax :=
      mul_pos (mul_pos (by norm_num)
        (add_pos_of_nonneg_of_pos Ctime.coe_nonneg zero_lt_one)) hApos
    have hθ : 0 < θ := lt_min hθ₀ (div_pos zero_lt_one hdenpos)
    have hθθ₀ : θ ≤ θ₀ := min_le_left _ _
    have hθbudget : θ * (6 * ((Ctime : ℝ) + 1) * Amax) ≤ 1 :=
      (le_div_iff₀ hdenpos).mp (min_le_right _ _)
    have hbudget : 6 * (Ctime : ℝ) * (Amax * θ) ≤ 1 := by
      calc
        _ ≤ 6 * ((Ctime : ℝ) + 1) * (Amax * θ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num))
            (mul_nonneg hApos.le hθ.le)
        _ = θ * (6 * ((Ctime : ℝ) + 1) * Amax) := by ring
        _ ≤ 1 := hθbudget
    refine ⟨r, Amax, θ, hr, hRr, hAmax, hθ, hbudget, ?_⟩
    filter_upwards [hB, htr] with i hi hti
    obtain ⟨first, hfirst, htrf⟩ := hti
    refine ⟨hi.1, ?_, first, htrf, ?_⟩
    · intro y hy
      have hb := (div_le_iff₀ (hQpos i)).mp (hi.2 y hy)
      exact (hb.trans (mul_le_mul_of_nonneg_right hBA (hQpos i).le)).trans
        (le_mul_of_one_le_left (mul_nonneg hApos.le (hQpos i).le) (by norm_num))
    · have hdiv : θ / Q i ≤
          θ₀ / Q i :=
        div_le_div_of_nonneg_right hθθ₀ (hQpos i).le
      exact hfirst.trans (sub_le_sub_left hdiv _)
  have hbufR : ∀ R : ℝ, 0 < R → R < rho → ∃ r Amax θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ Amax ∧ 0 < θ ∧ 6 * Ctime * (Amax * θ) ≤ 1 ∧
      ∀ᶠ i in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q (ind i))
            (hQpos (ind i)) (L (ind i)).metric) (x (ind i)) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q (ind i))
            (hQpos (ind i)) (L (ind i)).metric) (x (ind i)) (R + r),
          metricScalarAt (L (ind i)).metric y ≤
            2 * (Amax * Q (ind i))) ∧
        ∃ first : Fin ((H (ind i)).eventCount + 1),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q (ind i))
              (hQpos (ind i)) (L (ind i)).metric) (x (ind i)) (R + r),
            Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H (ind i)).toHistory first
              (Fin.last (H (ind i)).eventCount) (Fin.le_last first) y.val)) ∧
          (H (ind i)).time first ≤
            time (ind i) - θ / Q (ind i) := by
    intro R hR hRrho
    obtain ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, hb⟩ := hbuf R hR hRrho
    exact ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, hind.tendsto_atTop.eventually hb⟩
  have hvol :=
    hS1
    Phi hPhi (fun i => H (ind i)) (fun i => time (ind i))
    (fun i => G (ind i)) (fun i => L (ind i)) (fun i => hinit (ind i))
    (fun i => hs (ind i)) (fun i => x (ind i)) (fun i => q (ind i))
    (fun i => Q (ind i))
    (fun i => (A (ind i)).flow.scalar (time (ind i)))
    (fun i y => RicciFlow.LongTime.endpoint_scalar_eq_limit (A (ind i)) y) (fun i => hq (ind i))
    (fun i => hqQ (ind i)) (fun i => hQ (ind i)) (fun i => U (ind i)) (fun i => a (ind i))
    (@DifferentialGeometry.Analysis.exists_pos_eventually_le_comp_of_tendsto_atTop (fun n => Q n * (time n - a n)) ind hQa hind.tendsto_atTop)
    (fun i j => hderiv (ind i) j) (fun i => hfinal (ind i))
    (fun i => hpinch (ind i)) (fun i => hpinchFinal (ind i)) (fun i => hUrho (ind i)) hbufR
    (fun i => σ (ind i)) hκ hσ₀ (fun i => hσQ (ind i)) (fun i => htested (ind i))
    (C := Ctime) (rho := rho) (κ := κ) (σ₀ := σ₀)
  refine ⟨rho, hrho, (add_le_add hrhoR (le_refl (2 : ℝ))).trans hR₀Rad, ind, hind, z, ?_⟩
  dsimp only
  have hconv :=
    hS2
      Phi hPhi (fun i => (H (ind i)).toHistory) (fun i => Fin.last (H (ind i)).eventCount)
      (fun i => time (ind i)) (fun i => G (ind i)) (fun i => L (ind i))
      (fun i => hinit (ind i)) (fun i => x (ind i)) (fun i => q (ind i))
      (fun i => Q (ind i))
      (fun i => (A (ind i)).flow.scalar (time (ind i)))
      (fun i y => RicciFlow.LongTime.endpoint_scalar_eq_limit (A (ind i)) y) (fun i => hq (ind i))
      (fun i => hqQ (ind i)) (fun i => hQ (ind i)) (fun i => U (ind i)) (fun i => a (ind i))
      (@DifferentialGeometry.Analysis.exists_pos_eventually_le_comp_of_tendsto_atTop (fun n => Q n * (time n - a n)) ind hQa hind.tendsto_atTop)
      (fun i j first _ hf _ => hderiv (ind i) j first hf) (fun i => hfinal (ind i))
      (fun i j _ => hpinch (ind i) j) (fun i => hpinchFinal (ind i)) hrho
      (fun i => hUrho (ind i)) (by
        intro R hR hRrho
        obtain ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, hb⟩ := hbufR R hR hRrho
        refine ⟨r, Amax, θ, hrr, hrrho, hAmax, hθ, hbudget, ?_⟩
        filter_upwards [hb] with i hi
        obtain ⟨first, htrace, hstart⟩ := hi.2.2
        exact ⟨hi.1, hi.2.1, first, Fin.le_last first, htrace, hstart⟩) hvol
      (C := Ctime) (rho := rho)
  dsimp only at hconv
  obtain ⟨f, hf, r, hr, hrlim, P, F, hrest⟩ := hconv
  obtain ⟨M, hM⟩ := hrest
  have hcanonicalDomain := hM.1
  have hradial := hM.2.1
  have hcompact := hM.2.2.1
  have hcapture := hM.2.2.2.1
  have hmetric := hM.2.2.2.2
  have hscalarOne : metricScalarAt P.metric P.basepoint = 1 :=
    DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.pointedScalar_base_eq_of_metricCG_canonical_domains M
      hcanonicalDomain (by
        intro n
        change metricScalarAt (scaleMetric
          (Q (ind (f n)))
          (hQpos (ind (f n))) (L (ind (f n))).metric) (x (ind (f n))) = 1
        rw [metricScalarAt_scaleMetric, RicciFlow.LongTime.endpoint_scalar_eq_limit, inv_mul_cancel₀]
        exact (hQpos (ind (f n))).ne')
  exact ⟨f, hf, r, hr, hrlim, P, F, M, hscalarOne, hcanonicalDomain, hradial, hcompact,
    hcapture, hmetric, fun n => hfinite (f n), hdist.comp hf.tendsto_atTop,
    hscalarEscape.comp hf.tendsto_atTop⟩

theorem guardedShortTimeScalarBound_of_guardedCone_terminalTraceCompactness_terminalConeExclusion (hS1 : GuardedConeLeaf.{u})
    (hS2 : TerminalTraceCompactness.{u}) (hT4 : TerminalConeExclusion.{u}) {θ : ℝ} (hθ : 0 < θ) :
    GuardedShortTimeScalarBound.{u} θ :=
  guardedShortTimeScalarBound_of_pointedTerminalCompactness_terminalConeExclusion.{u} (pointedTerminalCompactness_of_cone_terminalTraceCompactness.{u} hS1 hS2) hT4 hθ

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem
    _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_normalized_curvature_derivative_bounds_of_buffered_backward_traces
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    {a r A θ : ℝ} {C : ℝ≥0} (ha : 0 ≤ a) (hr : 0 < r) (hA : 1 ≤ A)
    (hθ : 0 < θ) (htime : 6 * C * (A * θ) ≤ 1) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
    ∀ (H : RicciFlow.EventData.ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
      {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric),
    G.flow.metric (H.time last) = H.initialMetric last →
    ∀ (x : G.terminalRegularOpen) {q Q : ℝ}, 0 < q → q ≤ Q → ∀ hQ : 1 ≤ Q,
    IsCompact
      (riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x (a + r)) →
    ∀ U : Set (H.stage last).Carrier,
    (∀ y ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x (a + r),
      y.val ∈ U) →
    (∀ j : Fin H.eventCount, ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last,
      ∀ z ∈ U, ∀ A : RicciFlow.Surgery.Topology.BackwardPointTrace H first last hle z,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ), s - θ / Q ≤ t →
      q < (H.event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2) →
    (∀ y ∈ U, ∀ t ∈ Ioo (H.time last) s, s - θ / Q ≤ t → q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      RicciFlow.Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ) ∩ Ici (s - θ / Q)) Phi) →
    RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s ∩ Ici (s - θ / Q)) Phi →
    (∀ y ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x (a + r),
      metricScalarAt L.metric y ≤ 2 * (A * Q)) →
    (∀ y ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x (a + r),
      Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace H first last hle y.val)) →
    H.time first ≤ s - θ / Q →
    ∀ m : ℕ, ∀ y ∈ riemannianClosedBallOf (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) x a,
      CurvatureOperator.Derivatives.curvDerivNorm m (scaleMetric Q (zero_lt_one.trans_le hQ) L.metric) y ≤ B m := by
  let K := 4 * Real.sqrt 3 * (1 + Phi 4 + Phi 0)
  let B := fun m => (RicciFlow.shiLocalUniformBound 3 m (K * (A * θ / 4))
    (((r * Real.sqrt A / 2) / (4 * Real.exp (9 * K * (A * θ)))) * Real.sqrt K /
      (4 * Real.exp (9 * K * (A * θ / 4)))) * K / Real.sqrt (A * θ / 4) ^ m) *
        (A * Real.sqrt A ^ m)
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hK : 0 < K := by dsimp only [K]; positivity [hPhi.pos 4, hPhi.pos 0]
  refine ⟨B, ?_, ?_⟩
  · intro m
    exact mul_nonneg (div_nonneg (mul_nonneg (RicciFlow.shiLocalUniformBound_nonneg _ _ _ _) hK.le)
      (by positivity)) (by positivity)
  intro H first last hle s G L hinit x q Q hq hqQ hQ hcompact U hKU hderiv hfinal hpinch hpinchFinal
    hscalar htrace hstart m y hy
  have hQp : 0 < Q := zero_lt_one.trans_le hQ
  have hAQ : 1 ≤ A * Q := hQ.trans (le_mul_of_one_le_left hQp.le hA)
  have hqAQ : q ≤ A * Q := hqQ.trans (le_mul_of_one_le_left hQp.le hA)
  have hradius (b : ℝ) : b * Real.sqrt A / Real.sqrt (A * Q) = b / Real.sqrt Q := by
    rw [Real.sqrt_mul hAp.le]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hAp)]
  have hball (b : ℝ) : riemannianClosedBallOf (scaleMetric Q hQp L.metric) x b =
      riemannianClosedBallOf L.metric x (b / Real.sqrt Q) := by
    conv_lhs => rw [show b = Real.sqrt Q * (b / Real.sqrt Q) by field_simp]
    exact riemannianClosedBallOf_scaleMetric Q hQp L.metric x _
  have houter :
      (a * Real.sqrt A + r * Real.sqrt A) / Real.sqrt (A * Q) = (a + r) / Real.sqrt Q := by
    rw [← add_mul, hradius]
  have ht : A * θ / (A * Q) = θ / Q := by field_simp
  have hKUL : ∀ y ∈ riemannianClosedBallOf L.metric x
      ((a * Real.sqrt A + r * Real.sqrt A) / Real.sqrt (A * Q)), y.val ∈ U := by
    rw [houter, ← hball]; exact hKU
  have hbound :=
    H.curvDerivNorm_scaleMetric_terminal_le_on_closedBall_of_backwardPointTrace_window
    first last hle G L hinit x (mul_nonneg ha (Real.sqrt_nonneg _))
    (mul_pos hr (Real.sqrt_pos.mpr hAp)) hq hqAQ hAQ (mul_pos hAp hθ)
    (by rw [houter, ← hball]; exact hcompact) U hKUL hPhi
    (fun j hf hl z hz A' t ht' hct => hderiv j hf hl z hz A' t ht' (by rw [ht] at hct; exact hct))
    (fun y hy t ht' hct => hfinal y.val (hKUL y hy) t ht' (by rw [ht] at hct; exact hct))
    (fun j hf hl => by rw [ht]; exact hpinch j hf hl) (by rw [ht]; exact hpinchFinal)
    (by simpa only [houter, ← hball] using hscalar)
    (by simpa only [houter, ← hball] using htrace) (by simpa only [ht] using hstart) htime y
      (by rw [hradius, ← hball]; exact hy) m
  have hmetric : scaleMetric (A * Q) (zero_lt_one.trans_le hAQ) L.metric =
      scaleMetric A hAp (scaleMetric Q hQp L.metric) := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    simp only [scaleMetric_inner]
    ring
  rw [hmetric, CurvatureOperator.Derivatives.curvDerivNorm_scaleMetric] at hbound
  exact (div_le_iff₀ (by positivity : 0 < A * Real.sqrt A ^ m)).mp hbound

theorem
    _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_terminal_normalized_inner_ball_curvature_derivative_bounds_guarded
    (Phi : ℝ → ℝ) (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi) {C : ℝ≥0}
    (H : ℕ → RicciFlow.EventData.ObservedHistory.{u})
    (last : ∀ n, Fin ((H n).eventCount + 1))
    (s : ℕ → ℝ)
    (G : ∀ n, ((H n).stage (last n)).IncomingSlab ((H n).time (last n)) (s n))
    (L : ∀ n, (G n).TerminalLimitMetric)
    (hinit : ∀ n, (G n).flow.metric ((H n).time (last n)) = (H n).initialMetric (last n))
    (x : ∀ n, (G n).terminalRegularOpen) (q Q : ℕ → ℝ)
    (Rtop : ∀ n, ((H n).stage (last n)).Carrier → ℝ)
    (hRtop : ∀ n (y : (G n).terminalRegularOpen), metricScalarAt (L n).metric y = Rtop n y.val)
    (hq : ∀ n, 0 < q n) (hqQ : ∀ n, q n ≤ Q n) (hQ : ∀ n, 1 ≤ Q n)
    (U : ∀ n, Set ((H n).stage (last n)).Carrier) (a : ℕ → ℝ)
    (hQa : ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop, β ≤ Q n * (s n - a n))
    (hderiv : ∀ n, ∀ j : Fin (H n).eventCount,
      ∀ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
      ∀ hf : first ≤ j.castSucc, ∀ hl : j.succ ≤ last n,
      ∀ z ∈ U n, ∀ A : RicciFlow.Surgery.Topology.BackwardPointTrace (H n) first (last n) hle z,
      ∀ t ∈ Ioo ((H n).time j.castSucc) ((H n).time j.succ), a n ≤ t →
      q n < ((H n).event j).incoming.flow.scalar t
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) →
      ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z →
      |derivWithin (fun v => ((H n).event j).incoming.flow.scalar v
        (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl))) (Iic t) t| ≤
        C * ((H n).event j).incoming.flow.scalar t
          (A.point j.castSucc hf (j.castSucc_lt_succ.le.trans hl)) ^ 2)
    (hfinal : ∀ n, ∀ y ∈ U n,
      ∀ t ∈ Ioo ((H n).time (last n)) (s n), a n ≤ t → q n < (G n).flow.scalar t y →
      ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t y →
      |derivWithin (fun v => (G n).flow.scalar v y) (Iic t) t| ≤ C * (G n).flow.scalar t y ^ 2)
    (hpinch : ∀ n, ∀ j : Fin (H n).eventCount, j.succ ≤ last n →
      RicciFlow.Perelman.PhiAlmostNonnegative ((H n).event j).incoming.flow
        (Ico ((H n).time j.castSucc) ((H n).time j.succ) ∩ Ici (a n)) Phi)
    (hpinchFinal : ∀ n, RicciFlow.Perelman.PhiAlmostNonnegative (G n).flow
      (Ico ((H n).time (last n)) (s n) ∩ Ici (a n)) Phi)
    {rho : ℝ}
    (hU : ∀ n, ∀ y ∈ riemannianBallOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) rho, y.val ∈ U n)
    (hbuffer : ∀ R : ℝ, 0 < R → R < rho → ∃ r A θ : ℝ,
      0 < r ∧ R + r < rho ∧ 1 ≤ A ∧ 0 < θ ∧ 6 * C * (A * θ) ≤ 1 ∧
      ∀ᶠ n in atTop,
        IsCompact (riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r)) ∧
        (∀ y ∈ riemannianClosedBallOf
          (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
          metricScalarAt (L n).metric y ≤ 2 * (A * Q n)) ∧
        ∃ (first : Fin ((H n).eventCount + 1)) (hle : first ≤ last n),
          (∀ y ∈ riemannianClosedBallOf
            (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r),
            Nonempty (RicciFlow.Surgery.Topology.BackwardPointTrace (H n) first (last n) hle y.val)) ∧
          (H n).time first ≤ s n - θ / Q n) :
    let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
    ∀ R : ℝ, 0 < R → R < rho → ∀ p : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ n in atTop, Compactness.CheegerGromov.NormalCoordinates.Metric.LocalJetBounds.HasLocalCurvDerivBound (X.obj n) (X.obj n).basepoint R p B := by
  dsimp only
  intro R hR hRrho p
  obtain ⟨β, hβ, hQaβ⟩ := hQa
  obtain ⟨r, A, θ₁, hr, hRr, hA, hθ₁, htime₁, hbuf⟩ := hbuffer R hR hRrho
  obtain ⟨θ, hθ, hθθ₁, hθβ⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ θ₁ ∧ θ ≤ β :=
    ⟨min θ₁ β, lt_min hθ₁ hβ, min_le_left _ _, min_le_right _ _⟩
  have htime : 6 * C * (A * θ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθθ₁ (zero_le_one.trans hA))
      (by positivity)).trans htime₁
  obtain ⟨B, hB, hbound⟩ :=
    RicciFlow.EventData.ObservedHistory.exists_normalized_curvature_derivative_bounds_of_buffered_backward_traces
    Phi hPhi hR.le hr hA hθ htime
  refine ⟨B p, hB p, ?_⟩
  filter_upwards [hbuf, hQaβ] with n hn hθn
  intro y hy
  obtain ⟨first, hle, htrace, hstart₁⟩ := hn.2.2
  have hQn : 0 < Q n := zero_lt_one.trans_le (hQ n)
  have hstart : (H n).time first ≤ s n - θ / Q n :=
    hstart₁.trans (by linarith [div_le_div_of_nonneg_right hθθ₁ hQn.le])
  have hwn : a n ≤ s n - θ / Q n := DifferentialGeometry.Analysis.le_sub_div_of_le_of_le_mul_sub hQn hθβ hθn
  have hsub : Ici (s n - θ / Q n) ⊆ Ici (a n) := Ici_subset_Ici.mpr hwn
  have hQ1 := hQ n
  have hMc : (C : ℝ) * (2 * (A * Q n)) * (θ / Q n) ≤ 1 / 2 := by
    have h1 : (C : ℝ) * (2 * (A * Q n)) * (θ / Q n) =
        2 * ((C : ℝ) * (A * θ)) * (Q n / Q n) := by ring
    rw [h1, div_self hQn.ne', mul_one]
    nlinarith [htime]
  have hqM : q n ≤ 2 * (A * Q n) := by
    nlinarith [hqQ n, mul_le_mul_of_nonneg_right hA (zero_le_one.trans hQ1)]
  let U' : Set ((H n).stage (last n)).Carrier := {z | z ∈ U n ∧ Rtop n z ≤ 2 * (A * Q n)}
  have hgd : ∀ z ∈ U', ∀ t, t ≤ s n → s n - θ / Q n ≤ t →
      ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z :=
    fun z hz t hts hst => scalarBackwardTimeGuard_of_scalar_ceiling C.coe_nonneg hz.2 hqM hts hst hMc
  have hlast : ∀ j : Fin (H n).eventCount, j.succ ≤ last n → (H n).time j.succ ≤ s n :=
    fun j hl => ((H n).time_strictMono.monotone hl).trans (G n).lt.le
  have hcov : ∀ y ∈ riemannianClosedBallOf
      (scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric) (x n) (R + r), y.val ∈ U' := by
    intro y hy
    refine ⟨hU n y
      (riemannianClosedBallOf_subset_riemannianBallOf_of_lt _ _ hRr (hR.trans hRrho) hy), ?_⟩
    rw [← hRtop n y]
    exact hn.2.1 y hy
  exact hbound (H n) first (last n) hle (G n) (L n) (hinit n) (x n)
    (hq n) (hqQ n) (hQ n) hn.1 U' hcov
    (fun j hf hl z hz A t ht hct hqt => hderiv n j first hle hf hl z hz.1 A t ht (hwn.trans hct)
      hqt (hgd z hz t (ht.2.le.trans (hlast j hl)) hct))
    (fun y hy t ht hct hqt => hfinal n y hy.1 t ht (hwn.trans hct) hqt
      (hgd y hy t ht.2.le hct))
    (fun j _ hj => RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinch n j hj)
      (inter_subset_inter_right _ hsub))
    (RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinchFinal n)
      (inter_subset_inter_right _ hsub)) hn.2.1
    htrace hstart p y hy

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.terminalTraceCompactness : TerminalTraceCompactness.{u} := by
  intro Phi hPhi C H last s G L hinit x q Q Rtop hRtop hq hqQ hQ U a hQa hderiv hfinal hpinch
    hpinchFinal rho hrho hU hbuffer hvol
  dsimp only
  let X : PointedRiemannianSeq.{u, 0, 0} DifferentialGeometry.Topology.Manifold.Background.ThreeModel :=
      { obj := fun n =>
          { M := (G n).terminalRegularOpen
            basepoint := x n
            metric := scaleMetric (Q n) (zero_lt_one.trans_le (hQ n)) (L n).metric } }
  have hcompact : ∀ R : ℝ, 0 < R → R < rho → ∀ᶠ n in atTop,
      IsCompact (riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint R) := by
    intro R hR hRrho
    obtain ⟨r, A, θ, hr, _, _, _, _, hbuf⟩ := hbuffer R hR hRrho
    filter_upwards [hbuf] with n hn
    exact hn.1.of_isClosed_subset
      (isClosed_le
        (Comparison.Distance.continuous_riemannianEDist (X.obj n).metric (X.obj n).basepoint)
        continuous_const) (riemannianClosedBallOf_mono _ _ (by linarith))
  have hjets :=
    RicciFlow.EventData.ObservedHistory.exists_terminal_normalized_inner_ball_curvature_derivative_bounds_guarded
    Phi hPhi H last s G L hinit x q Q Rtop hRtop hq hqQ hQ U a hQa hderiv hfinal hpinch
    hpinchFinal hU hbuffer
  have hvolX : ∀ r R : ℝ, 0 < r → r < R → R < rho → ∀ C : ℝ, 0 ≤ C →
      ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ r + a ≤ R ∧ a ^ 4 * C ^ 2 ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ y ∈ riemannianClosedBallOf (X.obj n).metric (X.obj n).basepoint r,
        ENNReal.ofReal (κ * a ^ Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ≤
          Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (X.obj n).M (X.obj n).metric
            (riemannianBallOf (X.obj n).metric y a) := by
    simpa only [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, finrank_euclideanSpace, Fintype.card_fin] using hvol
  exact exists_pointed_convergence_with_uniform_metric_bounds_on_base_components
    X hrho hcompact hjets hvolX

end ObservedHistory

theorem guardedShortTimeScalarBound_of_guardedCone_terminalConeExclusion (hS1 : GuardedConeLeaf.{u})
    (hT4 : TerminalConeExclusion.{u}) {θ : ℝ} (hθ : 0 < θ) : GuardedShortTimeScalarBound.{u} θ :=
  guardedShortTimeScalarBound_of_guardedCone_terminalTraceCompactness_terminalConeExclusion hS1 RicciFlow.EventData.ObservedHistory.terminalTraceCompactness hT4 hθ

open RicciFlow.EventData.ObservedHistory in
theorem guardedConeLeaf : GuardedConeLeaf.{u} := by
  intro Phi hPhi C H s G L hinit hs x q Q Rtop hRtop hq hqQ hQ U c hQc hderiv hfinal hpinch
    hpinchFinal rho hU hbuffer κ σ₀ σ hκ hσ₀ hσQ htested r R hr hrR hRrho J hJ
  obtain ⟨β, hβ, hQcβ⟩ := hQc
  obtain ⟨b, A, θ1, hb, hbr, hA, hθ1, hbudget1, hbuf⟩ := hbuffer r hr (hrR.trans hRrho)
  obtain ⟨θ0, hθ0, hθ01, hθ0β⟩ : ∃ θ0 : ℝ, 0 < θ0 ∧ θ0 ≤ θ1 ∧ θ0 ≤ β :=
    ⟨min θ1 β, lt_min hθ1 hβ, min_le_left _ _, min_le_right _ _⟩
  have hbudget : 6 * C * (A * θ0) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ01 (zero_le_one.trans hA))
      (by positivity)).trans hbudget1
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hAp
  have hgap : 0 < R - r := sub_pos.mpr hrR
  let a0 := min (b / 2) (min (R - r) (min σ₀ (min 1 (1 / (J + 1)))))
  have ha0 : 0 < a0 := by dsimp [a0]; positivity
  have ha0b : a0 ≤ b / 2 := min_le_left _ _
  have ha0R : a0 ≤ R - r := (min_le_right _ _).trans (min_le_left _ _)
  have ha0σ : a0 ≤ σ₀ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha01 : a0 ≤ 1 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have ha0J : a0 ≤ 1 / (J + 1) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  let θ := min (A * θ0) ((a0 * Real.sqrt A) ^ 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθA : θ ≤ A * θ0 := min_le_left _ _
  obtain ⟨α, hα, _, hαθ, hball⟩ :=
    exists_uniform_parabolically_controlled_incoming_terminal_ball_radius_window
      hPhi hθ
  have hαa0 : α ≤ a0 * Real.sqrt A := by
    have hh : α ^ 2 ≤ (a0 * Real.sqrt A) ^ 2 := hαθ.trans (min_le_right _ _)
    nlinarith only [hh, hα.le, mul_pos ha0 hsqrtA]
  let a := α / Real.sqrt A
  have ha : 0 < a := div_pos hα hsqrtA
  have haa0 : a ≤ a0 := (div_le_iff₀ hsqrtA).mpr hαa0
  have hab : a < b := (haa0.trans ha0b).trans_lt (by linarith only [hb])
  have haJ : a * (J + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (haa0.trans ha0J)
  have ha1 : a ≤ 1 := haa0.trans ha01
  have hasmall : a ^ 4 * J ^ 2 ≤ 1 := by
    have h1 : a ^ 2 ≤ a := by nlinarith only [ha.le, ha1]
    have h2 : a ^ 2 * J ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 hJ).trans (by linarith only [haJ, ha.le])
    have hh := pow_le_pow_left₀ (mul_nonneg (sq_nonneg a) hJ) h2 2
    nlinarith only [hh]
  refine ⟨a, κ, ha, hκ, by linarith only [haa0.trans ha0R], hasmall, ?_⟩
  filter_upwards [hbuf, hQcβ] with n hn hcn y hy
  obtain ⟨first, htrace, hstart1⟩ := hn.2.2
  have hQp : 0 < Q n := zero_lt_one.trans_le (hQ n)
  have hstart : (H n).time first ≤ s n - θ0 / Q n :=
    hstart1.trans (by linarith only [div_le_div_of_nonneg_right hθ01 hQp.le])
  have hAQ : 1 ≤ A * Q n := (hQ n).trans (le_mul_of_one_le_left hQp.le hA)
  have hsqrtQ : 0 < Real.sqrt (Q n) := Real.sqrt_pos.mpr hQp
  have hsub : riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)) ⊆
      riemannianClosedBallOf (scaleMetric (Q n) hQp (L n).metric) (x n) (r + b) := by
    have heq : riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)) =
        riemannianClosedBallOf (scaleMetric (Q n) hQp (L n).metric) y b := by
      rw [← riemannianClosedBallOf_scaleMetric (Q n) hQp]
      congr 1
      field_simp
    rw [heq]
    exact riemannianClosedBallOf_subset_of_add_radius_le _ hr.le hb.le le_rfl hy
  have hrho : 0 < rho := hr.trans (hrR.trans hRrho)
  have hyU : ∀ z ∈ riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)), z.val ∈ U n :=
    fun z hz => hU n z (riemannianClosedBallOf_subset_riemannianBallOf_of_lt _ _ hbr hrho (hsub hz))
  have hcompact : IsCompact (riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n))) :=
    hn.1.of_isClosed_subset
      (isClosed_le (Comparison.Distance.continuous_riemannianEDist (L n).metric y)
        continuous_const) hsub
  have hradius : α / Real.sqrt (A * Q n) = a / Real.sqrt (Q n) := by
    rw [Real.sqrt_mul hAp.le]
    dsimp [a]
    field_simp
  have hstart' : (H n).time first ≤ s n - θ / (A * Q n) := by
    have hh : θ / (A * Q n) ≤ θ0 / Q n := by
      have hh := div_le_div_of_nonneg_right hθA (mul_pos hAp hQp).le
      have heq : A * θ0 / (A * Q n) = θ0 / Q n := by field_simp
      rwa [heq] at hh
    linarith only [hstart, hh]
  have hwn : c n ≤ s n - θ / (A * Q n) := by
    have hθβ : θ / A ≤ β := (div_le_iff₀ hAp).mpr
      (hθA.trans ((mul_comm A θ0).trans_le (mul_le_mul_of_nonneg_right hθ0β hAp.le)))
    have h1 : θ ≤ Q n * (s n - c n) * A := (div_le_iff₀ hAp).mp (hθβ.trans hcn)
    have h2 : θ / (A * Q n) ≤ s n - c n := by
      rw [div_le_iff₀ (mul_pos hAp hQp)]
      calc θ ≤ Q n * (s n - c n) * A := h1
        _ = (s n - c n) * (A * Q n) := by ring
    linarith only [h2]
  have hIci : Ici (s n - θ / (A * Q n)) ⊆ Ici (c n) := Ici_subset_Ici.mpr hwn
  have hbudget' : 6 * C * θ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hθA (by positivity)).trans hbudget
  have hAQp : 0 < A * Q n := mul_pos hAp hQp
  have hMc : (C : ℝ) * (2 * (A * Q n)) * (θ / (A * Q n)) ≤ 1 / 2 := by
    have h1 : (C : ℝ) * (2 * (A * Q n)) * (θ / (A * Q n)) =
        2 * ((C : ℝ) * θ) * ((A * Q n) / (A * Q n)) := by ring
    rw [h1, div_self hAQp.ne', mul_one]
    linarith only [hbudget']
  have hqM : q n ≤ 2 * (A * Q n) := by
    have := le_mul_of_one_le_left hQp.le hA
    linarith only [this, hqQ n, hAQp]
  let U' : Set ((H n).stage (Fin.last (H n).eventCount)).Carrier :=
    {z | z ∈ U n ∧ Rtop n z ≤ 2 * (A * Q n)}
  have hgd : ∀ z ∈ U', ∀ t, t ≤ s n → s n - θ / (A * Q n) ≤ t →
      ScalarBackwardTimeGuard (Rtop n) (q n) C (s n) t z :=
    fun z hz t hts hst => scalarBackwardTimeGuard_of_scalar_ceiling C.coe_nonneg hz.2 hqM hts hst hMc
  have hjs : ∀ j : Fin (H n).eventCount, (H n).time j.succ ≤ s n :=
    fun j => ((H n).time_strictMono.monotone (Fin.le_last j.succ)).trans (G n).lt.le
  have hyU' : ∀ z ∈ riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n)),
      z.val ∈ U' := by
    intro z hz
    refine ⟨hyU z hz, ?_⟩
    rw [← hRtop n z]
    exact hn.2.1 z (hsub hz)
  obtain ⟨p, S, _, _, _, _, hslabs, hlast, B, _, hBRadius, hB, _, himage, _, _⟩ :=
    hball (H n).toHistory first (Fin.last (H n).eventCount) (Fin.le_last first) (G n) (L n) y
      hAQ (hinit n) (div_pos hb hsqrtQ) hcompact U' hyU' (hq n)
      ((hqQ n).trans (le_mul_of_one_le_left hQp.le hA))
      (fun j hf _ z hz B t ht hct hqt => hderiv n j first hf z hz.1 B t ht (hwn.trans hct) hqt
        (hgd z hz t (ht.2.le.trans (hjs j)) hct))
      (fun z hz t ht hct hqt => hfinal n z.val (hyU z hz) t ht (hwn.trans hct) hqt
        (hgd z.val (hyU' z hz) t ht.2.le hct))
      (fun j _ _ => RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinch n j)
        (inter_subset_inter_right _ hIci))
      (RicciFlow.Surgery.Topology.RetainedCoreHistory.phiAlmostNonnegative_mono (hpinchFinal n)
        (inter_subset_inter_right _ hIci))
      (fun z hz => hn.2.1 z (hsub hz)) (fun z hz => htrace z (hsub hz)) hstart' hbudget'
      (by rw [hradius]; exact (div_lt_div_iff_of_pos_right hsqrtQ).mpr hab)
  have hBr : B.radius = a / Real.sqrt (Q n) := hBRadius.trans hradius
  have hBσ : B.radius ≤ σ n := by
    rw [hBr, div_le_iff₀ hsqrtQ]
    exact (haa0.trans ha0σ).trans (hσQ n)
  exact (H n).normalized_terminal_volume_ball_ge_of_tested_incomingFootprint_flow_ball_window
    (G n) (L n) (hinit n) (hs n) first
    (riemannianClosedBallOf (L n).metric y (b / Real.sqrt (Q n))) hstart'
    (sub_le_self _ (div_nonneg hθ.le (mul_pos hAp hQp).le)) S
    (fun j hf => hslabs j hf (Fin.le_last _)) hlast U' (x n) y
    (hyU' y (by
      change riemannianEDistOf (L n).metric y y ≤ ENNReal.ofReal (b / Real.sqrt (Q n))
      rw [riemannianEDistOf_self]
      exact bot_le))
    hQp hr.le
    (by linarith only [hab.le]) B hB hBr hn.1 hy (by simpa only [hBRadius] using himage) hBσ
    (fun t ht hts hct => by
      intro _ _ z hz
      exact htested n t ht hts (hwn.trans hct) z hz.1 (hgd z hz t hts.le hct))

theorem guardedShortTimeScalarBound_of_terminalConeExclusion (hT4 : TerminalConeExclusion.{u}) {θ : ℝ} (hθ : 0 < θ) :
    GuardedShortTimeScalarBound.{u} θ :=
  guardedShortTimeScalarBound_of_guardedCone_terminalConeExclusion guardedConeLeaf hT4 hθ

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime
