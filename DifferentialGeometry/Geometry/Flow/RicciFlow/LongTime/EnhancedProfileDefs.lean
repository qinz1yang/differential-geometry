module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalConstants

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Collapse
open Set
open scoped Manifold ContDiff ENNReal NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def capWindowRadius : ℝ :=
  64 * (DifferentialGeometry.Geometry.Neck.transitionEnd + 1002 + 1000) + 1

theorem capWindowRadius_add_one_pos : 0 < capWindowRadius + 1 := by
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  unfold capWindowRadius
  positivity

section LinkedWindow

variable {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

def linkedCanonicalWindow (S : E.PresentedStaticCap fixed D m ε b) : Prop :=
  ∃ (x₀ : E.incoming.terminalRegularOpen) (δ' : ℝ) (k : ℕ)
    (d : normalizedDatum E.terminal.metric x₀ δ' k)
    (w : DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness d
      fixed.collarLength fixed.collar_pos D m ε),
    metricScalarAt E.terminal.metric x₀ = S.neck.scale ∧
    (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
      S.neck.scale * E.outputMetric.inner (S.window x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel S.window x z)) ∧
    (∀ z : Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow D,
      ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      S.window x = S.inclusion (S.witness.cap z)) ∧
    δ' ≤ S.delta ∧ 2 * ⌊δ'⁻¹⌋₊ ≤ k

theorem linkedCanonicalWindow_hasCanonicalWindow (S : E.PresentedStaticCap fixed D m ε b)
    (h : linkedCanonicalWindow S) : S.hasCanonicalWindow := by
  obtain ⟨x₀, δ', k, d, w, h1, h2, h3, -, -⟩ := h
  exact ⟨x₀, δ', k, d, w, h1, h2, h3⟩

end LinkedWindow

def LinkedWindowsSupply {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i q) : Prop :=
  ∀ n (i : Fin (F.tower.history n).eventCount)
    (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
    linkedCanonicalWindow ((records n i).static b)

def TimeDerivativeSupply {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (Ctime : ℝ≥0) : Prop :=
  (∀ n (j : Fin (F.tower.history n).eventCount)
      (y : ((F.tower.history n).stage j.castSucc).Carrier) (t : ℝ),
      t ∈ Ioo ((F.tower.history n).time j.castSucc) ((F.tower.history n).time j.succ) →
      (ρ t ^ 2)⁻¹ <
        ((F.tower.history n).toHistory.event j).incoming.flow.scalar t y →
      |derivWithin (fun v => ((F.tower.history n).toHistory.event j).incoming.flow.scalar v y)
          (Iic t) t| ≤
        Ctime * ((F.tower.history n).toHistory.event j).incoming.flow.scalar t y ^ 2) ∧
  (∀ n (h : (F.tower.history n).time (Fin.last (F.tower.history n).eventCount) <
        (F.tower.history n).horizon)
      (y : ((F.tower.history n).stage (Fin.last (F.tower.history n).eventCount)).Carrier)
      (t : ℝ),
      t ∈ Ioo ((F.tower.history n).time (Fin.last (F.tower.history n).eventCount))
        (F.tower.history n).horizon →
      (ρ t ^ 2)⁻¹ < ((F.tower.history n).finalSlab h).flow.scalar t y →
      |derivWithin (fun v => ((F.tower.history n).finalSlab h).flow.scalar v y) (Iic t) t| ≤
        Ctime * ((F.tower.history n).finalSlab h).flow.scalar t y ^ 2)

def collarAdmitsAllOrders (A : ℝ) (hA : 0 < A) : Prop :=
  ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ →
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
        (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (x₀ : M)
        (d : normalizedDatum h x₀ δ' (m + 4)),
        Nonempty (DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness
          d A hA D m ε)

theorem exists_collarLength :
    ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧ collarAdmitsAllOrders.{u} A hA := by
  obtain ⟨A, hA, hsmall, h⟩ :=
    DifferentialGeometry.RicciFlow.Surgery.StandardCap.exists_canonicalStaticInsertionWitness.{0, 0, u}
  refine ⟨A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, -, hb⟩ := h D hD m ε hε
  refine ⟨δ₀, hδ₀, fun δ' hδ' hle M _ _ _ _ hm x₀ d => ?_⟩
  exact hb δ' hδ' hle hm x₀ d

def CollarWindowSupply.{v} (q : CutoffParameters) : Prop :=
  collarAdmitsAllOrders.{v} q.fixed.collarLength q.fixed.collar_pos ∧
    capWindowRadius + 1 ≤ q.modelRadius

def ConeEpsilonSupply (ε : ℝ) : Prop :=
  ε ≤ DifferentialGeometry.RicciFlow.Surgery.Topology.coneAccuracy

def LateLinkedRecordsSupply {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) : Prop :=
  ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T : ℝ, ∀ n, ∃ p : CutoffParameters,
    p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧
    p.fixed = q.fixed ∧ p.recenterConstant = q.recenterConstant ∧
    D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
    ∃ records : ∀ i : Fin (F.tower.history n).eventCount,
        T ≤ (F.tower.history n).time i.succ →
        GeometricCutoffRecord (F.tower.history n).toHistory i p,
      ∀ i hi b, linkedCanonicalWindow ((records i hi).static b)

def LargerBallCanonicalLateSupply {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ε C1 C2 : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
    ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
    ∀ (p : (s.history.stageAt ⟨s.time, s.positive.le, le_rfl⟩).Carrier) (r : ℝ),
      2 * r ^ 2 < s.time →
      DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature s.history ⟨s.time, s.positive.le, le_rfl⟩ p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric
        (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) p r →
      ∀ y ∈ riemannianBallOf (s.history.stageMetric
        (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) p (A * r),
        K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (s.history.stageMetric
          (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) y →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (s.history.stageMetric
          (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time)
          ε C1 C2 y, W.capTubeHasNeckChart ε

structure RegularOpenBackwardTrace (H : EventData.ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) : Prop where
  survive : ∀ x ∈ U,
    Nonempty (BackwardPointTrace H first (Fin.last H.eventCount) (Fin.le_last first) x)
  localDiffeo : ∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount),
    IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun x : U =>
      H.backwardSurvivorMap first (Fin.last H.eventCount) (Fin.le_last first) j hj hl
        ⟨x.1, survive x.1 x.2⟩)

namespace RegularOpenBackwardTrace

variable {H : EventData.ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier}

def atStage (E : RegularOpenBackwardTrace H first U) (j : Fin (H.eventCount + 1))
    (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount) : U → (H.stage j).Carrier := fun x =>
  H.backwardSurvivorMap first (Fin.last H.eventCount) (Fin.le_last first) j hj hl
    ⟨x.1, E.survive x.1 x.2⟩

theorem atStage_isLocalDiffeomorph (E : RegularOpenBackwardTrace H first U)
    (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount) :
    IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (E.atStage j hj hl) :=
  E.localDiffeo j hj hl

theorem atStage_last (E : RegularOpenBackwardTrace H first U) (x : U) :
    E.atStage (Fin.last H.eventCount) (Fin.le_last first) le_rfl x = x.1 :=
  H.backwardSurvivorMap_last first (Fin.last H.eventCount) (Fin.le_last first) _

end RegularOpenBackwardTrace

theorem regularOpenBackwardTrace_bot (H : EventData.ObservedHistory.{u})
    (first : Fin (H.eventCount + 1)) : RegularOpenBackwardTrace H first ⊥ where
  survive x hx := absurd hx (by simp)
  localDiffeo j hj hl x := by
    have hx : x.1 ∈ (⊥ : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) := x.2
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_bot] at hx
    exact absurd hx (Set.notMem_empty _)

theorem regularOpenBackwardTrace_last (H : EventData.ObservedHistory.{u})
    (U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) :
    RegularOpenBackwardTrace H (Fin.last H.eventCount) U where
  survive x _ := ⟨BackwardPointTrace.singleton H (Fin.last H.eventCount) x⟩
  localDiffeo j hj hl := by
    obtain rfl : j = Fin.last H.eventCount := le_antisymm hl hj
    have hfun : (fun x : U => H.backwardSurvivorMap (Fin.last H.eventCount)
        (Fin.last H.eventCount) (Fin.le_last _) (Fin.last H.eventCount) hj hl
        ⟨x.1, ⟨BackwardPointTrace.singleton H (Fin.last H.eventCount) x.1⟩⟩) = Subtype.val :=
      funext fun x => H.backwardSurvivorMap_last _ _ _ _
    rw [hfun]
    exact isLocalDiffeomorph_subtype_val U

def strongCanonicalSupply {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ x : s.stage.Carrier,
    ∀ hR : (ρ s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric ε C1 C2 x,
      W.capTubeHasNeckChart ε ∧
      ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
        ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
          (a : Icc (0 : ℝ) s.history.horizon)
          (E : RegularOpenBackwardTrace s.history (s.history.activeStage a) U)
          (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U)),
          (a : ℝ) = s.time - (metricScalarAt s.metric x)⁻¹ ∧
          IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
              (sub_le_self _ (inv_nonneg.mpr
                (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ∧
          (∀ v : Icc (0 : ℝ) s.history.horizon, ∀ hav : a ≤ v,
            S.metric v =
              localPullMetric (s.history.stageMetric (s.history.activeStage v) v)
                (E.atStage (s.history.activeStage v) (s.history.activeStage_mono hav)
                  (Fin.le_last _))
                (E.atStage_isLocalDiffeomorph _ _ _)) ∧
          S.metric s.time = s.metric.restrictOpen U ∧
          Nonempty (StrongNeck S (Analysis.TimeInterval.RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
              (sub_le_self _ (inv_nonneg.mpr
                (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le))) ε ⟨x, hxU⟩ s.time)

def sliceIndexR {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) : ℕ :=
  Nat.ceil s.time

def sliceTimeR {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) :
    Icc (0 : ℝ) (F.tower.history (sliceIndexR F s)).toHistory.horizon :=
  ⟨s.time, s.positive.le, by
    change s.time ≤ (F.tower.history (sliceIndexR F s)).horizon
    rw [F.tower.horizon_eq]
    exact Nat.le_ceil _⟩

def sliceStageR {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) :
    Fin ((F.tower.history (sliceIndexR F s)).eventCount + 1) :=
  (F.tower.history (sliceIndexR F s)).toHistory.activeStage (sliceTimeR F s)

def sliceHistoryR {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) : RetainedCoreHistory.{u} :=
  (F.tower.history (sliceIndexR F s)).prefixAt (sliceStageR F s)

def CompatibleCapsSupply {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i q) : Prop :=
  ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∀ (s : RegularSlice F.observation) (p : CutoffParameters)
    (j : Fin (sliceHistoryR F s).eventCount)
    (R : GeometricCutoffRecord (sliceHistoryR F s).toHistory j p)
    (b : ((sliceHistoryR F s).toHistory.event j).RetainedBoundaryIndex),
    p.delta = q.delta → p.neckRadius = q.neckRadius →
    p.fixed = q.fixed → p.recenterConstant = q.recenterConstant →
    linkedCanonicalWindow (R.static b) →
    ∃ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (b' : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      (F.tower.history n).time i.succ = (sliceHistoryR F s).time j.succ ∧
      ((records n i).nominalRadius ⟨b'.1.1⟩ ^ 2)⁻¹ ≤ Ccmp * (R.static b).neck.scale

theorem hscale_record_exact : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters} {i : Fin H.eventCount},
      pp.modelAccuracy ≤ ε₀ → 2 ≤ pp.modelOrder →
        DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ pp.modelRadius →
      ∀ (R : GeometricCutoffRecord H i pp) (b : (H.event i).RetainedBoundaryIndex),
        (R.static b).hasCanonicalWindow → ∀ z : Manifold.ThreeBall,
          (R.static b).neck.scale / 2 ≤
            metricScalarAt (R.static b).witness.metric ((R.static b).witness.cap z) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u}
    (DifferentialGeometry.Geometry.Neck.transitionEnd + 1) (lt_add_one _)
  refine ⟨ε₀, hε₀, ?_⟩
  intro H pp i hε hm hD R b hcan z
  exact h (H.event i) hD hε hm (R.static b) hcan z

theorem hscale_of_prof : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
      (Hp : AnalyticSurgeryProfile F δ),
      (Hp.parameters.modelAccuracy ≤ ε₀ ∧ 2 ≤ Hp.parameters.modelOrder ∧
        DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ Hp.parameters.modelRadius) →
      ∀ n (i : Fin (F.tower.history n).eventCount)
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
        ((Hp.records n i).static b).neck.scale / 2 ≤
          metricScalarAt ((Hp.records n i).static b).witness.metric
            (((Hp.records n i).static b).witness.cap z) := by
  obtain ⟨ε₀, hε₀, h⟩ := hscale_record_exact.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F δ Hp ⟨hε, hm, hD⟩ n i b z
  exact h hε hm hD (Hp.records n i) b (Hp.canonical_windows n i b) z

def εProf.{v} : ℝ :=
  (hscale_of_prof.{v}).choose

theorem εProf_pos : 0 < εProf.{u} :=
  (hscale_of_prof.{u}).choose_spec.1

def ModelConstraintsSupply (q : CutoffParameters) (ε₀ : ℝ) : Prop :=
  q.modelAccuracy ≤ ε₀ ∧ 2 ≤ q.modelOrder ∧ DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ q.modelRadius

def FrontierCollarClause {H : EventData.ObservedHistory.{u}} {pp : CutoffParameters}
    {i : Fin H.eventCount} (R : GeometricCutoffRecord H i pp) : Prop :=
  ∀ y ∈ frontier (range (H.event i).oldOutput),
    ∃ (b : (H.event i).RetainedBoundaryIndex)
      (c : StaticCap.neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
        (R.static b).inclusion ((R.static b).witness.retained c) = y

def FrontierCollarSupply {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) : Prop :=
  ∃ εFr Tf : ℝ, 0 < εFr ∧ ∀ s : RegularSlice F.observation, Tf ≤ s.time →
    ∀ (pp : CutoffParameters) (j : Fin (sliceHistoryR F s).eventCount)
      (R : GeometricCutoffRecord (sliceHistoryR F s).toHistory j pp),
      pp.delta = q.delta → pp.neckRadius = q.neckRadius → pp.fixed = q.fixed →
      pp.recenterConstant = q.recenterConstant →
      pp.modelAccuracy ≤ εFr → 4 ≤ pp.modelOrder →
      DifferentialGeometry.Geometry.Neck.transitionEnd + 3 < pp.modelRadius →
      (∀ b, linkedCanonicalWindow (R.static b)) →
      FrontierCollarClause R

section Wrappers

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def linkedWindows (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  LinkedWindowsSupply Hp.records

def profileTimeDerivativeSupply (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) : Prop :=
  TimeDerivativeSupply F Hp.parameters.neckRadius Ctime

def profileCollarWindowSupply (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  CollarWindowSupply.{u} Hp.parameters

def profileConeEpsilonSupply (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  ConeEpsilonSupply Hp.epsilon

def profileLateLinkedRecordsSupply (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  LateLinkedRecordsSupply F Hp.parameters

def profileLargerBallCanonicalLateSupply (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  LargerBallCanonicalLateSupply F Hp.epsilon Hp.C1 Hp.C2

def profileStrongCanonicalSupply (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  strongCanonicalSupply F Hp.parameters.neckRadius Hp.epsilon Hp.C1 Hp.C2

def CompatibleUpgradedCapRecords (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  CompatibleCapsSupply F Hp.parameters Hp.records

def hasModelConstraints (Hp : AnalyticSurgeryProfile F δ) (ε₀ : ℝ) : Prop :=
  ModelConstraintsSupply Hp.parameters ε₀

def hasFrontierCollar (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  FrontierCollarSupply F Hp.parameters

def EnhancedFields (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) : Prop :=
  linkedWindows Hp ∧ profileTimeDerivativeSupply Hp Ctime ∧ profileCollarWindowSupply Hp ∧ profileConeEpsilonSupply Hp ∧ profileLateLinkedRecordsSupply Hp ∧ profileLargerBallCanonicalLateSupply Hp ∧
    profileStrongCanonicalSupply Hp ∧ CompatibleUpgradedCapRecords Hp ∧
    hasModelConstraints Hp εProf.{u} ∧ hasFrontierCollar Hp

end Wrappers

structure EnhancedSurgeryProfile {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) where
  toAnalyticSurgeryProfile : AnalyticSurgeryProfile F δ
  Ctime : ℝ≥0
  linked_windows : linkedWindows toAnalyticSurgeryProfile
  time_derivative : profileTimeDerivativeSupply toAnalyticSurgeryProfile Ctime
  collar_window : profileCollarWindowSupply toAnalyticSurgeryProfile
  epsilon_cone : profileConeEpsilonSupply toAnalyticSurgeryProfile
  late_linked_records : profileLateLinkedRecordsSupply toAnalyticSurgeryProfile
  larger_ball_canonical : profileLargerBallCanonicalLateSupply toAnalyticSurgeryProfile
  strong_canonical : profileStrongCanonicalSupply toAnalyticSurgeryProfile
  compatible_cap_records : CompatibleUpgradedCapRecords toAnalyticSurgeryProfile
  model_constraints : hasModelConstraints toAnalyticSurgeryProfile εProf.{u}
  frontier_collar : hasFrontierCollar toAnalyticSurgeryProfile

def hasEnhancedAdmissibility {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) : Prop :=
  Nonempty (EnhancedSurgeryProfile F δ)

section API

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hasAnalyticAdmissibility_of_enhanced (h : hasEnhancedAdmissibility F δ) :
    hasAnalyticAdmissibility F δ :=
  let ⟨E⟩ := h
  ⟨E.toAnalyticSurgeryProfile⟩

def EnhancedSurgeryProfile.ofFields (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0)
    (h : EnhancedFields Hp Ctime) : EnhancedSurgeryProfile F δ :=
  ⟨Hp, Ctime, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem EnhancedSurgeryProfile.fields (E : EnhancedSurgeryProfile F δ) :
    EnhancedFields E.toAnalyticSurgeryProfile E.Ctime :=
  ⟨E.linked_windows, E.time_derivative, E.collar_window, E.epsilon_cone, E.late_linked_records,
    E.larger_ball_canonical, E.strong_canonical, E.compatible_cap_records, E.model_constraints,
    E.frontier_collar⟩

theorem hasEnhancedAdmissibility_iff_exists_enhancedFields :
    hasEnhancedAdmissibility F δ ↔
      ∃ (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0), EnhancedFields Hp Ctime :=
  ⟨fun ⟨E⟩ => ⟨E.toAnalyticSurgeryProfile, E.Ctime, E.fields⟩,
    fun ⟨Hp, Ctime, h⟩ => ⟨EnhancedSurgeryProfile.ofFields Hp Ctime h⟩⟩

theorem EnhancedSurgeryProfile.hscale (E : EnhancedSurgeryProfile F δ) :
    ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Manifold.ThreeBall),
      ((E.toAnalyticSurgeryProfile.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((E.toAnalyticSurgeryProfile.records n i).static b).witness.metric
          (((E.toAnalyticSurgeryProfile.records n i).static b).witness.cap z) :=
  (hscale_of_prof.{u}).choose_spec.2 E.toAnalyticSurgeryProfile E.model_constraints

theorem EnhancedSurgeryProfile.epsilon_lt (E : EnhancedSurgeryProfile F δ) :
    E.toAnalyticSurgeryProfile.epsilon < 1 / 100 :=
  lt_of_le_of_lt E.epsilon_cone coneAccuracy_lt

theorem EnhancedSurgeryProfile.canonical_windows_of_linked
    (E : EnhancedSurgeryProfile F δ) (n : ℕ) (i : Fin (F.tower.history n).eventCount)
    (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) :
    ((E.toAnalyticSurgeryProfile.records n i).static b).hasCanonicalWindow :=
  linkedCanonicalWindow_hasCanonicalWindow _ (E.linked_windows n i b)

end API

end DifferentialGeometry.RicciFlow.LongTime
