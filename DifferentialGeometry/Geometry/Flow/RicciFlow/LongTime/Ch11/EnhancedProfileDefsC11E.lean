import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RegularSlice
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapScalar
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

def εKL70_C11E : ℝ :=
  min (neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) / (13000 * 13000)

theorem εKL70_pos_C11E : 0 < εKL70_C11E := by
  have hmin : 0 < min (neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) :=
    lt_min (neckModelTolerance_pos (by norm_num)) (by norm_num)
  unfold εKL70_C11E
  positivity

theorem εKL70_lt_C11E : εKL70_C11E < 1 / 100 := by
  have hmin : min (neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) ≤
      1 / 4000000 / 26000 / 64 := min_le_right _ _
  unfold εKL70_C11E
  rw [div_lt_iff₀ (by norm_num)]
  linarith

def capWindowRadius_C11E : ℝ :=
  64 * (DifferentialGeometry.RicciFlow.StandardCap.transitionEnd + 1002 + 1000) + 1

section LinkedWindow

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

def linkedCanonicalWindow_C11E (S : E.PresentedStaticCap fixed D m ε b) : Prop :=
  ∃ (x₀ : E.incoming.terminalRegularOpen) (δ' : ℝ) (k : ℕ)
    (d : normalizedDatum E.terminal.metric x₀ δ' k)
    (w : DifferentialGeometry.RicciFlow.StandardCap.CanonicalStaticInsertionWitness d
      fixed.collarLength fixed.collar_pos D m ε),
    metricScalarAt E.terminal.metric x₀ = S.neck.scale ∧
    (∀ x (v z : TangentSpace ThreeModel x), w.windowMetric.inner x v z =
      S.neck.scale * E.outputMetric.inner (S.window x)
        (mfderiv ThreeModel ThreeModel S.window x v)
        (mfderiv ThreeModel ThreeModel S.window x z)) ∧
    (∀ z : ThreeBall, ∃ x : standardCapWindow D,
      ‖x.val‖ ≤ DifferentialGeometry.RicciFlow.StandardCap.transitionEnd ∧
      S.window x = S.inclusion (S.witness.cap z)) ∧
    δ' ≤ S.delta ∧ 2 * ⌊δ'⁻¹⌋₊ ≤ k

theorem linkedCanonicalWindow_hasCanonicalWindow_C11E (S : E.PresentedStaticCap fixed D m ε b)
    (h : linkedCanonicalWindow_C11E S) : S.hasCanonicalWindow := by
  obtain ⟨x₀, δ', k, d, w, h1, h2, h3, -, -⟩ := h
  exact ⟨x₀, δ', k, d, w, h1, h2, h3⟩

end LinkedWindow

def LinkedWindowsSupply_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i q) : Prop :=
  ∀ n (i : Fin (F.tower.history n).eventCount)
    (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
    linkedCanonicalWindow_C11E ((records n i).static b)

def TimeDerivativeSupply_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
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

def collarAdmitsAllOrders_C11E (A : ℝ) (hA : 0 < A) : Prop :=
  ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ →
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M]
        (h : SmoothRiemannianMetric ThreeModel M) (x₀ : M)
        (d : normalizedDatum h x₀ δ' (m + 4)),
        Nonempty (DifferentialGeometry.RicciFlow.StandardCap.CanonicalStaticInsertionWitness
          d A hA D m ε)

theorem exists_collarLength_P3_C11E :
    ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧ collarAdmitsAllOrders_C11E.{u} A hA := by
  obtain ⟨A, hA, hsmall, h⟩ :=
    DifferentialGeometry.RicciFlow.StandardCap.exists_canonicalStaticInsertionWitness.{0, 0, u}
  refine ⟨A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, -, hb⟩ := h D hD m ε hε
  refine ⟨δ₀, hδ₀, fun δ' hδ' hle M _ _ _ _ hm x₀ d => ?_⟩
  exact hb δ' hδ' hle hm x₀ d

def CollarWindowSupply_C11E.{v} (q : CutoffParameters) : Prop :=
  collarAdmitsAllOrders_C11E.{v} q.fixed.collarLength q.fixed.collar_pos ∧
    capWindowRadius_C11E + 1 ≤ q.modelRadius

def ConeEpsilonSupply_C11E (ε : ℝ) : Prop :=
  ε ≤ εKL70_C11E

def LateLinkedRecordsSupply_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) : Prop :=
  ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T : ℝ, ∀ n, ∃ p : CutoffParameters,
    p.delta = q.delta ∧ p.neckRadius = q.neckRadius ∧
    p.fixed = q.fixed ∧ p.recenterConstant = q.recenterConstant ∧
    D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
    ∃ records : ∀ i : Fin (F.tower.history n).eventCount,
        T ≤ (F.tower.history n).time i.succ →
        GeometricCutoffRecord (F.tower.history n).toHistory i p,
      ∀ i hi b, linkedCanonicalWindow_C11E ((records i hi).static b)

def LargerBallCanonicalLateSupply_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ε C1 C2 : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ K₁ T : ℝ, 0 < K₁ ∧ 0 < T ∧
    ∀ s : DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation, T ≤ s.time →
    ∀ (p : (s.history.stageAt ⟨s.time, s.positive.le, le_rfl⟩).Carrier) (r : ℝ),
      2 * r ^ 2 < s.time →
      DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature s.history ⟨s.time, s.positive.le, le_rfl⟩ p r →
      ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (s.history.stageMetric
        (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) p r →
      ∀ y ∈ riemannianBallOf (s.history.stageMetric
        (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) p (A * r),
        K₁ * (r ^ 2)⁻¹ ≤ metricScalarAt (s.history.stageMetric
          (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time) y →
        ∃ W : SpatialCanonicalWitness (s.history.stageMetric
          (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time)
          ε C1 C2 y, W.capTubeHasNeckChart ε

structure RegularOpenBackwardTrace_C11E (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
    (U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) : Prop where
  survive : ∀ x ∈ U,
    Nonempty (BackwardPointTrace H first (Fin.last H.eventCount) (Fin.le_last first) x)
  localDiffeo : ∀ (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount),
    IsLocalDiffeomorph ThreeModel ThreeModel ∞ (fun x : U =>
      H.backwardSurvivorMap first (Fin.last H.eventCount) (Fin.le_last first) j hj hl
        ⟨x.1, survive x.1 x.2⟩)

namespace RegularOpenBackwardTrace_C11E

variable {H : ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier}

def atStage (E : RegularOpenBackwardTrace_C11E H first U) (j : Fin (H.eventCount + 1))
    (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount) : U → (H.stage j).Carrier := fun x =>
  H.backwardSurvivorMap first (Fin.last H.eventCount) (Fin.le_last first) j hj hl
    ⟨x.1, E.survive x.1 x.2⟩

theorem atStage_isLocalDiffeomorph (E : RegularOpenBackwardTrace_C11E H first U)
    (j : Fin (H.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ Fin.last H.eventCount) :
    IsLocalDiffeomorph ThreeModel ThreeModel ∞ (E.atStage j hj hl) :=
  E.localDiffeo j hj hl

theorem atStage_last (E : RegularOpenBackwardTrace_C11E H first U) (x : U) :
    E.atStage (Fin.last H.eventCount) (Fin.le_last first) le_rfl x = x.1 :=
  H.backwardSurvivorMap_last first (Fin.last H.eventCount) (Fin.le_last first) _

end RegularOpenBackwardTrace_C11E

theorem regularOpenBackwardTrace_bot_C11E (H : ObservedHistory.{u})
    (first : Fin (H.eventCount + 1)) : RegularOpenBackwardTrace_C11E H first ⊥ where
  survive x hx := absurd hx (by simp)
  localDiffeo j hj hl x := by
    have hx : x.1 ∈ (⊥ : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) := x.2
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_bot] at hx
    exact absurd hx (Set.notMem_empty _)

theorem regularOpenBackwardTrace_last_C11E (H : ObservedHistory.{u})
    (U : TopologicalSpace.Opens (H.stage (Fin.last H.eventCount)).Carrier) :
    RegularOpenBackwardTrace_C11E H (Fin.last H.eventCount) U where
  survive x _ := ⟨BackwardPointTrace.singleton H (Fin.last H.eventCount) x⟩
  localDiffeo j hj hl := by
    obtain rfl : j = Fin.last H.eventCount := le_antisymm hl hj
    have hfun : (fun x : U => H.backwardSurvivorMap (Fin.last H.eventCount)
        (Fin.last H.eventCount) (Fin.le_last _) (Fin.last H.eventCount) hj hl
        ⟨x.1, ⟨BackwardPointTrace.singleton H (Fin.last H.eventCount) x.1⟩⟩) = Subtype.val :=
      funext fun x => H.backwardSurvivorMap_last _ _ _ _
    rw [hfun]
    exact isLocalDiffeomorph_subtype_val U

def StrongCanonicalSupplyV2_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (ρ : ℝ → ℝ) (ε C1 C2 : ℝ) : Prop :=
  ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
    ∀ x : s.stage.Carrier,
    ∀ hR : (ρ s.time ^ 2)⁻¹ < metricScalarAt s.metric x,
    ∃ W : SpatialCanonicalWitness s.metric ε C1 C2 x,
      W.capTubeHasNeckChart ε ∧
      ∀ nk, W.alternative = SpatialCanonicalAlternative.neck nk →
        ∃ (U : TopologicalSpace.Opens s.stage.Carrier) (hxU : x ∈ U)
          (a : Icc (0 : ℝ) s.history.horizon)
          (E : RegularOpenBackwardTrace_C11E s.history (s.history.activeStage a) U)
          (S : SolutionOn (I := ThreeModel) (M := U)
            (RealTimeInterval.closed (s.time - (metricScalarAt s.metric x)⁻¹) s.time
              (sub_le_self _ (inv_nonneg.mpr
                (lt_of_le_of_lt (inv_nonneg.mpr (sq_nonneg _)) hR).le)))),
          (a : ℝ) = s.time - (metricScalarAt s.metric x)⁻¹ ∧
          IsSolutionOn S ∧
          (∀ v : Icc (0 : ℝ) s.history.horizon, ∀ hav : a ≤ v,
            S.base.metric v =
              localPullMetric (s.history.stageMetric (s.history.activeStage v) v)
                (E.atStage (s.history.activeStage v) (s.history.activeStage_mono hav)
                  (Fin.le_last _))
                (E.atStage_isLocalDiffeomorph _ _ _)) ∧
          S.base.metric s.time = s.metric.restrictOpen U ∧
          Nonempty (StrongNeck S ε ⟨x, hxU⟩ s.time)

def sliceIndexR_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) : ℕ :=
  Nat.ceil s.time

def sliceTimeR_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) :
    Icc (0 : ℝ) (F.tower.history (sliceIndexR_C11E F s)).toHistory.horizon :=
  ⟨s.time, s.positive.le, by
    change s.time ≤ (F.tower.history (sliceIndexR_C11E F s)).horizon
    rw [F.tower.horizon_eq]
    exact Nat.le_ceil _⟩

def sliceStageR_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) :
    Fin ((F.tower.history (sliceIndexR_C11E F s)).eventCount + 1) :=
  (F.tower.history (sliceIndexR_C11E F s)).toHistory.activeStage (sliceTimeR_C11E F s)

def sliceHistoryR_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (s : RegularSlice F.observation) : RetainedCoreHistory.{u} :=
  (F.tower.history (sliceIndexR_C11E F s)).prefixAt (sliceStageR_C11E F s)

def CompatibleCapsSupply_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i q) : Prop :=
  ∃ Ccmp : ℝ, 0 < Ccmp ∧ ∀ (s : RegularSlice F.observation) (p : CutoffParameters)
    (j : Fin (sliceHistoryR_C11E F s).eventCount)
    (R : GeometricCutoffRecord (sliceHistoryR_C11E F s).toHistory j p)
    (b : ((sliceHistoryR_C11E F s).toHistory.event j).RetainedBoundaryIndex),
    p.delta = q.delta → p.neckRadius = q.neckRadius →
    p.fixed = q.fixed → p.recenterConstant = q.recenterConstant →
    linkedCanonicalWindow_C11E (R.static b) →
    ∃ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (b' : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      (F.tower.history n).time i.succ = (sliceHistoryR_C11E F s).time j.succ ∧
      ((records n i).nominalRadius ⟨b'.1.1⟩ ^ 2)⁻¹ ≤ Ccmp * (R.static b).neck.scale

theorem hscale_record_exact_C11E : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {H : ObservedHistory.{u}} {pp : CutoffParameters} {i : Fin H.eventCount},
      pp.modelAccuracy ≤ ε₀ → 2 ≤ pp.modelOrder →
        StandardCap.transitionEnd + 1 ≤ pp.modelRadius →
      ∀ (R : GeometricCutoffRecord H i pp) (b : (H.event i).RetainedBoundaryIndex),
        (R.static b).hasCanonicalWindow → ∀ z : ThreeBall,
          (R.static b).neck.scale / 2 ≤
            metricScalarAt (R.static b).witness.metric ((R.static b).witness.cap z) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_presented_cap_scalar_lower_bound_of_canonical_window_core.{u}
    (StandardCap.transitionEnd + 1) (lt_add_one _)
  refine ⟨ε₀, hε₀, ?_⟩
  intro H pp i hε hm hD R b hcan z
  exact h (H.event i) hD hε hm (R.static b) hcan z

theorem hscale_of_prof_C11E : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ}
      (Hp : AnalyticSurgeryProfile F δ),
      (Hp.parameters.modelAccuracy ≤ ε₀ ∧ 2 ≤ Hp.parameters.modelOrder ∧
        StandardCap.transitionEnd + 1 ≤ Hp.parameters.modelRadius) →
      ∀ n (i : Fin (F.tower.history n).eventCount)
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : ThreeBall),
        ((Hp.records n i).static b).neck.scale / 2 ≤
          metricScalarAt ((Hp.records n i).static b).witness.metric
            (((Hp.records n i).static b).witness.cap z) := by
  obtain ⟨ε₀, hε₀, h⟩ := hscale_record_exact_C11E.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro P g F δ Hp ⟨hε, hm, hD⟩ n i b z
  exact h hε hm hD (Hp.records n i) b (Hp.canonical_windows n i b) z

def εProf_C11E.{v} : ℝ :=
  (hscale_of_prof_C11E.{v}).choose

theorem εProf_pos_C11E : 0 < εProf_C11E.{u} :=
  (hscale_of_prof_C11E.{u}).choose_spec.1

def ModelConstraintsSupply_C11E (q : CutoffParameters) (ε₀ : ℝ) : Prop :=
  q.modelAccuracy ≤ ε₀ ∧ 2 ≤ q.modelOrder ∧ StandardCap.transitionEnd + 1 ≤ q.modelRadius

def FrontierCollarClause_C11E {H : ObservedHistory.{u}} {pp : CutoffParameters}
    {i : Fin H.eventCount} (R : GeometricCutoffRecord H i pp) : Prop :=
  ∀ y ∈ frontier (range (H.event i).oldOutput),
    ∃ (b : (H.event i).RetainedBoundaryIndex)
      (c : neckRetainedCollar (R.static b).delta), c.1.2 ≤ 1 ∧
        (R.static b).inclusion ((R.static b).witness.retained c) = y

def FrontierCollarSupply_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) : Prop :=
  ∃ εFr Tf : ℝ, 0 < εFr ∧ ∀ s : RegularSlice F.observation, Tf ≤ s.time →
    ∀ (pp : CutoffParameters) (j : Fin (sliceHistoryR_C11E F s).eventCount)
      (R : GeometricCutoffRecord (sliceHistoryR_C11E F s).toHistory j pp),
      pp.delta = q.delta → pp.neckRadius = q.neckRadius → pp.fixed = q.fixed →
      pp.recenterConstant = q.recenterConstant →
      pp.modelAccuracy ≤ εFr → 4 ≤ pp.modelOrder →
      StandardCap.transitionEnd + 3 < pp.modelRadius →
      (∀ b, linkedCanonicalWindow_C11E (R.static b)) →
      FrontierCollarClause_C11E R

section Wrappers

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def P1_C11E (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  LinkedWindowsSupply_C11E Hp.records

def P2_C11E (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) : Prop :=
  TimeDerivativeSupply_C11E F Hp.parameters.neckRadius Ctime

def P3_C11E (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  CollarWindowSupply_C11E.{u} Hp.parameters

def P4_C11E (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  ConeEpsilonSupply_C11E Hp.epsilon

def P5Linked_C11E (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  LateLinkedRecordsSupply_C11E F Hp.parameters

def P6_C11E (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  LargerBallCanonicalLateSupply_C11E F Hp.epsilon Hp.C1 Hp.C2

def StrongCanonicalSupply_C11E (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  StrongCanonicalSupplyV2_C11E F Hp.parameters.neckRadius Hp.epsilon Hp.C1 Hp.C2

def CompatibleUpgradedCapRecords_C11E (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  CompatibleCapsSupply_C11E F Hp.parameters Hp.records

def hprof_C11E (Hp : AnalyticSurgeryProfile F δ) (ε₀ : ℝ) : Prop :=
  ModelConstraintsSupply_C11E Hp.parameters ε₀

def RFCa_C11E (Hp : AnalyticSurgeryProfile F δ) : Prop :=
  FrontierCollarSupply_C11E F Hp.parameters

def EnhancedFields_C11E (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) : Prop :=
  P1_C11E Hp ∧ P2_C11E Hp Ctime ∧ P3_C11E Hp ∧ P4_C11E Hp ∧ P5Linked_C11E Hp ∧ P6_C11E Hp ∧
    StrongCanonicalSupply_C11E Hp ∧ CompatibleUpgradedCapRecords_C11E Hp ∧
    hprof_C11E Hp εProf_C11E.{u} ∧ RFCa_C11E Hp

end Wrappers

structure EnhancedSurgeryProfile_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) where
  toAnalyticSurgeryProfile : AnalyticSurgeryProfile F δ
  Ctime : ℝ≥0
  linked_windows : P1_C11E toAnalyticSurgeryProfile
  time_derivative : P2_C11E toAnalyticSurgeryProfile Ctime
  collar_window : P3_C11E toAnalyticSurgeryProfile
  epsilon_cone : P4_C11E toAnalyticSurgeryProfile
  late_linked_records : P5Linked_C11E toAnalyticSurgeryProfile
  larger_ball_canonical : P6_C11E toAnalyticSurgeryProfile
  strong_canonical : StrongCanonicalSupply_C11E toAnalyticSurgeryProfile
  compatible_cap_records : CompatibleUpgradedCapRecords_C11E toAnalyticSurgeryProfile
  model_constraints : hprof_C11E toAnalyticSurgeryProfile εProf_C11E.{u}
  frontier_collar : RFCa_C11E toAnalyticSurgeryProfile

def hasEnhancedAdmissibility_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (δ : ℝ → ℝ) : Prop :=
  Nonempty (EnhancedSurgeryProfile_C11E F δ)

section API

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem hasAnalyticAdmissibility_of_enhanced_C11E (h : hasEnhancedAdmissibility_C11E F δ) :
    hasAnalyticAdmissibility F δ :=
  let ⟨E⟩ := h
  ⟨E.toAnalyticSurgeryProfile⟩

def EnhancedSurgeryProfile_C11E.ofFields (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0)
    (h : EnhancedFields_C11E Hp Ctime) : EnhancedSurgeryProfile_C11E F δ :=
  ⟨Hp, Ctime, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

theorem EnhancedSurgeryProfile_C11E.fields (E : EnhancedSurgeryProfile_C11E F δ) :
    EnhancedFields_C11E E.toAnalyticSurgeryProfile E.Ctime :=
  ⟨E.linked_windows, E.time_derivative, E.collar_window, E.epsilon_cone, E.late_linked_records,
    E.larger_ball_canonical, E.strong_canonical, E.compatible_cap_records, E.model_constraints,
    E.frontier_collar⟩

theorem hasEnhancedAdmissibility_iff_C11E :
    hasEnhancedAdmissibility_C11E F δ ↔
      ∃ (Hp : AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0), EnhancedFields_C11E Hp Ctime :=
  ⟨fun ⟨E⟩ => ⟨E.toAnalyticSurgeryProfile, E.Ctime, E.fields⟩,
    fun ⟨Hp, Ctime, h⟩ => ⟨EnhancedSurgeryProfile_C11E.ofFields Hp Ctime h⟩⟩

theorem EnhancedSurgeryProfile_C11E.hscale (E : EnhancedSurgeryProfile_C11E F δ) :
    ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : ThreeBall),
      ((E.toAnalyticSurgeryProfile.records n i).static b).neck.scale / 2 ≤
        metricScalarAt ((E.toAnalyticSurgeryProfile.records n i).static b).witness.metric
          (((E.toAnalyticSurgeryProfile.records n i).static b).witness.cap z) :=
  (hscale_of_prof_C11E.{u}).choose_spec.2 E.toAnalyticSurgeryProfile E.model_constraints

theorem EnhancedSurgeryProfile_C11E.epsilon_lt (E : EnhancedSurgeryProfile_C11E F δ) :
    E.toAnalyticSurgeryProfile.epsilon < 1 / 100 :=
  lt_of_le_of_lt E.epsilon_cone εKL70_lt_C11E

theorem EnhancedSurgeryProfile_C11E.canonical_windows_of_linked
    (E : EnhancedSurgeryProfile_C11E F δ) (n : ℕ) (i : Fin (F.tower.history n).eventCount)
    (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) :
    ((E.toAnalyticSurgeryProfile.records n i).static b).hasCanonicalWindow :=
  linkedCanonicalWindow_hasCanonicalWindow_C11E _ (E.linked_windows n i b)

end API

end DifferentialGeometry.RicciFlow.LongTime
