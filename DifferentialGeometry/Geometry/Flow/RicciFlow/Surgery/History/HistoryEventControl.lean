module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
public import DifferentialGeometry.Topology.MetricSpace.TruncatedDistanceLipschitz
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTowerInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants

@[expose] public section

section AffineEventDistanceScalarPortSource

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

private theorem scalar_data_terminal_transport
    {P Q D M : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D M)
    (U V : TopologicalSpace.Opens P.Carrier) (hUV : U = V)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U) (output : Q.Metric)
    (i : C((X.retainedCoreOpens : Type u), U))
    (i' : C((X.retainedCoreOpens : Type u), V))
    (hi : ∀ x, (i x).1 = x.1.1) (hi' : ∀ x, (i' x).1 = x.1.1)
    (o : C((X.retainedCoreOpens : Type u), Q.Carrier)) {C : ℝ≥0}
    (h : ∀ (p : U) (N : ℝ≥0), ∃ G : Q.Carrier → ℝ,
      (∀ z : X.retainedCoreOpens, G (o z) =
        (min (riemannianEDistOf g (i z) p) (N : ℝ≥0∞)).toReal) ∧
      ∀ y z, edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf output y z) :
    ∀ (p : V) (N : ℝ≥0), ∃ G : Q.Carrier → ℝ,
      (∀ z : X.retainedCoreOpens, G (o z) =
        (min (riemannianEDistOf (hUV ▸ g) (i' z) p) (N : ℝ≥0∞)).toReal) ∧
      ∀ y z, edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf output y z := by
  cases hUV
  have hii : i' = i := ContinuousMap.ext fun x => Subtype.ext ((hi' x).trans (hi x).symm)
  rw [hii]
  exact h

theorem hasUniformDistanceScalar_translateRetainedCoreEvent
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {C : ℝ≥0}
    (E : RetainedCoreEvent P Q a s) (c : ℝ)
    (h : E.toMetricCutCapEvent.HasUniformDistanceScalar C) :
    (translateRetainedCoreEvent E c).toMetricCutCapEvent.HasUniformDistanceScalar C := by
  exact scalar_data_terminal_transport E.transition E.incoming.terminalRegularOpen
    (E.incoming.timeTranslate c).terminalRegularOpen
    (translated_terminal_open E.incoming c).symm E.terminal.metric E.outputMetric
    E.oldTerminal (translateRetainedCoreEvent E c).oldTerminal
    E.oldTerminal_eq (translateRetainedCoreEvent E c).oldTerminal_eq E.oldOutput h

private theorem hasUniformDistanceScalar_of_retained_event_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ} {C : ℝ≥0}
    (hP : P' = P) (hQ : Q' = Q) (ha : a' = a) (hs : s' = s)
    {E : RetainedCoreEvent P Q a s} {E' : RetainedCoreEvent P' Q' a' s'}
    (hE : HEq E' E) (h : E.toMetricCutCapEvent.HasUniformDistanceScalar C) :
    E'.toMetricCutCapEvent.HasUniformDistanceScalar C := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact h

theorem AffineEventPrefix.hasUniformDistanceScalar_event
    {K J : RetainedCoreHistory.{u}} {c : ℝ} {offset : ℕ} {C : ℝ≥0}
    {n : Fin (K.eventCount + 1)} (A : AffineEventPrefix K J c offset n)
    (i : Fin n.val)
    (h : (K.toHistory.event (i.castLE (Nat.le_of_lt_succ n.isLt))).HasUniformDistanceScalar C) :
    (J.toHistory.event ⟨offset + i.val, by
      have := A.count_eq
      change _ < J.eventCount
      omega⟩).HasUniformDistanceScalar C := by
  exact hasUniformDistanceScalar_of_retained_event_heq
    (A.stage_eq i.castSucc) (A.stage_eq i.succ)
    (A.time_eq i.castSucc) (A.time_eq i.succ) (A.event_heq i)
    (hasUniformDistanceScalar_translateRetainedCoreEvent
      (K.coreEvent (i.castLE (Nat.le_of_lt_succ n.isLt))) c h)

theorem hasUniformDistanceScalar_at_affine_join
    {H K J : RetainedCoreHistory.{u}} {c : ℝ} {C : ℝ≥0}
    (hp : H.toHistory.IsPrefixOf J.toHistory)
    (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
    (hH : ∀ i : Fin H.eventCount, (H.toHistory.event i).HasUniformDistanceScalar C)
    (hK : ∀ i : Fin K.eventCount, (K.toHistory.event i).HasUniformDistanceScalar C) :
    ∀ i : Fin J.eventCount, (J.toHistory.event i).HasUniformDistanceScalar C := by
  have hcount := A.count_eq
  have hn : H.eventCount ≤ J.eventCount := by omega
  intro i
  by_cases hpast : i.val < H.eventCount
  · let j : Fin H.eventCount := ⟨i.val, hpast⟩
    have hji : j.castLE hn = i := Fin.ext rfl
    have hcert := hp.hasUniformDistanceScalar_event hn j (hH j)
    rw [hji] at hcert
    exact hcert
  · let k : Fin K.eventCount := ⟨i.val - H.eventCount, by have := i.isLt; omega⟩
    have hki : A.eventIndex k = i := by
      apply Fin.ext
      change H.eventCount + (i.val - H.eventCount) = i.val
      omega
    have hcert := A.hasUniformDistanceScalar_event k (hK k)
    change (J.toHistory.event (A.eventIndex k)).HasUniformDistanceScalar C at hcert
    rw [hki] at hcert
    exact hcert

end DifferentialGeometry.RicciFlow.Surgery
end

end AffineEventDistanceScalarPortSource

section ScaffoldDataSource

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry.RicciFlow
open scoped ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

structure ScaffoldState (p₀ : CutoffParameters)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (ε : ℝ) (n : ℕ) where
  history : RetainedCoreHistory.{u}
  initial : InitialIdentification P g history.toHistory
  horizon_eq : history.horizon = (n : ℝ)
  parameters : CutoffParameters
  records : ∀ i : Fin history.eventCount,
    GeometricCutoffRecord history.toHistory i parameters
  static_eq : parameters.fixed = p₀.fixed ∧ parameters.modelRadius = p₀.modelRadius ∧
    parameters.modelOrder = p₀.modelOrder ∧ parameters.modelAccuracy = p₀.modelAccuracy ∧
    parameters.recenterConstant = p₀.recenterConstant
  control : HistoryEventControl history
  windows : ∀ i b, ((records i).static b).hasCanonicalWindow
  linked : ∀ i b, ((records i).static b).hasLinkedCanonicalWindow
  kappa : ℝ
  kappa_pos : 0 < kappa
  noncollapsed : history.NoncollapsedBefore kappa ε history.horizon

structure ScaffoldSuccessor {p₀ : CutoffParameters}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {ε : ℝ} {n : ℕ}
    (L : ScaffoldState p₀ P g ε n) (R : ScaffoldState p₀ P g ε (n + 1)) : Prop where
  initial_prefix : L.initial.IsPrefixOf R.initial
  count_le : L.history.eventCount ≤ R.history.eventCount
  parameters_past : ∀ t : ℝ, t ≤ L.history.horizon →
    R.parameters.delta t = L.parameters.delta t ∧
    R.parameters.neckRadius t = L.parameters.neckRadius t ∧
    R.parameters.protectedRadius t = L.parameters.protectedRadius t
  records_preserved : ∀ i : Fin L.history.eventCount,
    HEq (R.records (i.castLE count_le)).nominalRadius (L.records i).nominalRadius ∧
    HEq (R.records (i.castLE count_le)).delta (L.records i).delta ∧
    HEq (R.records (i.castLE count_le)).order (L.records i).order ∧
    HEq (R.records (i.castLE count_le)).neck (L.records i).neck ∧
    HEq (R.records (i.castLE count_le)).static (L.records i).static

theorem all_record_fields_of_successors
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (T : RetainedCoreObservationTower P g) (p : ℕ → CutoffParameters)
    (R : ∀ n : ℕ, ∀ i : Fin (T.history n).eventCount,
      GeometricCutoffRecord (T.history n).toHistory i (p n))
    (hnext : ∀ n : ℕ, ∃ hn : (T.history n).eventCount ≤ (T.history (n + 1)).eventCount,
      ∀ i : Fin (T.history n).eventCount,
        HEq (R (n + 1) (i.castLE hn)).nominalRadius (R n i).nominalRadius ∧
        HEq (R (n + 1) (i.castLE hn)).delta (R n i).delta ∧
        HEq (R (n + 1) (i.castLE hn)).order (R n i).order ∧
        HEq (R (n + 1) (i.castLE hn)).neck (R n i).neck ∧
        HEq (R (n + 1) (i.castLE hn)).static (R n i).static) :
    ∃ hmono : Monotone (fun n => (T.history n).eventCount),
      ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin (T.history m).eventCount),
        HEq (R n (i.castLE (hmono hmn))).nominalRadius (R m i).nominalRadius ∧
        HEq (R n (i.castLE (hmono hmn))).delta (R m i).delta ∧
        HEq (R n (i.castLE (hmono hmn))).order (R m i).order ∧
        HEq (R n (i.castLE (hmono hmn))).neck (R m i).neck ∧
        HEq (R n (i.castLE (hmono hmn))).static (R m i).static := by
  classical
  choose hc hold using hnext
  have hmono : Monotone (fun n => (T.history n).eventCount) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_refl _
    | succ n _ ih => exact ih.trans (hc n)
  refine ⟨hmono, ?_⟩
  intro m n hmn i
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
  | succ n hmn ih =>
    obtain ⟨hr, hd, ho, hk, hs⟩ := hold n (i.castLE (hmono hmn))
    exact ⟨hr.trans ih.1, hd.trans ih.2.1, ho.trans ih.2.2.1,
      hk.trans ih.2.2.2.1, hs.trans ih.2.2.2.2⟩

theorem all_parameter_values_of_successors
    (p : ℕ → CutoffParameters)
    (hnext : ∀ n : ℕ, ∀ t : ℝ, t ≤ (n : ℝ) →
      (p (n + 1)).delta t = (p n).delta t ∧
      (p (n + 1)).neckRadius t = (p n).neckRadius t ∧
      (p (n + 1)).protectedRadius t = (p n).protectedRadius t) :
    ∀ m n : ℕ, m ≤ n → ∀ t : ℝ, t ≤ (m : ℝ) →
      (p n).delta t = (p m).delta t ∧
      (p n).neckRadius t = (p m).neckRadius t ∧
      (p n).protectedRadius t = (p m).protectedRadius t := by
  intro m n hmn t ht
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨rfl, rfl, rfl⟩
  | succ n hmn ih =>
    have htn : t ≤ (n : ℝ) := ht.trans (by exact_mod_cast hmn)
    obtain ⟨hd, hr, hp⟩ := hnext n t htn
    exact ⟨hd.trans ih.1, hr.trans ih.2.1, hp.trans ih.2.2⟩

end DifferentialGeometry.RicciFlow.Surgery
end

end ScaffoldDataSource

section MatchedRawScaleSource

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem eventually_mul_lt_raw_neck_scale_of_nominalRadius_le
    (histories : ℕ → EventData.ObservedHistory.{u}) (q : CutoffParameters)
    (records : ∀ n, ∀ i : Fin (histories n).eventCount,
      GeometricCutoffRecord (histories n) i q)
    (hdecay : Filter.Tendsto q.delta Filter.atTop (nhds (0 : ℝ)))
    (hrecent : ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ n : ℕ,
      ∀ i : Fin (histories n).eventCount,
        (histories n).time i.succ ∈ Icc (t / 2) t →
        ∀ h, (records n i).nominalRadius h ≤ η * q.neckRadius t) :
    ∀ C : ℝ, 1 ≤ C → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ t : ℝ, T₀ ≤ t → ∀ n : ℕ,
      ∀ i : Fin (histories n).eventCount,
        (histories n).time i.succ ∈ Icc (t / 2) t →
      ∀ {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {Dbig ζ : ℝ} {m : ℕ}
        {b : ((histories n).event i).RetainedBoundaryIndex}
        (raw : ((histories n).event i).PresentedStaticCap fixed Dbig m ζ b),
        raw.neck.scale = ((records n i).static b).neck.scale →
      ∀ Q : ℝ, 0 < Q → Q ≤ (q.neckRadius t ^ 2)⁻¹ →
        18 * C * Q < raw.neck.scale := by
  intro C hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hbeta : 0 < 1 / Real.sqrt (72 * C) := by positivity
  obtain ⟨Tβ, hTβ, hrecentβ⟩ := hrecent (1 / Real.sqrt (72 * C)) hbeta
  have hc : 0 < q.recenterConstant :=
    lt_of_lt_of_le (by norm_num) q.recenterConstant_ge_four
  have hτ : 0 < 1 / (2 * q.recenterConstant) := by positivity
  have hsmall : ∀ᶠ u in Filter.atTop, q.delta u < 1 / (2 * q.recenterConstant) :=
    hdecay.eventually (eventually_lt_nhds hτ)
  obtain ⟨Tδ, hTδ⟩ := Filter.eventually_atTop.mp hsmall
  let T₀ : ℝ := max Tβ (max 1 (2 * max Tδ 0))
  have hT₀ : 0 < T₀ := lt_of_lt_of_le hTβ (le_max_left _ _)
  refine ⟨T₀, hT₀, ?_⟩
  intro t ht n i hi fixed Dbig ζ m b raw hmatch Q hQ hceiling
  have hβt : Tβ ≤ t := (le_max_left _ _).trans ht
  have hδt : 2 * max Tδ 0 ≤ t :=
    (le_max_right 1 _).trans ((le_max_right Tβ _).trans ht)
  have hδbirth : Tδ ≤ (histories n).time i.succ := by
    have hmax : Tδ ≤ max Tδ 0 := le_max_left _ _
    linarith only [hδt, hmax, hi.1]
  have herror : q.recenterConstant * q.delta ((histories n).time i.succ) ≤ 1 / 2 := by
    have hδ := hTδ _ hδbirth
    have hprod := mul_le_mul_of_nonneg_left hδ.le hc.le
    have hnormalize : q.recenterConstant * (1 / (2 * q.recenterConstant)) = 1 / 2 := by
      apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
      calc
        q.recenterConstant * (1 / (2 * q.recenterConstant)) * 2 =
            (2 * q.recenterConstant) * (1 / (2 * q.recenterConstant)) := by ring
        _ = 1 := mul_one_div_cancel (by positivity)
    simpa only [hnormalize] using hprod
  exact (records n i).raw_scale_gt_of_recent_nominal_bound raw hmatch
    C Q (q.neckRadius t) hC hQ
    (q.neckRadius_pos t (hT₀.trans_le ht).le) herror
    (hrecentβ t hβt n i hi) hceiling

end DifferentialGeometry.RicciFlow.Surgery
end

end MatchedRawScaleSource

section PreparedSpatialPhysicalPolicyReserveQualitySource


set_option autoImplicit false
noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def preparedSpatialCofinalRequest
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ) : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ :=
  fun Aact E rTerm qDeriv ρ =>
    (min (request Aact E rTerm qDeriv ρ).1 (E + 1)⁻¹,
      max (request Aact E rTerm qDeriv ρ).2.1 E,
      max (request Aact E rTerm qDeriv ρ).2.2.1 ⌈E⌉₊,
      (request Aact E rTerm qDeriv ρ).2.2.2)

end DifferentialGeometry.RicciFlow.Surgery
end

end PreparedSpatialPhysicalPolicyReserveQualitySource

section PreparedSpatialRecentCutoffSource


set_option autoImplicit false
noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
universe u

def activation (n : ℕ) : ℝ := (5 / 6 : ℝ) * 3 ^ n

theorem activation_pos (n : ℕ) : 0 < activation n :=
  mul_pos (by norm_num) (pow_pos (by norm_num) n)

theorem activation_succ (n : ℕ) : activation (n + 1) = 3 * activation n := by
  simp only [activation, pow_succ]
  ring

theorem activation_strictMono : StrictMono activation := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [activation_succ]
  linarith [activation_pos n]

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain
end

end PreparedSpatialRecentCutoffSource

section PreparedSpatialStatePortSource

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

structure ClosedBirthConstants where
  (epsilon C1 C2 C1s C2s Cs tauMin Cbirth : ℝ)
  (Ctime Cgrad : ℝ≥0)
  epsilon_pos : 0 < epsilon
  epsilon_small : epsilon < 1 / 100
  C1_ge_one : 1 ≤ C1
  C2_ge_one : 1 ≤ C2
  C1spatial_ge_one : 1 ≤ C1s
  C2spatial_ge_one : 1 ≤ C2s
  Cs_ge_one : 1 ≤ Cs
  tauMin_pos : 0 < tauMin
  Cbirth_ge_one : 1 ≤ Cbirth
  epsilon_cone : epsilon ≤ coneAccuracy

end DifferentialGeometry.RicciFlow.Surgery
end

end PreparedSpatialStatePortSource

