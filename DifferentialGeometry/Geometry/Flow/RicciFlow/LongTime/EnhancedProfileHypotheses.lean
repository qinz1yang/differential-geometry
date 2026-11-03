module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AnalyticAdmissibility

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open Set
open scoped Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

local instance EnhancedProfileHypotheses.instFactEqNatFinrankRealThreeSpaceOfNat : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

def coneTolerance : ℝ :=
  min (neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) / (13000 * 13000)

theorem cone_tolerance_pos : 0 < coneTolerance := by
  have hmin : 0 < min (neckModelTolerance (1 / 4000000 / 26000)) (1 / 4000000 / 26000 / 64) :=
    lt_min (neckModelTolerance_pos (by norm_num)) (by norm_num)
  unfold coneTolerance
  positivity

def capWindowRadius_O2 : ℝ := 64 * (DifferentialGeometry.RicciFlow.StandardCap.transitionEnd + 1002 + 1000) + 1

section LinkedWindow

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
  {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

def linkedCanonicalWindow_O2 (S : E.PresentedStaticCap fixed D m ε b) : Prop :=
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

theorem linkedCanonicalWindow_hasCanonicalWindow_O2 (S : E.PresentedStaticCap fixed D m ε b)
    (h : linkedCanonicalWindow_O2 S) : S.hasCanonicalWindow := by
  obtain ⟨x₀, δ', k, d, w, h1, h2, h3, -, -⟩ := h
  exact ⟨x₀, δ', k, d, w, h1, h2, h3⟩

end LinkedWindow

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def hasLinkedCanonicalWindows (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) : Prop :=
  ∀ n (i : Fin (F.tower.history n).eventCount)
    (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
    linkedCanonicalWindow_O2 ((Hp.records n i).static b)

def hasUniformScalarTimeDerivativeBound (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) (Ctime : ℝ≥0) : Prop :=
  (∀ n (j : Fin (F.tower.history n).eventCount)
      (y : ((F.tower.history n).stage j.castSucc).Carrier) (t : ℝ),
      t ∈ Ioo ((F.tower.history n).time j.castSucc) ((F.tower.history n).time j.succ) →
      (Hp.parameters.neckRadius t ^ 2)⁻¹ <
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
      (Hp.parameters.neckRadius t ^ 2)⁻¹ < ((F.tower.history n).finalSlab h).flow.scalar t y →
      |derivWithin (fun v => ((F.tower.history n).finalSlab h).flow.scalar v y) (Iic t) t| ≤
        Ctime * ((F.tower.history n).finalSlab h).flow.scalar t y ^ 2)

def collarAdmitsAllOrders_O2 (A : ℝ) (hA : 0 < A) : Prop :=
  ∀ (D : ℝ), 0 < D → ∀ (m : ℕ) (ε : ℝ), 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ →
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold ThreeModel ∞ M] [T2Space M]
        (h : SmoothRiemannianMetric ThreeModel M) (x₀ : M)
        (d : normalizedDatum h x₀ δ' (m + 4)),
        Nonempty (DifferentialGeometry.RicciFlow.StandardCap.CanonicalStaticInsertionWitness
          d A hA D m ε)

def hasAllOrderCanonicalCollarWitnesses (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) : Prop :=
  collarAdmitsAllOrders_O2.{u} Hp.parameters.fixed.collarLength Hp.parameters.fixed.collar_pos ∧
    capWindowRadius_O2 + 1 ≤ Hp.parameters.modelRadius

def hasExplicitConeToleranceBound (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) : Prop :=
  Hp.epsilon ≤ coneTolerance

theorem hasCanonicalWindow_of_linkedCanonicalWindow (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hP1 : hasLinkedCanonicalWindows Hp) (n : ℕ) (i : Fin (F.tower.history n).eventCount)
    (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) :
    ((Hp.records n i).static b).hasCanonicalWindow :=
  linkedCanonicalWindow_hasCanonicalWindow_O2 _ (hP1 n i b)

theorem exists_collarLength_P3_O2 :
    ∃ (A : ℝ) (hA : 0 < A), 2 * A < 1 / 2 ∧ collarAdmitsAllOrders_O2.{u} A hA := by
  obtain ⟨A, hA, hsmall, h⟩ :=
    DifferentialGeometry.RicciFlow.StandardCap.exists_canonicalStaticInsertionWitness.{0, 0, u}
  refine ⟨A, hA, hsmall, ?_⟩
  intro D hD m ε hε
  obtain ⟨δ₀, hδ₀, -, hb⟩ := h D hD m ε hε
  refine ⟨δ₀, hδ₀, fun δ' hδ' hle M _ _ _ _ hm x₀ d => ?_⟩
  exact hb δ' hδ' hle hm x₀ d

theorem late_window_datum (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hP1 : hasLinkedCanonicalWindows Hp) (m : ℕ) (δ₀ : ℝ) (hδ₀ : 0 < δ₀) :
    ∃ T : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      T < (F.tower.history n).time i.succ →
      ∃ (x₀ : ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen) (δ' : ℝ)
        (k : ℕ) (d : normalizedDatum ((F.tower.history n).toHistory.event i).terminal.metric
          x₀ δ' k)
        (w : DifferentialGeometry.RicciFlow.StandardCap.CanonicalStaticInsertionWitness d
          Hp.parameters.fixed.collarLength Hp.parameters.fixed.collar_pos
          Hp.parameters.modelRadius Hp.parameters.modelOrder Hp.parameters.modelAccuracy),
        metricScalarAt ((F.tower.history n).toHistory.event i).terminal.metric x₀ =
            ((Hp.records n i).static b).neck.scale ∧
        (∀ x (v z : TangentSpace ThreeModel x), w.windowMetric.inner x v z =
          ((Hp.records n i).static b).neck.scale *
            ((F.tower.history n).toHistory.event i).outputMetric.inner
              (((Hp.records n i).static b).window x)
              (mfderiv ThreeModel ThreeModel ((Hp.records n i).static b).window x v)
              (mfderiv ThreeModel ThreeModel ((Hp.records n i).static b).window x z)) ∧
        (∀ z : ThreeBall, ∃ x : standardCapWindow Hp.parameters.modelRadius,
          ‖x.val‖ ≤ DifferentialGeometry.RicciFlow.StandardCap.transitionEnd ∧
          ((Hp.records n i).static b).window x =
            ((Hp.records n i).static b).inclusion (((Hp.records n i).static b).witness.cap z)) ∧
        δ' ≤ δ₀ ∧ m ≤ k := by
  set c := Hp.parameters.recenterConstant with hc
  have hc4 : 4 ≤ c := Hp.parameters.recenterConstant_ge_four
  have hcpos : 0 < c := by linarith
  set η : ℝ := min δ₀ (1 / ((m : ℝ) + 1)) with hη
  have hηpos : 0 < η := lt_min hδ₀ (by positivity)
  obtain ⟨B, hB⟩ := hdec (η / c) (div_pos hηpos hcpos)
  refine ⟨B, fun n i b ht => ?_⟩
  obtain ⟨x₀, δ', k, d, w, h1, h2, h3, hδS, hk⟩ := hP1 n i b
  refine ⟨x₀, δ', k, d, w, h1, h2, h3, ?_⟩
  have hrec := (Hp.records n i).recenter_delta b
  have hle := (Hp.records n i).delta_le b.1.1
  rw [Hp.accuracy_eq] at hle
  have hlt : (Hp.records n i).delta b.1.1 < η / c := hle.trans_lt (hB _ ht)
  have hS : ((Hp.records n i).static b).delta < η := by
    rw [hrec]
    have := mul_lt_mul_of_pos_left hlt hcpos
    rwa [mul_div_cancel₀ _ hcpos.ne'] at this
  have hδ'η : δ' < η := hδS.trans_lt hS
  refine ⟨(hδ'η.trans_le (min_le_left _ _)).le, ?_⟩
  have hpos : 0 < δ' := d.precision_pos
  have hlt' : δ' < 1 / ((m : ℝ) + 1) := hδ'η.trans_le (min_le_right _ _)
  have hinv : (m : ℝ) + 1 < δ'⁻¹ := by
    have h1 : (m : ℝ) + 1 = (1 / ((m : ℝ) + 1))⁻¹ := by field_simp
    rw [h1]
    exact (inv_lt_inv₀ (by positivity) hpos).mpr hlt'
  have hfloor : m + 1 ≤ ⌊δ'⁻¹⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact hinv.le
  omega

theorem eventSlab_scalarDerivativeBound_of_uniformScalarTimeDerivative (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    {Ctime : ℝ≥0} (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime) (n : ℕ) (j : Fin (F.tower.history n).eventCount)
    (q : ℝ) (hq : (Hp.parameters.neckRadius ((F.tower.history n).time j.succ) ^ 2)⁻¹ ≤ q)
    (y : ((F.tower.history n).stage j.castSucc).Carrier) (t : ℝ)
    (ht : t ∈ Ioo ((F.tower.history n).time j.castSucc) ((F.tower.history n).time j.succ))
    (hqy : q < ((F.tower.history n).toHistory.event j).incoming.flow.scalar t y) :
    |derivWithin (fun v => ((F.tower.history n).toHistory.event j).incoming.flow.scalar v y)
        (Iic t) t| ≤
      Ctime * ((F.tower.history n).toHistory.event j).incoming.flow.scalar t y ^ 2 := by
  apply hP2.1 n j y t ht
  have ht0 : 0 ≤ t := ((F.tower.history n).toHistory.time_nonneg j.castSucc).trans ht.1.le
  have htj : 0 ≤ (F.tower.history n).time j.succ := ht0.trans ht.2.le
  have hr := Hp.radius_antitone (show t ∈ Ici 0 from ht0)
    (show (F.tower.history n).time j.succ ∈ Ici 0 from htj) ht.2.le
  have hr0 := Hp.parameters.neckRadius_pos _ htj
  have hsq : Hp.parameters.neckRadius ((F.tower.history n).time j.succ) ^ 2 ≤
      Hp.parameters.neckRadius t ^ 2 := pow_le_pow_left₀ hr0.le hr 2
  have hinv : (Hp.parameters.neckRadius t ^ 2)⁻¹ ≤
      (Hp.parameters.neckRadius ((F.tower.history n).time j.succ) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hsq
  exact (hinv.trans hq).trans_lt hqy

def hasLateLargeCapWindows (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) : Prop :=
  ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T : ℝ, ∀ n, ∃ p : CutoffParameters,
    p.delta = Hp.parameters.delta ∧ p.neckRadius = Hp.parameters.neckRadius ∧
    p.fixed = Hp.parameters.fixed ∧
    D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
    ∃ records : ∀ i : Fin (F.tower.history n).eventCount,
        T ≤ (F.tower.history n).time i.succ →
        GeometricCutoffRecord (F.tower.history n).toHistory i p,
      ∀ i hi b, ((records i hi).static b).hasCanonicalWindow

section P6
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian

def hasLateCanonicalNeighbourhoods (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) : Prop :=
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
          Hp.epsilon Hp.C1 Hp.C2 y, W.capTubeHasNeckChart Hp.epsilon

end P6

end DifferentialGeometry.RicciFlow.LongTime
