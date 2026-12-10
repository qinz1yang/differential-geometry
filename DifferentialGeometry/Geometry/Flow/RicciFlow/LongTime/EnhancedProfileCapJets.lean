module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileHypotheses
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessCoherence
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section


set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open Set
open scoped Manifold ContDiff ENNReal NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem windowMetric_inner_eq_of_lowerOrder {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M} {x₀ : M} {δ' : ℝ} {k j : ℕ}
    (d : normalizedDatum h x₀ δ' k) (hj : j ≤ k) {A : ℝ} {hA : 0 < A} {D : ℝ}
    {m₀ m₁ : ℕ} {ε₀ ε₁ : ℝ}
    (w₀ : DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness
      (d.lowerOrder hj) A hA D m₀ ε₀)
    (w₁ : DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness
      d A hA D m₁ ε₁)
    (x : StaticCap.standardCapWindow D) (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    w₀.windowMetric.inner x v z = w₁.windowMetric.inner x v z := by
  have hcoh :=
    DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness.coherent_of_lowerOrder
      d hj (le_refl k) w₀ w₁
  obtain ⟨-, -, -, -, -, hout, -, -, -, -, -, hmap₀, hmap₁⟩ := hcoh
  have hwin : w₀.window = w₁.window := by
    ext x
    change w₀.data.windowMap x = w₁.data.windowMap x
    rw [hmap₀ x, hmap₁ x]
  rw [w₀.window_inner, w₁.window_inner, hwin, hout]

theorem late_cap_window_witness (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hP1 : hasLinkedCanonicalWindows Hp) (hP3 : hasAllOrderCanonicalCollarWitnesses Hp) (m : ℕ) (ζ : ℝ) (hζ : 0 < ζ) :
    ∃ T : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      T < (F.tower.history n).time i.succ →
      ∃ (x₀ : ((F.tower.history n).toHistory.event i).incoming.terminalRegularOpen) (δ' : ℝ)
        (d : normalizedDatum ((F.tower.history n).toHistory.event i).terminal.metric
          x₀ δ' (m + 4))
        (w : DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness d
          Hp.parameters.fixed.collarLength Hp.parameters.fixed.collar_pos
          Hp.parameters.modelRadius m ζ),
        metricScalarAt ((F.tower.history n).toHistory.event i).terminal.metric x₀ =
            ((Hp.records n i).static b).neck.scale ∧
        (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
          ((Hp.records n i).static b).neck.scale *
            ((F.tower.history n).initialMetric i.succ).inner
              (((Hp.records n i).static b).window x)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hp.records n i).static b).window x v)
              (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Hp.records n i).static b).window x z)) ∧
        (∀ z : Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow Hp.parameters.modelRadius,
          ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
          ((Hp.records n i).static b).window x =
            ((Hp.records n i).static b).inclusion (((Hp.records n i).static b).witness.cap z)) := by
  obtain ⟨δ₀, hδ₀, hwit⟩ := hP3.1 Hp.parameters.modelRadius Hp.parameters.modelRadius_pos m ζ hζ
  obtain ⟨T, hT⟩ := late_window_datum Hp hdec hP1 (m + 4) δ₀ hδ₀
  refine ⟨T, fun n i b ht => ?_⟩
  obtain ⟨x₀, δ', k, d, w, h1, h2, h3, hδ', hk⟩ := hT n i b ht
  obtain ⟨w'⟩ := hwit δ' d.precision_pos hδ' _ x₀ (d.lowerOrder hk)
  refine ⟨x₀, δ', d.lowerOrder hk, w', h1, fun x v z => ?_, h3⟩
  rw [windowMetric_inner_eq_of_lowerOrder d hk w' w x v z, h2 x v z,
    ← (F.tower.history n).event_output i]

def capCoreRadius : ℝ := DifferentialGeometry.Geometry.Neck.transitionEnd + 1002

def capWindowJets (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) (N : ℕ) : Prop :=
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ B : ℝ, 1 ≤ B ∧ ∀ Ctime : ℝ≥0, hasUniformScalarTimeDerivativeBound Hp Ctime →
    ∃ η : ℝ, 0 < η ∧ ∃ T : ℝ,
      ∀ n (i : Fin (F.tower.history n).eventCount)
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      T < (F.tower.history n).time i.succ →
      ∀ (last : Fin ((F.tower.history n).eventCount + 1)) (hle : i.succ ≤ last) (s : ℝ)
        (G : ((F.tower.history n).toHistory.stage last).IncomingSlab
          ((F.tower.history n).toHistory.time last) s)
        (L : G.TerminalLimitMetric),
      G.flow.metric ((F.tower.history n).toHistory.time last) =
        (F.tower.history n).toHistory.initialMetric last →
      ∀ (q₀ a₀ : ℝ), 0 < q₀ → q₀ ≤ C₀ * ((Hp.records n i).static b).neck.scale →
        1 ≤ a₀ * ((Hp.records n i).static b).neck.scale →
      (∀ x, InFixedHamiltonIveyRegion ((F.tower.history n).toHistory.initialMetric 0) a₀ x) →
      (∀ x, -3 / a₀ ≤ metricScalarAt ((F.tower.history n).toHistory.initialMetric 0) x) →
      (Hp.parameters.neckRadius ((F.tower.history n).toHistory.time last) ^ 2)⁻¹ ≤ q₀ →
      (∀ x : ((F.tower.history n).toHistory.stage last).Carrier,
        ∀ t ∈ Ioo ((F.tower.history n).toHistory.time last) s,
        q₀ < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ Ctime * G.flow.scalar t x ^ 2) →
      ((Hp.records n i).static b).neck.scale *
          (s - (F.tower.history n).toHistory.time i.succ) ≤ η →
      ∀ (z : StaticCap.standardCapWindow LongTime.capWindowRadius) (x : G.terminalRegularOpen)
        (A : BackwardPointTrace (F.tower.history n).toHistory i.succ last hle x.val),
        (∀ z' : StaticCap.standardCapWindow Hp.parameters.modelRadius, z'.val = z.val →
          A.point i.succ le_rfl hle = ((Hp.records n i).static b).window z') →
      ∃ Ξ : StaticCap.standardCapWindow LongTime.capWindowRadius →
          (F.tower.history n).toHistory.backwardSurvivorIncomingDomain i.succ last hle G,
        (∀ (y : StaticCap.standardCapWindow LongTime.capWindowRadius)
            (y' : StaticCap.standardCapWindow Hp.parameters.modelRadius), y'.val = y.val →
          (F.tower.history n).toHistory.backwardSurvivorMap i.succ last hle i.succ le_rfl hle
            (Ξ y).val = ((Hp.records n i).static b).window y') ∧
        (F.tower.history n).toHistory.backwardSurvivorIncomingMap i.succ last hle G (Ξ z) = x ∧
        ∀ j ≤ N, ∀ y : StaticCap.standardCapWindow LongTime.capWindowRadius, ‖y.val‖ ≤ capCoreRadius →
          curvDerivNormSq j L.metric
              ((F.tower.history n).toHistory.backwardSurvivorIncomingMap i.succ last hle G (Ξ y)) ≤
            ((Hp.records n i).static b).neck.scale ^ (j + 2) * B

theorem late_cap_window_jets (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hP1 : hasLinkedCanonicalWindows Hp) (hP3 : hasAllOrderCanonicalCollarWitnesses Hp) (N : ℕ) :
    capWindowJets Hp N := by
  unfold capWindowJets
  have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
  obtain ⟨C₀, hC₀, -, B, hB, hker⟩ :=
    EventData.ObservedHistory.exists_uniform_prepared_incoming_cap_window_flow_with_uniform_curvature_derivative_bounds.{u, 0, 0, u}
      N LongTime.capWindowRadius capCoreRadius (1 / 1000) (by norm_num) (by norm_num)
      (by unfold capCoreRadius; rw [show ((1 : ℝ) / 1000)⁻¹ = 1000 by norm_num]; linarith)
      (by unfold LongTime.capWindowRadius capCoreRadius; norm_num)
  refine ⟨C₀, hC₀, B, hB, fun Ctime hP2 => ?_⟩
  obtain ⟨η, ε₀, δ₀, hη, hε₀, -, hδ₀, hjet⟩ := hker Ctime
  set mN : ℕ := max ⌈(1 / 1000 : ℝ)⁻¹⌉₊ N + 2 with hmN
  obtain ⟨T₁, hT₁⟩ := late_cap_window_witness Hp hdec hP1 hP3 mN ε₀ hε₀
  obtain ⟨T₂, hT₂⟩ := hdec δ₀ hδ₀
  refine ⟨η, hη, max T₁ T₂, ?_⟩
  intro n i b hT last hle s G L hG q₀ a₀ hq₀ hq₀C ha₀ hHI hscal hrq hfinal hη' z x A hA
  set H := (F.tower.history n).toHistory with hH
  set S := (Hp.records n i).static b with hS
  obtain ⟨x₀, δ', d, w, -, hmetric, -⟩ := hT₁ n i b ((le_max_left _ _).trans_lt hT)
  have hmargin : LongTime.capWindowRadius + 1 ≤ Hp.parameters.modelRadius := hP3.2
  have hq : 0 < S.neck.scale := S.neck.scale_pos
  have hsub : StaticCap.standardCapWindow LongTime.capWindowRadius ≤ StaticCap.standardCapWindow Hp.parameters.modelRadius := by
    intro y hy
    change ‖y‖ < Hp.parameters.modelRadius + 1
    change ‖y‖ < LongTime.capWindowRadius + 1 at hy
    linarith only [hy, hmargin]
  have hrec : ∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ last →
      ∀ b', (Hp.records n j).delta b' ≤ δ₀ := by
    intro j hj _ b'
    have hle' := (Hp.records n j).delta_le b'
    rw [Hp.accuracy_eq] at hle'
    have htj : (F.tower.history n).time i.succ < (F.tower.history n).time j.succ :=
      (F.tower.history n).time_strictMono (lt_of_le_of_lt hj Fin.castSucc_lt_succ)
    exact (hle'.trans (hT₂ _ (((le_max_right _ _).trans_lt hT).trans htj)).le)
  have hslab : ∀ j : Fin H.eventCount, i.succ ≤ j.castSucc → j.succ ≤ last →
      ∀ y : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.event j).incoming.flow.scalar t y ^ 2 := by
    intro j _ hjl y t ht hqy
    refine eventSlab_scalarDerivativeBound_of_uniformScalarTimeDerivative Hp hP2 n j q₀ ?_ y t ht hqy
    have h0 : 0 ≤ (F.tower.history n).time j.succ := H.time_nonneg j.succ
    have htl : (F.tower.history n).time j.succ ≤ H.time last :=
      (F.tower.history n).time_strictMono.monotone hjl
    have hr := Hp.radius_antitone (show (F.tower.history n).time j.succ ∈ Ici 0 from h0)
      (show H.time last ∈ Ici 0 from h0.trans htl) htl
    have hr0 := Hp.parameters.neckRadius_pos _ (h0.trans htl)
    have hsq : Hp.parameters.neckRadius (H.time last) ^ 2 ≤
        Hp.parameters.neckRadius ((F.tower.history n).time j.succ) ^ 2 :=
      pow_le_pow_left₀ hr0.le hr 2
    exact (inv_anti₀ (by positivity) hsq).trans hrq
  have hzmem : (z : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ StaticCap.standardCapWindow Hp.parameters.modelRadius := hsub z.2
  obtain ⟨Ξ, -, hbirth, hpoint, -, -, -, -, -, -, -, -, -, -, -, -, hjets⟩ :=
    hjet (Dbig := Hp.parameters.modelRadius) w hmargin le_rfl le_rfl H i.succ last hle s G L hG S.window S.window_smooth S.neck.scale q₀ a₀ hq hq₀
      hq₀C ha₀ hmetric Hp.parameters (Hp.records n) hHI hscal hrec hslab hfinal hη' z x A
      (hA ⟨z.val, hzmem⟩ rfl)
  refine ⟨Ξ, fun y y' hy => ?_, hpoint, fun j hj y hy => hjets j hj y hy⟩
  exact (hbirth y).trans (congrArg S.window (Subtype.ext hy.symm))

end DifferentialGeometry.RicciFlow.LongTime
