module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Geodesic.Seam
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialCurvatureLifespan
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Estimates.Connector
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Window
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabPullback
public import DifferentialGeometry.Analysis.Calculus.SecondDifference
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CompactCurvatureControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ShortTimeScalarGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.MinimumPropagation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowActionRegularCrossingRecenter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.InitialVolume
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ReducedVolumeTruncation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.ReducedVolumeBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowAction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingPoint
public import DifferentialGeometry.Analysis.Calculus.SqrtInequalities

@[expose] public section

section RegularizedCostTailReplacement

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Comparison (edistOf_le_budget integrableOn_inner_mfderiv_self_of_contMDiffOn)
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_uniform_stage_zero_curvature_bound (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ η K : ℝ, 0 < η ∧ 0 ≤ K ∧
      ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P g H →
      ∀ (e : ℝ) (G : (H.stage 0).IncomingSlab 0 e),
        G.flow.metric 0 = H.initialMetric 0 →
        ∀ τ, 0 ≤ τ → τ < e → τ ≤ η → ∀ x : (H.stage 0).Carrier,
          normSq0S (G.flow.metric τ) x 4 (G.flow.rm04 τ x) ≤ K ^ 2 := by
  obtain ⟨η, K, hη, -, hK⟩ :=
    DifferentialGeometry.RicciFlow.exists_uniform_short_time_curvature_bound P g
  refine ⟨η, max K 0, hη, le_max_right _ _, ?_⟩
  intro H A e G hG τ hτ0 hτe hτη x
  let F := G.pullback A.map
  have hinit : F.flow.metric 0 = g := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.pullback_metric, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner, hG]
    exact A.metric_eq y v w
  obtain ⟨y, rfl⟩ := A.map.surjective x
  have hbound := (hK F hinit τ ⟨hτ0, hτη⟩ hτe y).1
  have hlocal : F.flow.metric τ =
      localPullMetric (G.flow.metric τ) A.map A.map.isLocalDiffeomorph := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.pullback_metric, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
      localPullMetric_inner]
  have hnat := normSq0S_metricRm04At_localPullMetric (G.flow.metric τ) A.map
    A.map.isLocalDiffeomorph y
  rw [← hlocal] at hnat
  have hF : normSq0S (F.flow.metric τ) y 4 (metricRm04At (F.flow.metric τ) y) ≤
      (max K 0) ^ 2 := by
    have hsq : Real.sqrt (normSq0S (F.flow.metric τ) y 4
        (metricRm04At (F.flow.metric τ) y)) ≤ max K 0 := by
      rw [← metricRm04_apply]
      exact hbound.trans (le_max_left _ _)
    have hnn : 0 ≤ normSq0S (F.flow.metric τ) y 4
        (metricRm04At (F.flow.metric τ) y) := normSq0S_nonneg _ _ _ _
    calc _ = (Real.sqrt (normSq0S (F.flow.metric τ) y 4
            (metricRm04At (F.flow.metric τ) y))) ^ 2 := (Real.sq_sqrt hnn).symm
      _ ≤ (max K 0) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
  rw [hnat] at hF
  change normSq0S (G.flow.metric τ) (A.map y) 4
    (metricRm04 (G.flow.metric τ) (A.map y)) ≤ _
  rw [metricRm04_apply]
  exact hF

private theorem tail_replacement_budget {L a₂ aγ D d ρ l Δ T B K b c : ℝ}
    (hl : 1 ≤ l) (hB : 0 ≤ B) (hK : 0 ≤ K) (hΔ : 0 < Δ) (hΔb : Δ ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b)
    (hb2 : b ^ 2 = T) (hd : 0 ≤ d) (hdD : d ≤ D + ρ) (hρ : ρ ^ 2 ≤ Δ * b)
    (htail : D ^ 2 / (2 * l * Δ) - 2 * T * B * Δ ≤ a₂)
    (hhead : -(2 * B / 3) * (c ^ 3 - 0 ^ 3) ≤ L - a₂)
    (hconn : aγ ≤ l * d ^ 2 / (2 * Δ) + (2 * (9 * K) / 3) * (b ^ 3 - c ^ 3)) :
    L - a₂ + aγ ≤ L + 2 * l ^ 2 * (L + (2 * B / 3) * (T * b) + 2 * B * (T * b)) +
      2 * B * (T * b) + 6 * K * (T * b) + l * b := by
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hb : 0 ≤ b := hc.trans hcb
  have hTb : T * b = b ^ 3 := by rw [← hb2]; ring
  have hc3 : c ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hc hcb 3
  set X := D ^ 2 / (2 * l * Δ) with hX
  have hX0 : 0 ≤ X := by positivity
  have hM : X ≤ L + (2 * B / 3) * (T * b) + 2 * B * (T * b) := by
    have h1 : 2 * T * B * Δ ≤ 2 * B * (T * b) := by
      have hT0 : 0 ≤ T := by rw [← hb2]; positivity
      linarith only [mul_le_mul_of_nonneg_left hΔb (by positivity : 0 ≤ 2 * T * B)]
    have h2 : (2 * B / 3) * c ^ 3 ≤ (2 * B / 3) * (T * b) := by
      rw [hTb]; exact mul_le_mul_of_nonneg_left hc3 (by positivity)
    linarith only [htail, hhead, h1, h2, hX]
  have hd2 : d ^ 2 ≤ 2 * D ^ 2 + 2 * ρ ^ 2 := by
    have hpow := pow_le_pow_left₀ hd hdD 2
    nlinarith only [hpow, sq_nonneg (D - ρ)]
  have hkin : l * d ^ 2 / (2 * Δ) ≤ 2 * l ^ 2 * X + l * b := by
    rw [hX, div_le_iff₀ (by positivity : 0 < 2 * Δ)]
    have hρb : l * (2 * ρ ^ 2) ≤ l * (2 * (Δ * b)) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [hρ]) hl0.le
    have heq : 2 * l ^ 2 * (D ^ 2 / (2 * l * Δ)) * (2 * Δ) = l * (2 * D ^ 2) := by
      field_simp
    linarith only [hρb, heq, mul_le_mul_of_nonneg_left hd2 hl0.le]
  have hcube : (2 * (9 * K) / 3) * (b ^ 3 - c ^ 3) ≤ 6 * K * (T * b) := by
    rw [hTb]
    linarith only [mul_nonneg hK (pow_nonneg hc 3)]
  have hTB : 2 * T * B * Δ ≤ 2 * B * (T * b) := by
    have hT0 : 0 ≤ T := by rw [← hb2]; positivity
    linarith only [mul_le_mul_of_nonneg_left hΔb (by positivity : 0 ≤ 2 * T * B)]
  have hl2 : 0 ≤ 2 * l ^ 2 := by positivity
  linarith only [hconn, hkin, hcube, htail, hX, hX0, hTB,
    mul_le_mul_of_nonneg_left hM hl2]

namespace ObservedHistory

variable (H : EventData.ObservedHistory.{u})

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_head_tail_split_of_mem_regularizedC1ActionValues
    {last : Fin (H.eventCount + 1)} (hle : (0 : Fin (H.eventCount + 1)) ≤ last) {T B c L : ℝ}
    (hc0 : 0 ≤ c) (hcb : c ≤ Real.sqrt T) (hcdom : T - c ^ 2 ∈ H.stageDomain 0)
    (hscalar : ∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (p : (H.stage last).Carrier) (q₀ : (H.stage 0).Carrier)
    (hL : L ∈ H.regularizedC1ActionValues 0 last hle T 0 (Real.sqrt T) p q₀) :
    ∃ (α₀ : ℝ → (H.stage 0).Carrier) (x₁ : ℝ),
      ContMDiffOn 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 α₀ (Icc c (Real.sqrt T)) ∧
      IntervalIntegrable (H.stageRegularizedLagrangian 0 T α₀) volume c (Real.sqrt T) ∧
      α₀ (Real.sqrt T) = q₀ ∧
      (x₁ : WithTop ℝ) ∈ H.regularizedActionValues 0 last hle T B 0 c p (α₀ c) ∧
      L = x₁ + H.stageRegularizedAction 0 T α₀ c (Real.sqrt T) := by
  classical
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.sqrt T := ⟨_, rfl⟩
  rw [← hbdef] at hL hcb ⊢
  obtain ⟨-, hb0, hupperIcc, hpast, α, hα, hint, hαp, hαq, hnodes, hsum⟩ := hL
  have hαAC (j : H.StageInterval 0 last) : Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (α j)
      (H.regularizedStageStart T 0 j.val) (H.regularizedStageEnd T b j.val) :=
    Manifold.absolutelyContinuousOnInterval_of_contMDiffOn (hα j).contMDiffOn
  have hfloor0 (s : ℝ)
      (hs : s ∈ Ioo (H.regularizedStageStart T 0 0) (H.regularizedStageEnd T b 0))
      (x : (H.stage 0).Carrier) : -B ≤ metricScalarAt (H.stageMetric 0 (T - s ^ 2)) x :=
    hscalar 0 _ (H.mapsTo_regularizedStage_Ioo T 0 b 0 hs) x
  have hext : H.regularizedExtendedAction 0 last T B 0 b α = (L : WithTop ℝ) := by
    rw [H.regularizedExtendedAction_eq_sum_action 0 last le_rfl hb0 hupperIcc hpast α hint
      (fun j => (ae_restrict_mem measurableSet_Ioo).mono fun s hs =>
        hscalar j.val _ (H.mapsTo_regularizedStage_Ioo T 0 b j.val hs) _), hsum]
  have hsplit := EventData.ObservedHistory.regularizedExtendedAction_eq_add_at_parameter (H := H) (first := 0)
    (last := last) 0 le_rfl hle (T := T) (B := B) (u := 0) (v := b) (c := c) le_rfl hc0 hcb
    hcdom hfloor0 α hαAC
  rw [hext] at hsplit
  have hA₁mem := EventData.ObservedHistory.mem_regularizedActionValues_upper_restrict (H := H) (first := 0) (last := last)
    0 le_rfl hle (T := T) (B := B) (u := 0) (v := b) (c := c) le_rfl hc0 hcb hupperIcc hpast
    hcdom α hαAC hnodes
  let j₀ : H.StageInterval 0 last := ⟨0, le_rfl, hle⟩
  have hbdom : T - b ^ 2 ∈ H.stageDomain 0 := hpast
  have hcIcc : T - c ^ 2 ∈ Icc (H.time 0) (H.stageEndTime 0) :=
    ⟨H.time_le_of_mem_stageDomain hcdom, H.le_stageEndTime_of_mem_stageDomain hcdom⟩
  have hstart0 : H.regularizedStageStart T 0 0 ≤ c := by
    have hh := (H.regularizedStage_bounds le_rfl hc0 hupperIcc hcdom j₀).2.1
    rwa [H.regularizedStageEnd_eq_of_mem_stageDomain hc0 hcdom] at hh
  have hend0 : H.regularizedStageEnd T b 0 = b :=
    H.regularizedStageEnd_eq_of_mem_stageDomain hb0 hbdom
  have hstartc : H.regularizedStageStart T c 0 = c :=
    H.regularizedStageStart_eq_of_mem_Icc hc0 hcIcc
  have hint₀ : IntervalIntegrable (H.stageRegularizedLagrangian 0 T (α j₀)) volume c b := by
    have hh := hint j₀
    change IntervalIntegrable (H.stageRegularizedLagrangian 0 T (α j₀)) volume
      (H.regularizedStageStart T 0 0) (H.regularizedStageEnd T b 0) at hh
    rw [hend0] at hh
    exact hh.mono_set (by
      rw [uIcc_of_le hcb, uIcc_of_le (hstart0.trans hcb)]
      exact Icc_subset_Icc hstart0 le_rfl)
  have hsub : Subsingleton (H.StageInterval 0 0) :=
    ⟨fun i k => Subtype.ext ((le_antisymm i.property.2 i.property.1).trans
      (le_antisymm k.property.2 k.property.1).symm)⟩
  have hY : H.regularizedExtendedAction 0 0 T B c b
      (fun j => α ⟨j.val, j.property.1, j.property.2.trans hle⟩) =
        ((H.stageRegularizedAction 0 T (α j₀) c b : ℝ) : WithTop ℝ) := by
    rw [H.regularizedExtendedAction_eq_sum_action 0 0 hc0 hcb hcIcc hbdom _ ?_ ?_]
    · rw [Fintype.sum_subsingleton _ (⟨0, le_rfl, le_rfl⟩ : H.StageInterval 0 0)]
      change ((H.stageRegularizedAction 0 T (α j₀) (H.regularizedStageStart T c 0)
        (H.regularizedStageEnd T b 0) : ℝ) : WithTop ℝ) = _
      rw [hstartc, hend0]
    · intro j
      obtain ⟨jv, hj1, hj2⟩ := j
      obtain rfl : jv = 0 := le_antisymm hj2 hj1
      change IntervalIntegrable (H.stageRegularizedLagrangian 0 T (α j₀)) volume
        (H.regularizedStageStart T c 0) (H.regularizedStageEnd T b 0)
      rw [hstartc, hend0]
      exact hint₀
    · intro j
      refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
      exact hscalar j.val _ (H.mapsTo_regularizedStage_Ioo T c b j.val hs) _
  rw [hY] at hsplit
  obtain ⟨X, hXdef⟩ : ∃ X : WithTop ℝ, X = H.regularizedExtendedAction 0 last T B 0 c
      (fun j => α ⟨j.val, (le_refl (0 : Fin (H.eventCount + 1))).trans j.property.1,
        j.property.2⟩) := ⟨_, rfl⟩
  rw [← hXdef] at hsplit hA₁mem
  have hXtop : X ≠ ⊤ := by
    intro htop
    rw [htop, WithTop.top_add] at hsplit
    exact WithTop.coe_ne_top hsplit
  obtain ⟨x₁, hx₁⟩ := WithTop.ne_top_iff_exists.mp hXtop
  rw [← hx₁, ← WithTop.coe_add] at hsplit
  refine ⟨α j₀, x₁, (hα j₀).contMDiffOn, hint₀, hαq, ?_, WithTop.coe_injective hsplit⟩
  rw [hx₁, ← hαp]
  exact hA₁mem

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.coe_stageRegularizedAction_mem_regularizedActionValues_stage_zero
    {T B c b : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ b) (hb0 : 0 ≤ b)
    (hcdom : T - c ^ 2 ∈ H.stageDomain 0) (hbdom : T - b ^ 2 ∈ H.stageDomain 0)
    (hscalar : ∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (γ : ℝ → (H.stage 0).Carrier) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hint : IntervalIntegrable (H.stageRegularizedLagrangian 0 T γ) volume c b) :
    ((H.stageRegularizedAction 0 T γ c b : ℝ) : WithTop ℝ) ∈
      H.regularizedActionValues 0 0 le_rfl T B c b (γ c) (γ b) := by
  classical
  have hcIcc : T - c ^ 2 ∈ Icc (H.time 0) (H.stageEndTime 0) :=
    ⟨H.time_le_of_mem_stageDomain hcdom, H.le_stageEndTime_of_mem_stageDomain hcdom⟩
  have hend0 : H.regularizedStageEnd T b 0 = b :=
    H.regularizedStageEnd_eq_of_mem_stageDomain hb0 hbdom
  have hstartc : H.regularizedStageStart T c 0 = c :=
    H.regularizedStageStart_eq_of_mem_Icc hc0 hcIcc
  have hsub : Subsingleton (H.StageInterval 0 0) :=
    ⟨fun i k => Subtype.ext ((le_antisymm i.property.2 i.property.1).trans
      (le_antisymm k.property.2 k.property.1).symm)⟩
  let j₀ : H.StageInterval 0 0 := ⟨0, le_rfl, le_rfl⟩
  let β : (j : H.StageInterval 0 0) → ℝ → (H.stage j.val).Carrier := fun j =>
    (Subsingleton.elim j₀ j) ▸ γ
  refine ⟨hc0, hcb, hcIcc, hbdom, β, ?_, rfl, rfl,
    fun i _ hl => absurd hl (not_le.mpr (Fin.succ_pos i)), ?_⟩
  · intro j
    obtain ⟨jv, hj1, hj2⟩ := j
    obtain rfl : jv = 0 := le_antisymm hj2 hj1
    exact Manifold.absolutelyContinuousOnInterval_of_contMDiffOn hγ.contMDiffOn
  rw [H.regularizedExtendedAction_eq_sum_action 0 0 hc0 hcb hcIcc hbdom _ ?_ ?_]
  · rw [Fintype.sum_subsingleton _ (⟨0, le_rfl, le_rfl⟩ : H.StageInterval 0 0)]
    change ((H.stageRegularizedAction 0 T γ (H.regularizedStageStart T c 0)
      (H.regularizedStageEnd T b 0) : ℝ) : WithTop ℝ) = _
    rw [hstartc, hend0]
  · intro j
    obtain ⟨jv, hj1, hj2⟩ := j
    obtain rfl : jv = 0 := le_antisymm hj2 hj1
    change IntervalIntegrable (H.stageRegularizedLagrangian 0 T γ) volume
      (H.regularizedStageStart T c 0) (H.regularizedStageEnd T b 0)
    rw [hstartc, hend0]
    exact hint
  · intro j
    refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
    exact hscalar j.val _ (H.mapsTo_regularizedStage_Ioo T c b j.val hs) _

end ObservedHistory

section StageZero

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {e : ℝ} (G : P.IncomingSlab 0 e)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.metric_inner_le_exp_of_curvature_bound {K θ : ℝ}
    (hK : 0 ≤ K) (hθ : 0 < θ) (hθe : θ < e)
    (hRm : ∀ τ ∈ Icc 0 θ, ∀ x : P.Carrier,
      normSq0S (G.flow.metric τ) x 4 (G.flow.rm04 τ x) ≤ K ^ 2)
    (τ : ℝ) (hτ : τ ∈ Icc 0 θ) (x : P.Carrier) (w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (Real.exp (18 * K * θ))⁻¹ * (G.flow.metric 0).inner x w w ≤
        (G.flow.metric τ).inner x w w ∧
      (G.flow.metric τ).inner x w w ≤
        Real.exp (18 * K * θ) * (G.flow.metric 0).inner x w w := by
  have hcarrier : Icc (0 : ℝ) θ ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 e G.lt).carrier :=
    fun τ hτ => ⟨hτ.1, hτ.2.trans_lt hθe⟩
  have hregular : Ioo (0 : ℝ) θ ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 e G.lt).regular :=
    fun τ hτ => ⟨hτ.1, hτ.2.trans hθe⟩
  have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hbd := metric_inner_exp_bounds_of_curvature_bound G.flow G.equation hcarrier hregular x
    (fun r hr => hRm r hr x) hτ ⟨le_rfl, hθ.le⟩ w
  rw [hdim, Real.sqrt_sq hK, sub_zero, abs_of_nonneg hτ.1] at hbd
  have hexp : 2 * (3 : ℝ) ^ 2 * K * τ ≤ 18 * K * θ := by
    linarith only [mul_le_mul_of_nonneg_left hτ.2 hK]
  have hnn := metric_inner_self_nonneg (G.flow.metric 0) x w
  constructor
  · refine le_trans ?_ hbd.1
    apply mul_le_mul_of_nonneg_right _ hnn
    rw [← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith only [hexp])
  · refine hbd.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ hnn
    exact Real.exp_le_exp.mpr hexp

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.scalar_le_of_curvature_bound {K τ : ℝ} (hK : 0 ≤ K)
    (x : P.Carrier)
    (hRm : normSq0S (G.flow.metric τ) x 4 (G.flow.rm04 τ x) ≤ K ^ 2) :
    G.flow.scalar τ x ≤ 9 * K := by
  have hdim : (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) = 3 := by norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hh := scalar_abs_le_rm (G.flow.metric τ) x
  have hn : Real.sqrt (normSq0S (G.flow.metric τ) x 4
      (metricRm04At (G.flow.metric τ) x)) ≤ K := by
    rw [← metricRm04_apply]
    exact Real.sqrt_le_iff.mpr ⟨hK, hRm⟩
  change metricScalarAt (G.flow.metric τ) x ≤ 9 * K
  have hdim' : (Module.finrank ℝ (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) : ℝ) = 3 := hdim
  rw [hdim'] at hh
  linarith only [hh, hn, le_abs_self (metricScalarAt (G.flow.metric τ) x)]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.intervalIntegrable_lRegularizedLagrangian_of_contMDiff
    (T c b : ℝ) (hcb : c ≤ b) (γ : ℝ → P.Carrier) (hγ : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ)
    (hclock : ∀ s ∈ Icc c b, T - s ^ 2 ∈ Ico 0 e) :
    IntervalIntegrable (Perelman.lRegularizedLagrangian G.flow T γ) volume c b := by
  let _ : TopologicalSpace.MetrizableSpace P.Carrier := Manifold.metrizableSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel _
  let _ : PseudoMetricSpace P.Carrier := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  exact Perelman.intervalIntegrable_lRegularizedLagrangian_of_contMDiffOn_one_of_carrier G.flow
    G.equation.smoothMetric ⟨G.equation.scalarCont⟩ T c b hcb γ hγ.contMDiffOn hclock

end StageZero

namespace ObservedHistory

variable (H : EventData.ObservedHistory.{u})

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.regularizedCost_le_of_initial_tail_replacement
    {last : Fin (H.eventCount + 1)} (hle : (0 : Fin (H.eventCount + 1)) ≤ last)
    {T B K θ e L ρ : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hθ : 0 < θ) (hθT : θ < T) (hθe : θ < e)
    (hθdom : θ ∈ H.stageDomain 0)
    (hscalar : ∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.stageDomain j,
      ∀ x : (H.stage j).Carrier, -B ≤ metricScalarAt (H.stageMetric j s) x)
    (G : (H.stage 0).IncomingSlab 0 e) (hG0 : G.flow.metric 0 = H.initialMetric 0)
    (hGstage : ∀ s ∈ Ioo 0 e, H.stageMetric 0 s = G.flow.metric s)
    (hRm : ∀ τ ∈ Icc 0 θ, ∀ x : (H.stage 0).Carrier,
      normSq0S (G.flow.metric τ) x 4 (G.flow.rm04 τ x) ≤ K ^ 2)
    (p : (H.stage last).Carrier) (q₀ q : (H.stage 0).Carrier)
    (hL : L ∈ H.regularizedC1ActionValues 0 last hle T 0 (Real.sqrt T) p q₀)
    (hq : riemannianEDistOf (H.initialMetric 0) q₀ q < ENNReal.ofReal ρ)
    (hρ : ρ ^ 2 ≤ (Real.sqrt T - Real.sqrt (T - θ)) * Real.sqrt T) :
    H.regularizedCost 0 last hle T B 0 (Real.sqrt T) p q ≤
      ((L + 2 * Real.exp (18 * K * θ) ^ 2 *
          (L + (2 * B / 3) * (T * Real.sqrt T) + 2 * B * (T * Real.sqrt T)) +
        2 * B * (T * Real.sqrt T) + 6 * K * (T * Real.sqrt T) +
        Real.exp (18 * K * θ) * Real.sqrt T : ℝ) : WithTop ℝ) := by
  classical
  have hT : 0 < T := hθ.trans hθT
  have hcdom0 : T - Real.sqrt (T - θ) ^ 2 ∈ H.stageDomain 0 := by
    rw [Real.sq_sqrt (by linarith), sub_sub_cancel]
    exact hθdom
  have hcb0 : Real.sqrt (T - θ) < Real.sqrt T := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  obtain ⟨α₀, x₁, hα₀, hint₀, hαq, hA₁, hLx⟩ :=
    H.exists_head_tail_split_of_mem_regularizedC1ActionValues hle (Real.sqrt_nonneg _) hcb0.le
      hcdom0 hscalar p q₀ hL
  obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = Real.exp (18 * K * θ) := ⟨_, rfl⟩
  rw [← hldef]
  have hl : 1 ≤ l := hldef ▸ Real.one_le_exp (by positivity)
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = Real.sqrt T := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.sqrt (T - θ) := ⟨_, rfl⟩
  have hupperIcc : T - (0 : ℝ) ^ 2 ∈ Icc (H.time last) (H.stageEndTime last) := hL.2.2.1
  rw [← hbdef, ← hcdef] at hρ hα₀ hint₀ hLx hcb0
  rw [← hbdef] at hαq
  rw [← hcdef] at hA₁ hcdom0
  rw [← hbdef]
  have hb : 0 < b := hbdef ▸ Real.sqrt_pos.mpr hT
  have hc0 : 0 ≤ c := hcdef ▸ Real.sqrt_nonneg _
  have hcb : c < b := hcb0
  have hb2 : b ^ 2 = T := by rw [hbdef]; exact Real.sq_sqrt hT.le
  have hc2 : c ^ 2 = T - θ := by rw [hcdef]; exact Real.sq_sqrt (by linarith)
  have htime0 : H.time 0 = 0 := H.time_zero
  have hθend : θ ≤ H.stageEndTime 0 := H.le_stageEndTime_of_mem_stageDomain hθdom
  have hmid (τ : ℝ) (h0 : 0 < τ) (hτ : τ < θ) : τ ∈ H.stageDomain 0 :=
    H.mem_stageDomain_of_mem_Ioo ⟨by rw [htime0]; exact h0, hτ.trans_le hθend⟩
  have hclockIcc (s : ℝ) (hs : s ∈ Icc c b) : T - s ^ 2 ∈ Icc 0 θ := by
    have h1 := pow_le_pow_left₀ hc0 hs.1 2
    have h2 := pow_le_pow_left₀ (hc0.trans hs.1) hs.2 2
    constructor <;> linarith only [h1, h2, hb2, hc2]
  have hclockIoo (s : ℝ) (hs : s ∈ Ioo c b) : T - s ^ 2 ∈ Ioo 0 θ := by
    have h1 := (sq_lt_sq₀ hc0 (hc0.trans hs.1.le)).mpr hs.1
    have h2 := (sq_lt_sq₀ (hc0.trans hs.1.le) hb.le).mpr hs.2
    constructor <;> linarith only [h1, h2, hb2, hc2]
  have hlag (γ : ℝ → (H.stage 0).Carrier) (s : ℝ) (hs : s ∈ Ioo c b) :
      H.stageRegularizedLagrangian 0 T γ s = Perelman.lRegularizedLagrangian G.flow T γ s := by
    have hτ := hclockIoo s hs
    unfold EventData.ObservedHistory.stageRegularizedLagrangian Perelman.lRegularizedLagrangian DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
    rw [hGstage (T - s ^ 2) ⟨hτ.1, hτ.2.trans hθe⟩]
  have hcompare := G.metric_inner_le_exp_of_curvature_bound hK hθ hθe hRm
  rw [hG0, ← hldef] at hcompare
  obtain ⟨a₂, ha₂def⟩ : ∃ a : ℝ, a = H.stageRegularizedAction 0 T α₀ c b := ⟨_, rfl⟩
  rw [← ha₂def] at hLx
  have hhead : -(2 * B / 3) * (c ^ 3 - 0 ^ 3) ≤ x₁ :=
    WithTop.coe_le_coe.mp (H.regularizedActionValues_ge 0 last hle T B 0 c _ _ hA₁)
  have ha₂G : a₂ = Perelman.lRegularizedAction G.flow T α₀ c b := by
    rw [ha₂def]
    exact intervalIntegral.integral_congr_Ioo_of_le hcb.le (fun s hs => hlag α₀ s hs)
  have hLagG : IntervalIntegrable (Perelman.lRegularizedLagrangian G.flow T α₀) volume c b :=
    hint₀.congr_uIoo (by rw [uIoo_of_le hcb.le]; exact fun s hs => hlag α₀ s hs)
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : ℝ, Δ = b - c := ⟨_, rfl⟩
  rw [← hΔdef] at hρ
  have hΔ : 0 < Δ := by rw [hΔdef]; exact sub_pos.mpr hcb
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
      D = (riemannianEDistOf (H.initialMetric 0) (α₀ c) (α₀ b)).toReal := ⟨_, rfl⟩
  have htailG :=
    Perelman.lRegularizedAction_ge_riemannianEDistOf_sq_div_add_constant_of_interior_bounds
      G.flow T α₀ (c := l⁻¹) (C := -(2 * T * B)) hcb (inv_nonneg.mpr (zero_le_one.trans hl))
      (H.initialMetric 0) hα₀
      (fun s hs => (hcompare (T - s ^ 2) (Ioo_subset_Icc_self (hclockIoo s hs)) _ _).1)
      (fun s hs => by
        have hτ := hclockIoo s hs
        have hR := hscalar 0 (T - s ^ 2) (hmid _ hτ.1 hτ.2) (α₀ s)
        rw [hGstage (T - s ^ 2) ⟨hτ.1, hτ.2.trans hθe⟩] at hR
        have hs2 : s ^ 2 ≤ T := by linarith only [hτ.1]
        change -(2 * T * B) ≤ 2 * s ^ 2 * metricScalarAt (G.flow.metric (T - s ^ 2)) (α₀ s)
        linarith only [mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 * s ^ 2),
          mul_le_mul_of_nonneg_right hs2 (by positivity : 0 ≤ 2 * B)])
      hLagG
  rw [← ha₂G, ← hDdef, ← hΔdef] at htailG
  have htail : D ^ 2 / (2 * l * Δ) - 2 * T * B * Δ ≤ a₂ := by
    have heq : l⁻¹ * D ^ 2 / (2 * Δ) = D ^ 2 / (2 * l * Δ) := by
      field_simp
    linarith only [htailG, heq]
  have hDfin : riemannianEDistOf (H.initialMetric 0) (α₀ c) (α₀ b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (edistOf_le_budget (H.initialMetric 0) hcb.le hα₀
        (integrableOn_inner_mfderiv_self_of_contMDiffOn (H.initialMetric 0) hα₀) le_rfl)
  have hρpos : 0 < ρ := by
    by_contra hn
    rw [ENNReal.ofReal_of_nonpos (not_lt.mp hn)] at hq
    exact ENNReal.not_lt_zero hq
  obtain ⟨x, hxdef⟩ : ∃ x, x = α₀ c := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; exact ENNReal.toReal_nonneg
  have hxq : riemannianEDistOf (H.initialMetric 0) x q ≤ ENNReal.ofReal (D + ρ) := by
    have hxq₀ : riemannianEDistOf (H.initialMetric 0) x q₀ = ENNReal.ofReal D := by
      rw [hxdef, ← hαq, hDdef]
      exact (ENNReal.ofReal_toReal hDfin).symm
    calc riemannianEDistOf (H.initialMetric 0) x q
        ≤ riemannianEDistOf (H.initialMetric 0) x q₀ +
          riemannianEDistOf (H.initialMetric 0) q₀ q :=
          riemannianEDistOf_triangle (H.initialMetric 0) x q₀ q
      _ ≤ ENNReal.ofReal D + ENNReal.ofReal ρ := add_le_add hxq₀.le hq.le
      _ = ENNReal.ofReal (D + ρ) := (ENNReal.ofReal_add hD0 hρpos.le).symm
  have hxqR : riemannianEDistOf (H.initialMetric 0) x q < ENNReal.ofReal (D + ρ + 1) :=
    hxq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  obtain ⟨γ, hγ, hγc, hγb, -, hγact⟩ := Perelman.exists_lRegularizedAction_le_of_compact_ball
    G.flow G.equation T (H.initialMetric 0) x q (Λ := l) (C := 9 * K) hcb hxqR
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
    (fun s hs => ⟨(hclockIcc s hs).1, (hclockIcc s hs).2.trans_lt hθe⟩)
    (fun s hs z _ w => (hcompare (T - s ^ 2) (Ioo_subset_Icc_self (hclockIoo s hs)) z w).2)
    (fun s hs z _ => G.scalar_le_of_curvature_bound hK z
      (hRm _ (Ioo_subset_Icc_self (hclockIoo s hs)) z))
  rw [← hΔdef] at hγact
  have hγC1 : ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 γ := hγ.of_le (by norm_num)
  have hγLagG : IntervalIntegrable (Perelman.lRegularizedLagrangian G.flow T γ) volume c b :=
    G.intervalIntegrable_lRegularizedLagrangian_of_contMDiff T c b hcb.le γ hγC1
      (fun s hs => ⟨(hclockIcc s hs).1, (hclockIcc s hs).2.trans_lt hθe⟩)
  have hγLag : IntervalIntegrable (H.stageRegularizedLagrangian 0 T γ) volume c b :=
    hγLagG.congr_uIoo (by rw [uIoo_of_le hcb.le]; exact fun s hs => (hlag γ s hs).symm)
  have hbdom : T - b ^ 2 ∈ H.stageDomain 0 := by
    rw [hb2, sub_self]
    simpa only [htime0] using H.time_mem_stageDomain 0
  have hZmem := H.coe_stageRegularizedAction_mem_regularizedActionValues_stage_zero
    (B := B) hc0 hcb.le hb.le hcdom0 hbdom hscalar γ hγC1 hγLag
  have haγ : H.stageRegularizedAction 0 T γ c b = Perelman.lRegularizedAction G.flow T γ c b :=
    intervalIntegral.integral_congr_Ioo_of_le hcb.le (fun s hs => hlag γ s hs)
  rw [hγc, hγb, haγ] at hZmem
  have hcomp := (EventData.ObservedHistory.mem_regularizedActionValues_split_at_parameter (H := H) hle 0 le_rfl hle
    (T := T) (B := B) (u := 0) (v := b) (c := c)
    (A := ((x₁ + Perelman.lRegularizedAction G.flow T γ c b : ℝ) : WithTop ℝ)) le_rfl hc0
    hcb.le hupperIcc hbdom hcdom0
    (fun s hs z => hscalar 0 _ (H.mapsTo_regularizedStage_Ioo T 0 b 0 hs) z) p q).mpr
    ⟨x, (x₁ : WithTop ℝ), _, hxdef ▸ hA₁, hZmem, (WithTop.coe_add _ _).symm⟩
  refine (H.regularizedCost_le_of_competitor 0 last hle T B 0 b p q hcomp).trans ?_
  apply WithTop.coe_le_coe.mpr
  have hd0 : 0 ≤ (riemannianEDistOf (H.initialMetric 0) x q).toReal := ENNReal.toReal_nonneg
  have hdD : (riemannianEDistOf (H.initialMetric 0) x q).toReal ≤ D + ρ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hxq
  have hbudget := tail_replacement_budget (L := L) (a₂ := a₂)
    (aγ := Perelman.lRegularizedAction G.flow T γ c b) (D := D)
    (d := (riemannianEDistOf (H.initialMetric 0) x q).toReal) (ρ := ρ) (l := l) (Δ := Δ)
    (T := T) (B := B) (K := K) (b := b) (c := c) hl hB hK hΔ (by rw [hΔdef]; linarith only [hc0]) hc0
    hcb.le hb2 hd0 hdD hρ htail (by rw [hLx]; linarith only [hhead]) hγact
  rw [hLx] at hbudget ⊢
  linarith only [hbudget]

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end RegularizedCostTailReplacement

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem incomingSlab_cast_metric' {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b finish : ℝ}
    (h : a = b) (G : P.IncomingSlab a finish) :
    (h ▸ G : P.IncomingSlab b finish).flow.metric = G.flow.metric := by
  cases h
  rfl

private theorem stageEndTime_zero_ge_min (H : EventData.ObservedHistory.{u}) {a : ℝ}
    (ha : ∀ i : Fin H.eventCount, a ≤ H.time i.succ) :
    min a H.horizon ≤ H.stageEndTime 0 := by
  cases h : (0 : Fin (H.eventCount + 1)) using Fin.lastCases with
  | last => rw [H.stageEndTime_last]; exact min_le_right _ _
  | cast i => rw [H.stageEndTime_castSucc]; exact (min_le_left _ _).trans (ha i)

private theorem cost_budget_le {L t θ θ₀ K Bf B : ℝ} (hK : 0 ≤ K) (hBf : 0 ≤ Bf)
    (ht : 0 < t) (htB : t ≤ B) (hθθ₀ : θ ≤ θ₀) (hL : L ≤ 3 * Real.sqrt t) :
    L + 2 * Real.exp (18 * K * θ) ^ 2 *
        (L + (2 * Bf / 3) * (t * Real.sqrt t) + 2 * Bf * (t * Real.sqrt t)) +
      2 * Bf * (t * Real.sqrt t) + 6 * K * (t * Real.sqrt t) +
      Real.exp (18 * K * θ) * Real.sqrt t ≤
    (3 + 2 * Real.exp (18 * K * θ₀) ^ 2 * (3 + (2 * Bf / 3) * B + 2 * Bf * B) +
      2 * Bf * B + 6 * K * B + Real.exp (18 * K * θ₀)) * Real.sqrt t := by
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
  have hts : t * Real.sqrt t ≤ B * Real.sqrt t := mul_le_mul_of_nonneg_right htB hs
  have hl : Real.exp (18 * K * θ) ≤ Real.exp (18 * K * θ₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθθ₀ (mul_nonneg (by norm_num) hK))
  have hl0 : 0 ≤ Real.exp (18 * K * θ) := (Real.exp_pos _).le
  have hl2 : Real.exp (18 * K * θ) ^ 2 ≤ Real.exp (18 * K * θ₀) ^ 2 :=
    pow_le_pow_left₀ hl0 hl 2
  set Y := 3 * Real.sqrt t + (2 * Bf / 3) * (B * Real.sqrt t) + 2 * Bf * (B * Real.sqrt t)
    with hY
  have hB0 : 0 ≤ B := ht.le.trans htB
  have hBs : 0 ≤ B * Real.sqrt t := mul_nonneg hB0 hs
  have hY0 : 0 ≤ Y := by
    rw [hY]
    have h2Bf : 0 ≤ 2 * Bf := mul_nonneg (by norm_num) hBf
    have h2Bf3 : 0 ≤ 2 * Bf / 3 := div_nonneg h2Bf (by norm_num)
    nlinarith [mul_nonneg h2Bf3 hBs, mul_nonneg h2Bf hBs]
  have hX : L + (2 * Bf / 3) * (t * Real.sqrt t) + 2 * Bf * (t * Real.sqrt t) ≤ Y := by
    have h1 := mul_le_mul_of_nonneg_left hts (div_nonneg (mul_nonneg (by norm_num) hBf) (by norm_num) : 0 ≤ 2 * Bf / 3)
    have h2 := mul_le_mul_of_nonneg_left hts (mul_nonneg (by norm_num) hBf : 0 ≤ 2 * Bf)
    linarith
  have hmid : 2 * Real.exp (18 * K * θ) ^ 2 *
      (L + (2 * Bf / 3) * (t * Real.sqrt t) + 2 * Bf * (t * Real.sqrt t)) ≤
      2 * Real.exp (18 * K * θ₀) ^ 2 * Y :=
    (mul_le_mul_of_nonneg_left hX (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hY0)
  have h3 := mul_le_mul_of_nonneg_left hts (mul_nonneg (by norm_num) hBf : 0 ≤ 2 * Bf)
  have h4 := mul_le_mul_of_nonneg_left hts (mul_nonneg (by norm_num) hK : 0 ≤ 6 * K)
  have h5 := mul_le_mul_of_nonneg_right hl hs
  have heq : (3 + 2 * Real.exp (18 * K * θ₀) ^ 2 * (3 + (2 * Bf / 3) * B + 2 * Bf * B) +
      2 * Bf * B + 6 * K * B + Real.exp (18 * K * θ₀)) * Real.sqrt t =
      3 * Real.sqrt t + 2 * Real.exp (18 * K * θ₀) ^ 2 * Y + 2 * Bf * (B * Real.sqrt t) +
        6 * K * (B * Real.sqrt t) + Real.exp (18 * K * θ₀) * Real.sqrt t := by
    rw [hY]
    ring
  rw [heq]
  linarith

private theorem sq_le_tail_gap_mul_sqrt {t θ c : ℝ} (ht : 0 < t) (hθt : θ ≤ t)
    (hct : c ^ 2 * t ≤ θ / 2) :
    (c * Real.sqrt t) ^ 2 ≤ (Real.sqrt t - Real.sqrt (t - θ)) * Real.sqrt t := by
  have h := DifferentialGeometry.Analysis.sq_mul_le_sqrt_sub_mul_sqrt
    (t := t) (theta := θ) (c := c) ht hθt hct
  simpa [mul_pow, Real.sq_sqrt ht.le] using h

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : MeasurableSpace P.Carrier :=
  borel P.Carrier

private theorem time_succ_ge_of_initialIdentification {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g₀ : P₀.Metric} {aS : ℝ}
    (hsing : ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P₀ g₀ H →
      (∀ j : Fin H.eventCount, (H.event j).incoming.SingularEndpoint) →
      ∀ (last : Fin (H.eventCount + 1)) (s : ℝ)
        (G : (H.stage last).IncomingSlab (H.time last) s),
      G.flow.metric (H.time last) = H.initialMetric last →
      G.SingularEndpoint → aS ≤ s)
    (H : EventData.ObservedHistory.{u}) (A : InitialIdentification P₀ g₀ H)
    (hsingH : ∀ j : Fin H.eventCount, (H.event j).incoming.SingularEndpoint)
    (i : Fin H.eventCount) : aS ≤ H.time i.succ := by
  let j : Fin H.eventCount := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have hfirst := hsing H A hsingH j.castSucc (H.time j.succ) (H.event j).incoming
    (H.event_initial j) (hsingH j)
  exact hfirst.trans (H.time_strictMono.monotone
    (show j.succ ≤ i.succ from Nat.succ_le_succ (Nat.zero_le _)))

theorem exists_stage_zero_window_of_initialIdentification (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (g₀ : P₀.Metric) {aS η K : ℝ}
    (hsing : ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P₀ g₀ H →
      (∀ j : Fin H.eventCount, (H.event j).incoming.SingularEndpoint) →
      ∀ (last : Fin (H.eventCount + 1)) (s : ℝ)
        (G : (H.stage last).IncomingSlab (H.time last) s),
      G.flow.metric (H.time last) = H.initialMetric last →
      G.SingularEndpoint → aS ≤ s)
    (hcurv : ∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P₀ g₀ H →
      ∀ (e : ℝ) (G : (H.stage 0).IncomingSlab 0 e),
        G.flow.metric 0 = H.initialMetric 0 →
        ∀ τ, 0 ≤ τ → τ < e → τ ≤ η → ∀ x : (H.stage 0).Carrier,
          normSq0S (G.flow.metric τ) x 4 (G.flow.rm04 τ x) ≤ K ^ 2)
    (H : EventData.ObservedHistory.{u}) (A : InitialIdentification P₀ g₀ H)
    (hsingH : ∀ j : Fin H.eventCount, (H.event j).incoming.SingularEndpoint)
    {t θ : ℝ} (ht : t ≤ H.horizon) (hθ : 0 < θ) (hθt : θ < t) (hθaS : θ < aS) (hθη : θ ≤ η) :
    ∃ (e : ℝ) (G : (H.stage 0).IncomingSlab 0 e), θ < e ∧ θ ∈ H.stageDomain 0 ∧
      G.flow.metric 0 = H.initialMetric 0 ∧
      (∀ s ∈ Ioo 0 e, H.stageMetric 0 s = G.flow.metric s) ∧
      ∀ τ ∈ Icc 0 θ, ∀ x : (H.stage 0).Carrier,
        normSq0S (G.flow.metric τ) x 4 (G.flow.rm04 τ x) ≤ K ^ 2 := by
  have hgap : min aS H.horizon ≤ H.stageEndTime 0 :=
    stageEndTime_zero_ge_min H (time_succ_ge_of_initialIdentification hsing H A hsingH)
  have hθe : θ < H.stageEndTime 0 := lt_of_lt_of_le (lt_min hθaS (hθt.trans_le ht)) hgap
  have htime0 : H.time 0 = 0 := H.time_zero
  have he0 : H.time 0 < H.stageEndTime 0 := by rw [htime0]; exact hθ.trans hθe
  obtain ⟨G, hG0, hGstage⟩ := EventData.ObservedHistory.exists_incomingSlab_stageMetric (H := H) 0 he0
  let G' : (H.stage 0).IncomingSlab 0 (H.stageEndTime 0) := htime0 ▸ G
  have hG'metric : G'.flow.metric = G.flow.metric := incomingSlab_cast_metric' htime0 G
  have hG'0 : G'.flow.metric 0 = H.initialMetric 0 := by
    rw [hG'metric, ← htime0]
    exact hG0
  refine ⟨H.stageEndTime 0, G', hθe,
    H.mem_stageDomain_of_mem_Ioo ⟨by rw [htime0]; exact hθ, hθe⟩, hG'0, ?_, ?_⟩
  · intro s hs
    rw [hG'metric]
    exact hGstage s (by rw [htime0]; exact hs)
  · intro τ hτ x
    exact hcurv H A _ G' hG'0 τ hτ.1 (hτ.2.trans_lt hθe) (hτ.2.trans hθη) x

private theorem window_radius_sq_le {t θ₀ B c : ℝ} (ht : 0 < t) (htB : t ≤ B) (hθ₀ : 0 < θ₀)
    (hc : 0 ≤ c) (hchalf : c ≤ 1 / 2) (hcθ : c ≤ Real.sqrt θ₀ / (2 * Real.sqrt B)) :
    c ^ 2 * t ≤ (min t θ₀ / 2) / 2 := by
  have hB : 0 < B := ht.trans_le htB
  have h1 : c ^ 2 * t ≤ t / 4 := by
    have := pow_le_pow_left₀ hc hchalf 2
    have hq : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [hq] at this
    have := mul_le_mul_of_nonneg_right this ht.le
    linarith
  have h2 : c ^ 2 * t ≤ θ₀ / 4 := by
    have hsq := pow_le_pow_left₀ hc hcθ 2
    have heq : (Real.sqrt θ₀ / (2 * Real.sqrt B)) ^ 2 = θ₀ / (4 * B) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hθ₀.le, Real.sq_sqrt hB.le]
      ring
    rw [heq] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq ht.le
    have hfrac : θ₀ / (4 * B) * t ≤ θ₀ / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := mul_le_mul_of_nonneg_left htB hθ₀.le
      linarith
    linarith
  have hmin := le_min h1 h2
  have heq : min (t / 4) (θ₀ / 4) = min t θ₀ / 4 :=
    min_div_div_right (by norm_num : (0 : ℝ) ≤ 4) t θ₀
  rw [heq] at hmin
  linarith

private theorem window_radius_le {t B c ρv : ℝ} (htB : t ≤ B) (hB : 0 < B)
    (hρv : 0 < ρv) (hc : c ≤ ρv / Real.sqrt B) : c * Real.sqrt t ≤ ρv := by
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have htE : Real.sqrt t ≤ Real.sqrt B := Real.sqrt_le_sqrt htB
  calc c * Real.sqrt t ≤ ρv / Real.sqrt B * Real.sqrt B :=
        mul_le_mul hc htE (Real.sqrt_nonneg _) (div_pos hρv hsB).le
    _ = ρv := div_mul_cancel₀ ρv hsB.ne'

private theorem ball_volume_eq {κ c t : ℝ} (hκ : 0 ≤ κ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ENNReal.ofReal (κ * c ^ 3 * t ^ (3 / 2 : ℝ)) =
      ENNReal.ofReal κ * ENNReal.ofReal (c * Real.sqrt t) ^ 3 := by
  rw [← ENNReal.ofReal_pow (mul_nonneg hc (Real.sqrt_nonneg _)), ← ENNReal.ofReal_mul hκ]
  congr 1
  rw [mul_pow, ← mul_assoc]
  congr 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht]
  norm_num

theorem exists_uniform_initial_regular_block
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (B : ℝ) (hB : 0 < B) :
    ∃ a₀ C κ₀ : ℝ, 0 < a₀ ∧ 0 < κ₀ ∧
    (∀ (H : EventData.ObservedHistory.{u}), InitialIdentification P₀ g₀ H →
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) ∧
        ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x) ∧
    ∀ (r₀ qcan ρ : ℝ) (Ctime : ℝ≥0), 0 < r₀ → 0 < qcan → 0 < ρ →
    ∃ (δ₀ ε₀ R₀ : ℝ) (m₀ : ℕ), 0 < δ₀ ∧ 0 < ε₀ ∧ 0 < R₀ ∧
    ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ ε₀ → R₀ ≤ p₀.modelRadius → m₀ ≤ p₀.modelOrder →
      p₀.recenterConstant * δbound ≤ 1 / 2 → δbound ≤ δ₀ → ρbound ≤ ρ →
    ∀ (H : RetainedCoreHistory.{u}), Nonempty (InitialIdentification P₀ g₀ H.toHistory) →
      H.horizon < B → H.hasCanonicalCutoffRecords p₀ δbound ρbound →
    ∀ (t : Icc (0 : ℝ) H.toHistory.horizon), 0 < (t : ℝ) →
      HistoryScalarDerivativeBoundBefore H Ctime qcan t →
    ∀ (p : (H.toHistory.stageAt t).Carrier), H.toHistory.isParabolicallyRmControlledBall t p r₀ →
    ∃ U : Set (H.stage 0).Carrier, IsOpen U ∧
      ENNReal.ofReal (κ₀ * (t : ℝ) ^ (3 / 2 : ℝ)) ≤
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier (H.initialMetric 0) U ∧
      ∀ q ∈ U,
        q ∈ H.toHistory.regularMinimizerEndpoints 0 (H.toHistory.activeStage t)
          (Fin.zero_le _) t (3 / a₀) (Real.sqrt t) p ∧
        H.toHistory.regularizedCost 0 (H.toHistory.activeStage t) (Fin.zero_le _) t (3 / a₀) 0
          (Real.sqrt t) p q ≤ ((2 * C * Real.sqrt t : ℝ) : WithTop ℝ) := by
  obtain ⟨a₀, ha₀, hHI⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P₀ g₀
  obtain ⟨aS, haS, hsing⟩ := exists_pos_le_singular_incoming_time_of_initialIdentification P₀ g₀
  obtain ⟨η, K, hη, hK, hcurv⟩ := exists_uniform_stage_zero_curvature_bound P₀ g₀
  obtain ⟨ρv, κv, hρv, hκv, hvol⟩ := exists_initial_small_ball_volume_lower_bound P₀ g₀
  obtain ⟨θ₀, hθ₀def⟩ : ∃ θ₀ : ℝ, θ₀ = min aS η := ⟨_, rfl⟩
  have hθ₀ : 0 < θ₀ := by rw [hθ₀def]; exact lt_min haS hη
  have hBf : 0 ≤ 3 / a₀ := (div_pos (by norm_num : (0 : ℝ) < 3) ha₀).le
  obtain ⟨Cmain, hCmain⟩ : ∃ Cmain : ℝ, Cmain = 3 + 2 * Real.exp (18 * K * θ₀) ^ 2 *
      (3 + (2 * (3 / a₀) / 3) * B + 2 * (3 / a₀) * B) + 2 * (3 / a₀) * B + 6 * K * B +
      Real.exp (18 * K * θ₀) := ⟨_, rfl⟩
  have hCmain0 : 0 ≤ Cmain := by
    have h1 : 0 ≤ 2 * (3 / a₀) * B := mul_nonneg (mul_nonneg (by norm_num) hBf) hB.le
    have h2 : 0 ≤ (2 * (3 / a₀) / 3) * B :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hBf) (by norm_num)) hB.le
    have h3 : 0 ≤ 6 * K * B := mul_nonneg (mul_nonneg (by norm_num) hK) hB.le
    have h4 : 0 ≤ 2 * Real.exp (18 * K * θ₀) ^ 2 *
        (3 + (2 * (3 / a₀) / 3) * B + 2 * (3 / a₀) * B) :=
      mul_nonneg (by positivity) (by linarith)
    have h5 := (Real.exp_pos (18 * K * θ₀)).le
    rw [hCmain]
    linarith
  obtain ⟨c₁, hc₁def⟩ : ∃ c₁ : ℝ, c₁ = min (1 / 2) (min (ρv / Real.sqrt B)
      (Real.sqrt θ₀ / (2 * Real.sqrt B))) := ⟨_, rfl⟩
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hc₁ : 0 < c₁ := by
    rw [hc₁def]
    exact lt_min (by norm_num) (lt_min (div_pos hρv hsB)
      (div_pos (Real.sqrt_pos.mpr hθ₀) (by positivity)))
  have hc₁half : c₁ ≤ 1 / 2 := by rw [hc₁def]; exact min_le_left _ _
  have hc₁v : c₁ ≤ ρv / Real.sqrt B := by
    rw [hc₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc₁θ : c₁ ≤ Real.sqrt θ₀ / (2 * Real.sqrt B) := by
    rw [hc₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a₀, Cmain / 2, κv * c₁ ^ 3, ha₀, mul_pos hκv (pow_pos hc₁ 3), hHI, ?_⟩
  intro r₀ qcan ρ Ctime hr₀ hqcan hρ
  obtain ⟨m₁, R₁, ε₁, δ₁, hR₁, hε₁, hδ₁, hL1⟩ :=
    EventData.ObservedHistory.exists_uniform_initial_spatial_regularizedCost_minimum_lt_three_mul.{u}
      (Real.sqrt B) r₀ qcan a₀ ρ Ctime (Real.sqrt_nonneg _) hr₀ hqcan ha₀ hρ
  obtain ⟨m₂, R₂, ε₂, δ₂, hR₂, hε₂, hδ₂, hA24⟩ :=
    EventData.ObservedHistory.exists_uniform_regularCrossing_minimizer_of_regularizedCost_lt_of_recenter_budget.{u}
      (Cmain * Real.sqrt B + 1) (Real.sqrt B) r₀ qcan a₀ ρ Ctime (Real.sqrt_nonneg _) hr₀ hqcan
      ha₀ hρ
  refine ⟨min δ₁ δ₂, min ε₁ ε₂, max R₁ R₂, max m₁ m₂, lt_min hδ₁ hδ₂, lt_min hε₁ hε₂,
    hR₁.trans_le (le_max_left _ _), ?_⟩
  intro p₀ δbound ρbound haccuracy₀ hradius₀ horder₀ hbudget₀ hδbound hρbound H hid hhor hrec
    t ht hder p hball
  obtain ⟨A⟩ := hid
  obtain ⟨parameters, -, hradius, horder, haccuracy, hrecenter, records, hcanonical, hdelta,
    hneck⟩ := hrec
  have hpc (j : Fin H.eventCount) :
      parameters.recenterConstant * parameters.delta (H.time j.succ) ≤ 1 / 2 := by
    have hrc : 0 ≤ parameters.recenterConstant := by
      linarith [parameters.recenterConstant_ge_four]
    rw [hrecenter] at hrc ⊢
    exact (mul_le_mul_of_nonneg_left (hdelta j) hrc).trans hbudget₀
  have hstart := hHI H.toHistory A
  have htB : (t : ℝ) < B := t.property.2.trans_lt hhor
  have htE : Real.sqrt t ≤ Real.sqrt B := Real.sqrt_le_sqrt htB.le
  obtain ⟨q₀, L, hLmem, -, -, hLlt⟩ := hL1 H.toHistory parameters
    (horder ▸ (le_max_left _ _).trans horder₀) (hradius ▸ (le_max_left _ _).trans hradius₀)
    (haccuracy ▸ haccuracy₀.trans (min_le_left _ _)) hpc
    (fun j => (hdelta j).trans (hδbound.trans (min_le_left _ _)))
    (fun j => (hneck j).trans hρbound) records hstart.1 hstart.2 hcanonical t hder p hball htE
  have hpreserve := H.toHistory.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hstart.1
    hstart.2
  have hscalar (j : Fin (H.eventCount + 1)) (s : ℝ) (hs : s ∈ H.toHistory.stageDomain j)
      (z : (H.stage j).Carrier) : -(3 / a₀) ≤ metricScalarAt (H.toHistory.stageMetric j s) z := by
    have hs0 : 0 ≤ s := (H.toHistory.stageDomain_subset j hs).1
    have hratio : 3 / (a₀ + s) ≤ 3 / a₀ :=
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) ha₀ (le_add_of_nonneg_right hs0)
    have hlow : -(3 / a₀) ≤ -3 / (a₀ + s) := by
      simpa only [neg_div] using neg_le_neg hratio
    exact hlow.trans (hpreserve.1 j s hs z).2
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = min (t : ℝ) θ₀ / 2 := ⟨_, rfl⟩
  have hmin1 := min_le_left (t : ℝ) θ₀
  have hmin2 := min_le_right (t : ℝ) θ₀
  have hmin0 : 0 < min (t : ℝ) θ₀ := lt_min ht hθ₀
  have hθ : 0 < θ := by rw [hθdef]; linarith
  have hθt : θ < t := by rw [hθdef]; linarith
  have hθθ₀ : θ ≤ θ₀ := by rw [hθdef]; linarith
  have hθ₀aS : θ₀ ≤ aS := by rw [hθ₀def]; exact min_le_left _ _
  have hθ₀η : θ₀ ≤ η := by rw [hθ₀def]; exact min_le_right _ _
  have hθaS : θ < aS := by rw [hθdef]; linarith
  obtain ⟨e, G, hθe, hθdom, hG0, hGstage, hRm⟩ :=
    exists_stage_zero_window_of_initialIdentification P₀ g₀ hsing hcurv H.toHistory A
      (fun j => (records j).singular) t.property.2 hθ hθt hθaS (hθθ₀.trans hθ₀η)
  have hρ₁pos : 0 < c₁ * Real.sqrt t := mul_pos hc₁ (Real.sqrt_pos.mpr ht)
  have hρ₁gap : (c₁ * Real.sqrt t) ^ 2 ≤ (Real.sqrt t - Real.sqrt (t - θ)) * Real.sqrt t :=
    sq_le_tail_gap_mul_sqrt ht hθt.le (by
      rw [hθdef]
      exact window_radius_sq_le ht htB.le hθ₀ hc₁.le hc₁half hc₁θ)
  refine ⟨riemannianBallOf (H.initialMetric 0) q₀ (c₁ * Real.sqrt t),
    isOpen_lt (DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist _ q₀) continuous_const, ?_, ?_⟩
  · rw [ball_volume_eq hκv.le hc₁.le t.property.1]
    exact hvol H.toHistory A q₀ _ hρ₁pos (window_radius_le htB.le hB hρv hc₁v)
  · intro q hq
    have hcost := H.toHistory.regularizedCost_le_of_initial_tail_replacement (Fin.zero_le _)
      (T := t) (B := 3 / a₀) (K := K) (θ := θ) (e := e) (L := L) (ρ := c₁ * Real.sqrt t) hBf
      hK hθ hθt hθe hθdom hscalar G hG0 hGstage hRm p q₀ q hLmem hq hρ₁gap
    have hbudget := cost_budget_le (B := B) hK hBf ht htB.le hθθ₀ hLlt.le
    rw [← hCmain] at hbudget
    have hcostC : H.toHistory.regularizedCost 0 (H.toHistory.activeStage t) (Fin.zero_le _) t
        (3 / a₀) 0 (Real.sqrt t) p q ≤ ((Cmain * Real.sqrt t : ℝ) : WithTop ℝ) :=
      hcost.trans (WithTop.coe_le_coe.mpr hbudget)
    refine ⟨?_, hcostC.trans (WithTop.coe_le_coe.mpr (le_of_eq (by ring)))⟩
    apply hA24 H.toHistory parameters (horder ▸ (le_max_right _ _).trans horder₀)
      (hradius ▸ (le_max_right _ _).trans hradius₀)
      (haccuracy ▸ haccuracy₀.trans (min_le_right _ _)) hpc
      (fun j => (hdelta j).trans (hδbound.trans (min_le_right _ _)))
      (fun j => (hneck j).trans hρbound) records hstart.1 hstart.2 t hder p hball 0
      (Fin.zero_le _) (Real.sqrt t) htE (fun i _ _ b => hcanonical i b) q
    refine hcostC.trans_lt (WithTop.coe_lt_coe.mpr ?_)
    have := mul_le_mul_of_nonneg_left htE hCmain0
    linarith

private local instance (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩

private theorem exp_density_mul_volume_eq {t C κ₀ : ℝ} (ht : 0 < t) :
    Real.exp (-C - (3 / 2 : ℝ) * Real.log (Real.sqrt t ^ 2) -
        (3 / 2 : ℝ) * Real.log (4 * Real.pi)) * (κ₀ * t ^ (3 / 2 : ℝ)) =
      κ₀ * Real.exp (-C) * (4 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
  rw [Real.sq_sqrt ht.le, Real.exp_sub, Real.exp_sub]
  have h4 : (0 : ℝ) < 4 * Real.pi := by positivity
  have hpow : t ^ (3 / 2 : ℝ) = Real.exp ((3 / 2 : ℝ) * Real.log t) := by
    rw [Real.rpow_def_of_pos ht, mul_comm]
  have hpow4 : (4 * Real.pi) ^ (-(3 / 2 : ℝ)) =
      (Real.exp ((3 / 2 : ℝ) * Real.log (4 * Real.pi)))⁻¹ := by
    rw [Real.rpow_def_of_pos h4, ← Real.exp_neg]
    ring_nf
  rw [hpow, hpow4]
  have he1 := (Real.exp_pos ((3 / 2 : ℝ) * Real.log t)).ne'
  have he2 := (Real.exp_pos ((3 / 2 : ℝ) * Real.log (4 * Real.pi))).ne'
  field_simp

theorem RetainedCoreHistory.reducedVolume_ge_of_initial_regular_block
    (H : RetainedCoreHistory.{u}) {Bf κ₀ C : ℝ}
    (hfloor : ∀ (j : Fin (H.eventCount + 1)), ∀ s ∈ H.toHistory.stageDomain j,
      ∀ x : (H.stage j).Carrier, -Bf ≤ metricScalarAt (H.toHistory.stageMetric j s) x)
    (t : Icc (0 : ℝ) H.toHistory.horizon) (ht : 0 < (t : ℝ))
    (p : (H.toHistory.stageAt t).Carrier) (U : Set (H.stage 0).Carrier) (hU : IsOpen U)
    (hvol : ENNReal.ofReal (κ₀ * (t : ℝ) ^ (3 / 2 : ℝ)) ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier (H.initialMetric 0) U)
    (hblock : ∀ q ∈ U,
      q ∈ H.toHistory.regularMinimizerEndpoints 0 (H.toHistory.activeStage t) (Fin.zero_le _)
        t Bf (Real.sqrt t) p ∧
      H.toHistory.regularizedCost 0 (H.toHistory.activeStage t) (Fin.zero_le _) t Bf 0
        (Real.sqrt t) p q ≤ ((2 * C * Real.sqrt t : ℝ) : WithTop ℝ)) :
    ENNReal.ofReal (κ₀ * Real.exp (-C) * (4 * Real.pi) ^ (-(3 / 2 : ℝ))) ≤
      H.reducedVolume (H.toHistory.activeStage t) p t (Real.sqrt t) := by
  classical
  have hsq : (t : ℝ) - Real.sqrt t ^ 2 = 0 := by rw [Real.sq_sqrt t.property.1, sub_self]
  have h0dom : (0 : ℝ) ∈ H.toHistory.stageDomain 0 := by
    have h := H.toHistory.time_mem_stageDomain 0
    rwa [show H.toHistory.time 0 = 0 from H.time_zero] at h
  have hact0 : H.toHistory.activeStage
      (projIcc 0 H.horizon H.horizon_nonneg ((t : ℝ) - Real.sqrt t ^ 2)) = 0 := by
    rw [hsq]
    exact (H.toHistory.mem_stageDomain_iff _ 0).mp (by
      rw [projIcc_of_mem H.horizon_nonneg ⟨le_rfl, H.horizon_nonneg⟩]
      exact h0dom)
  have hle : H.toHistory.activeStage
      (projIcc 0 H.horizon H.horizon_nonneg ((t : ℝ) - Real.sqrt t ^ 2)) ≤
        H.toHistory.activeStage t := by
    rw [hact0]
    exact Fin.zero_le _
  rw [RetainedCoreHistory.reducedVolume_eq_lintegral_of_scalar_lower_bound_le H hfloor _ p t
    (Real.sqrt t) le_rfl hle]
  generalize hf : H.toHistory.activeStage
    (projIcc 0 H.horizon H.horizon_nonneg ((t : ℝ) - Real.sqrt t ^ 2)) = f at hle ⊢
  rw [hact0] at hf
  subst hf
  rw [hsq]
  have hmetric0 : H.toHistory.stageMetric 0 0 = H.initialMetric 0 := by
    have h := H.toHistory.stageMetric_initial 0
    rwa [show H.toHistory.time 0 = 0 from H.time_zero] at h
  rw [hmetric0]
  set μ := riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage 0).Carrier (H.initialMetric 0)
  have hsqrt : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht
  set c := ENNReal.ofReal (Real.exp (-C - (3 / 2 : ℝ) * Real.log (Real.sqrt t ^ 2) -
    (3 / 2 : ℝ) * Real.log (4 * Real.pi))) with hcdef
  have hdens : ∀ q ∈ U, c ≤ H.toHistory.regularizedDensity 0 (H.toHistory.activeStage t) hle t Bf
      (Real.sqrt t) p q := by
    intro q hq
    have hcost := (hblock q hq).2
    have hne : H.toHistory.regularizedCost 0 (H.toHistory.activeStage t) hle t Bf 0
        (Real.sqrt t) p q ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hcost
    obtain ⟨A, hA⟩ := WithTop.ne_top_iff_exists.mp hne
    rw [H.toHistory.regularizedDensity_eq_exp_of_regularizedCost_eq 0
      (H.toHistory.activeStage t) hle t Bf hsqrt p q hA.symm, hcdef]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hAle : A ≤ 2 * C * Real.sqrt t := by
      rw [← hA] at hcost
      exact WithTop.coe_le_coe.mp hcost
    have hdiv : A / (2 * Real.sqrt t) ≤ C := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have : -A / (2 * Real.sqrt t) = -(A / (2 * Real.sqrt t)) := neg_div _ _
    linarith
  have hsub : U ⊆ H.toHistory.regularMinimizerEndpoints 0 (H.toHistory.activeStage t) hle t Bf
      (Real.sqrt t) p := fun q hq => (hblock q hq).1
  calc ENNReal.ofReal (κ₀ * Real.exp (-C) * (4 * Real.pi) ^ (-(3 / 2 : ℝ)))
      = c * ENNReal.ofReal (κ₀ * (t : ℝ) ^ (3 / 2 : ℝ)) := by
        rw [hcdef, ← ENNReal.ofReal_mul (Real.exp_pos _).le, exp_density_mul_volume_eq ht]
    _ ≤ c * μ U := mul_le_mul' le_rfl hvol
    _ = ∫⁻ _ in U, c ∂μ := (setLIntegral_const U c).symm
    _ ≤ ∫⁻ q in U, H.toHistory.regularizedDensity 0 (H.toHistory.activeStage t) hle t Bf
          (Real.sqrt t) p q ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem hU.measurableSet).mono fun q hq => hdens q hq)
    _ ≤ _ := lintegral_mono_set hsub

theorem RetainedCoreHistory.historyScalarDerivativeBoundBefore_of_eventSlabsDerivative
    (H : RetainedCoreHistory.{u}) {Ctime : ℝ≥0} {qcan : ℝ}
    (hend : H.time (Fin.last H.eventCount) = H.horizon) (j : Fin H.eventCount)
    (hder : H.EventSlabsDerivative Ctime qcan j.castSucc) {t₀ : ℝ}
    (ht₀ : t₀ ≤ H.time j.succ)
    (hdb : (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t₀)
    {t : ℝ} (ht : t ≤ t₀) : HistoryScalarDerivativeBoundBefore H Ctime qcan t := by
  intro k y s hs hst hq
  cases k using Fin.lastCases with
  | last =>
    rw [H.toHistory.stageEndTime_last] at hs
    exact absurd hend (ne_of_lt (hs.1.trans hs.2))
  | cast i =>
    have hmetric : H.toHistory.stageMetric i.castSucc =
        (H.toHistory.event i).incoming.flow.metric := by
      funext τ
      simp only [EventData.ObservedHistory.stageMetric, Fin.lastCases_castSucc]
    rw [H.toHistory.stageEndTime_castSucc] at hs
    rw [hmetric] at hq ⊢
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hder i (Fin.castSucc_lt_castSucc_iff.mpr hij) y s hs hq
    · exact hdb y s ⟨hs.1, hst.trans_le ht⟩ hq
    · have hmono : H.time j.succ ≤ H.time i.castSucc :=
        H.time_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hji)
      exact absurd (hs.1.trans hst) (not_lt.mpr (hmono.trans' (ht.trans ht₀)))

theorem RetainedCoreHistory.historyScalarDerivativeBoundBefore_extendHorizon
    (H : RetainedCoreHistory.{u}) {Ctime : ℝ≥0} {qcan : ℝ}
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hder : H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount)) {t₀ : ℝ}
    (hdb : G.DerivativeBoundBefore Ctime qcan t₀) (T : ℝ)
    (hT : H.time (Fin.last H.eventCount) < T) (hTs : T < s) (hTt₀ : T ≤ t₀) {t : ℝ}
    (ht : t ≤ T) :
    HistoryScalarDerivativeBoundBefore
      (H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG) Ctime qcan t := by
  intro k
  change Fin (H.eventCount + 1) at k
  intro y r hr hrt hq
  cases k using Fin.lastCases with
  | last =>
    rw [H.stageEndTime_extendHorizon_last (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG] at hr
    have hmem : r ∈ Icc (H.time (Fin.last H.eventCount)) T := ⟨hr.1.le, hr.2.le⟩
    have hmetric : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) T,
        (H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG).toHistory.stageMetric
          (Fin.last H.eventCount) τ = G.flow.metric τ :=
      fun τ hτ => H.stageMetric_extendHorizon_last_of_mem_Icc (hend ▸ hT.le)
        (G.closedPrefix T hT hTs) hG hτ
    have hfun : (fun z => metricScalarAt
        ((H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG).toHistory.stageMetric
          (Fin.last H.eventCount) z) y) =ᶠ[𝓝[≤] r] fun z => G.flow.scalar z y := by
      have hnhds : Ioc (H.time (Fin.last H.eventCount)) r ∈ 𝓝[≤] r :=
        Ioc_mem_nhdsLE hr.1
      filter_upwards [hnhds] with z hz
      rw [hmetric z ⟨hz.1.le, hz.2.trans hr.2.le⟩]
      rfl
    have hderiv : derivWithin (fun z => metricScalarAt
        ((H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG).toHistory.stageMetric
          (Fin.last H.eventCount) z) y) (Iic r) r =
        derivWithin (fun z => G.flow.scalar z y) (Iic r) r :=
      hfun.derivWithin_eq (by rw [hmetric r hmem]; rfl)
    rw [hderiv, hmetric r hmem]
    rw [hmetric r hmem] at hq
    exact hdb y r ⟨hr.1, hrt.trans_le (ht.trans hTt₀)⟩ hq
  | cast i =>
    rw [H.stageEndTime_extendHorizon_castSucc (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG i,
      H.toHistory.stageEndTime_castSucc] at hr
    have hmetric : (H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG).toHistory.stageMetric
        i.castSucc = (H.toHistory.event i).incoming.flow.metric := by
      funext τ
      unfold EventData.ObservedHistory.stageMetric
      erw [Fin.lastCases_castSucc]
      rfl
    rw [hmetric] at hq ⊢
    exact hder i (Fin.castSucc_lt_last i) y r hr hq

theorem historyReducedVolumeInitialLowerBound_holds (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
    (g₀ : P₀.Metric) : Noncollapsing.HistoryReducedVolumeInitialLowerBound P₀ g₀ := by
  intro B ε C1 C2 τmin Ctime Cgrad phi hB _ _ _ _ _ _
  obtain ⟨a₀, C, κ₀, ha₀, hκ₀, hHI, hblock⟩ := exists_uniform_initial_regular_block P₀ g₀ B hB
  refine ⟨κ₀ * Real.exp (-C) * (4 * Real.pi) ^ (-(3 / 2 : ℝ)), by positivity, ?_⟩
  intro qcan r₀ hqcan hr₀
  obtain ⟨δ₀, ε₀, R₀, m₀, hδ₀, hε₀, hR₀, hstep⟩ := hblock r₀ qcan 1 Ctime hr₀ hqcan one_pos
  refine ⟨δ₀, 1, ε₀, R₀, m₀, hδ₀, one_pos, hε₀, hR₀, ?_⟩
  intro p₀ δbound ρbound hacc hD hm hδ hρ H hH _
  obtain ⟨⟨A⟩, hend, hhor, hrec, hbudget⟩ := hH
  obtain ⟨parameters, -, -, -, -, -, records, -⟩ := id hrec
  have hstart := hHI H.toHistory A
  have hpreserve := H.toHistory.fixedHamiltonIveyRegion_and_scalar_lower records ha₀
    hstart.1 hstart.2
  have hfloorOf (K : RetainedCoreHistory.{u}) (hK : ∀ (j : Fin (K.eventCount + 1)) (s : ℝ),
      s ∈ K.toHistory.stageDomain j → ∀ x : (K.stage j).Carrier,
        -3 / (a₀ + s) ≤ metricScalarAt (K.toHistory.stageMetric j s) x) :
      ∀ (j : Fin (K.eventCount + 1)), ∀ s ∈ K.toHistory.stageDomain j,
        ∀ x : (K.stage j).Carrier, -(3 / a₀) ≤ metricScalarAt (K.toHistory.stageMetric j s) x := by
    intro j s hs x
    have hs0 : 0 ≤ s := (K.toHistory.stageDomain_subset j hs).1
    have hratio : 3 / (a₀ + s) ≤ 3 / a₀ :=
      div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3) ha₀ (le_add_of_nonneg_right hs0)
    have hlow : -(3 / a₀) ≤ -3 / (a₀ + s) := by
      simpa only [neg_div] using neg_le_neg hratio
    exact hlow.trans (hK j s hs x)
  refine ⟨?_, ?_⟩
  · intro j _ hder _ t₀ ht₀ _ hdb _ t p r htt₀ hr₀r _ hball
    have hr : 0 < r := hball.1
    have ht : 0 < (t : ℝ) := (pow_pos hr 2).trans_le hball.radius_sq_le_time
    obtain ⟨U, hU, hvol, hUblock⟩ := hstep p₀ δbound ρbound hacc hD hm hbudget hδ hρ H ⟨A⟩
      hhor hrec t ht
      (H.historyScalarDerivativeBoundBefore_of_eventSlabsDerivative hend j hder ht₀.2 hdb htt₀)
      p (EventData.ObservedHistory.isParabolicallyRmControlledBall.mono_radius _ hball hr₀ hr₀r)
    exact H.reducedVolume_ge_of_initial_regular_block
      (hfloorOf H fun k s hs x => (hpreserve.1 k s hs x).2) t ht p U hU hvol hUblock
  · intro s G hG _ _ hder _ t₀ ht₀ _ hdb _ T hT hTs hTt₀
    set H' := H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG.2 with hH'
    have hrec' : H'.hasCanonicalCutoffRecords p₀ δbound ρbound :=
      RetainedCoreHistory.hasCanonicalCutoffRecords_extendHorizon hrec T (hend ▸ hT.le) (G.closedPrefix T hT hTs)
        hG.2
    obtain ⟨parameters', -, -, -, -, -, records', -⟩ := hrec'
    have hpreserve' := H'.toHistory.fixedHamiltonIveyRegion_and_scalar_lower records' ha₀
      hstart.1 hstart.2
    intro t p r htT hr₀r _ hball
    have hr : 0 < r := hball.1
    have ht : 0 < (t : ℝ) := (pow_pos hr 2).trans_le hball.radius_sq_le_time
    obtain ⟨U, hU, hvol, hUblock⟩ := hstep p₀ δbound ρbound hacc hD hm hbudget hδ hρ H' ⟨⟨A.map, A.positive, A.metric_eq⟩⟩
      (hTs.trans_le hG.1)
      (RetainedCoreHistory.hasCanonicalCutoffRecords_extendHorizon hrec T (hend ▸ hT.le) (G.closedPrefix T hT hTs)
        hG.2) t ht
      (H.historyScalarDerivativeBoundBefore_extendHorizon hend G hG.2 hder hdb T hT hTs hTt₀
        htT)
      p (EventData.ObservedHistory.isParabolicallyRmControlledBall.mono_radius _ hball hr₀ hr₀r)
    exact H'.reducedVolume_ge_of_initial_regular_block
      (hfloorOf H' fun k s hs x => (hpreserve'.1 k s hs x).2) t ht p U hU hvol hUblock

end DifferentialGeometry.RicciFlow.Surgery.Topology
