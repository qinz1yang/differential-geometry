module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CylinderBackwardConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardNeckMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckTimeJetConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StrongNeckTimeJetIdentity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBackwardNeckAppend
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Neck.NeckBandEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinderGauge
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Neck.BufferedRotation
public import DifferentialGeometry.Geometry.Neck.Orientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalar
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinderGauge
import all DifferentialGeometry.Geometry.Neck.StaticCap
import all DifferentialGeometry.Geometry.Neck.BufferedRotation
import all DifferentialGeometry.Geometry.Neck.Orientation
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalar

@[expose] public section

section IncomingBackwardNeckConstructionSource

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}

private theorem stage_index_eq_of_backward_window
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k)
    (hleft : N.scale⁻¹ ≤ H.time i.succ - H.time i.castSucc)
    (j : Fin H.eventCount) (hj : j.val ≤ i.val)
    (ha : H.time i.succ - N.scale⁻¹ < H.time j.succ) : j = i := by
  apply Fin.ext
  by_contra heq
  have hlt : j.val < i.val := lt_of_le_of_ne hj heq
  have ht : H.time j.succ ≤ H.time i.castSucc :=
    H.time_strictMono.monotone (by change j.val + 1 ≤ i.val; omega)
  linarith

private abbrev cylinderJet (δ : ℝ) (q : ℕ) (v : ℝ) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2 :=
  shrinkingCylinderTimeJet δ q v

theorem eventually_nonempty_incomingBackwardNeck
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] H.time i.succ))
    (x : (H.event i).incoming.terminalRegularOpen)
    (hx : 0 < metricScalarAt (H.event i).terminal.metric x)
    {eps δ : ℝ} (hδ : δ < 1 / 4) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (nk : ∀ n, StrongNeck (H.event i).incoming.flow (Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ (H.event i).incoming.lt) eps x.1 (τ n))
    (N : ℕ → DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k)
    (hcenter : ∀ n, (N n).center = x) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hmap : ∀ n, ∀ z : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, ((N n).chart z).1 = (nk n).map z.1)
    {K : Set (H.event i).incoming.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ, (N n).chart z ∈ K)
    (hbudget : 2 * Real.sqrt ((3 : ℝ) ^ (k + 2)) * eps < δ) :
    ∀ᶠ n in atTop, Nonempty (IncomingBackwardNeck H i (N n)
      (Real.sqrt ((N n).scale⁻¹))) := by
  let G := (H.event i).incoming
  let L := (H.event i).terminal
  obtain ⟨B, hzero, hB, η, hη, hbound⟩ :=
    L.exists_historical_neck_error_bound hτ x hx hδ k hk nk N hcenter hfit hmap hK hcapture hbudget
  have hscale (n : ℕ) : (N n).scale = metricScalarAt L.metric x := by
    rw [(N n).scale_scalar, hcenter n]
  have hleft0 : (metricScalarAt L.metric x)⁻¹ ≤ H.time i.succ - H.time i.castSucc :=
    L.inv_scalar_le_time_length_of_strongNecks hτ x hx nk
  have hleft (n : ℕ) : (N n).scale⁻¹ ≤ H.time i.succ - H.time i.castSucc := by
    rw [hscale]
    exact hleft0
  filter_upwards [hbound] with n hn
  let r := Real.sqrt ((N n).scale⁻¹)
  have hr : 0 < r := Real.sqrt_pos.mpr (inv_pos.mpr (N n).scale_pos)
  have hrsq : r ^ 2 = (N n).scale⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (N n).scale_pos.le)
  have hQ : (r ^ 2)⁻¹ = (N n).scale := by rw [hrsq, inv_inv]
  let chart : (j : Fin H.eventCount) → j.val ≤ i.val →
      H.time i.succ - r^2 < H.time j.succ → C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (H.stage j.castSucc).Carrier) :=
    fun j hj ha => by
      have hji := stage_index_eq_of_backward_window (N n) (hleft n) j hj (by rwa [← hrsq])
      subst j
      exact ⟨fun z => ((N n).chart z).1, continuous_subtype_val.comp (N n).chart.continuous⟩
  let metric : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := L.neckMetric (N n)
  let jets : (b : ℕ) → (v : Icc (-1 : ℝ) 0) →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2 :=
    fun q (v : Icc (-1 : ℝ) 0) =>
      ((N n).scale * (N n).scale⁻¹ ^ q) •
      (N n).tensorPullback (B q (H.time i.succ + v.1 / (N n).scale)) - cylinderJet δ q v.1
  refine ⟨{ radius_pos := hr
            left_nonneg := (H.time_nonneg i.castSucc).trans (by linarith only [hleft n, hrsq])
            stageChart := chart
            stageChart_smooth := ?_
            terminal_chart := ?_
            crossing := ?_
            metric := metric
            terminal_metric := L.neckMetric_zero (N n)
            metric_on_slab := ?_
            timeDifferenceJet := jets
            timeDifferenceJet_eq := ?_
            parabolic_closeness := ?_
            metric_smooth := L.neckMetric_smooth (N n) (hleft n) }⟩
  · intro j hj ha
    have hji := stage_index_eq_of_backward_window (N n) (hleft n) j hj (by rwa [← hrsq])
    subst j
    exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
      DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen (N n).chart (N n).chart_smooth
  · intro ha z
    rfl
  · intro j hj next ha
    have ht := H.time_strictMono.monotone (show j.succ ≤ i.castSucc from by
      change j.val + 1 ≤ i.val; omega)
    have hcontr : False := by linarith only [hleft n, hrsq, ht, ha]
    exact hcontr.elim
  · intro j hj ha v hv htlo hthi z V W
    have hji := stage_index_eq_of_backward_window (N n) (hleft n) j hj (by rwa [← hrsq])
    subst j
    have htime : H.time i.succ + r ^ 2 * v = H.time i.succ + v / (N n).scale := by
      rw [hrsq, div_eq_mul_inv, mul_comm]
    have hh := L.neckMetric_inner_before (N n) hv.2 z V W
    have hd := DifferentialGeometry.mfderiv_subtypeVal_comp (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)
      (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (N n).chart z
    have hde : mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (chart i hj ha) z =
        mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (N n).chart z := hd
    simp only [← htime] at hh
    simp only [← hQ] at hh
    rw [← hde] at hh
    exact hh
  · intro q v z
    exact L.neckMetric_timeJets (N n) (hleft n) B hzero
      (fun q t ht y => (hB q t ht y).2) q v z
  · refine ⟨η, hη, ?_⟩
    intro a b hab v z hz
    have hh := hn a b hab v.1 v.2 z hz
    have hbg := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.strongNeckBackgroundMetric_eq_shrinkingCylinderMetric δ v.1
    have hbg' : strongNeckBackgroundMetric δ v.1 =
        (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen
          (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) := by
      simpa only [min_eq_left v.2.2] using hbg
    dsimp only
    rw [cylinderTensorCovDeriv_eq_tensor02CovDeriv]
    dsimp only [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.tensor02CovDerivNormWith] at hh
    have hs := hscale n
    rw [← hbg']
    dsimp only [jets]
    rw [hs]
    exact hh

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace F] {I : ModelWithCorners ℝ E F}
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold I ∞ M] [T2Space M]
  (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)
  (K : Set (H.event i).incoming.terminalRegularOpen)
  (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorFootprintInterior first i hle K))
  (Q : ℝ) (hQ : 0 < Q)
  (Phi : M → H.backwardSurvivorFootprintInterior first i hle K)
  (hPhi : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Phi)

private theorem localPullMetric_scale_backwardSurvivorSlabMetric_inner
    (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc)
    {t : ℝ} (ht : t < H.time j.succ)
    (hGt : G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
      (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (x : M) (v w : TangentSpace I x) :
    (localPullMetric (scaleMetric Q hQ (G t)) Phi hPhi).inner x v w =
      Q * ((H.event j).incoming.flow.metric t).inner
        (H.backwardSurvivorMap first i.castSucc hle j.castSucc hf
          (j.castSucc_lt_succ.le.trans hl) (Phi x).val.val)
        (mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first i.castSucc hle
          j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Phi y).val.val) x v)
        (mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first i.castSucc hle
          j.castSucc hf (j.castSucc_lt_succ.le.trans hl) (Phi y).val.val) x w) := by
  let hF := isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (H.backwardSurvivorTerminalFace first i hle)
  let hP := isLocalDiffeomorph_subtype_val (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
    (H.backwardSurvivorFootprintInterior first i hle K)
  let hFP := isLocalDiffeomorph_comp hF hP
  let hmapFP := isLocalDiffeomorph_comp
    (H.backwardSurvivorMap_isLocalDiffeomorph first i.castSucc hle j.castSucc hf
      (j.castSucc_lt_succ.le.trans hl)) hFP
  rw [localPullMetric_scaleMetric, scaleMetric_inner, mul_right_inj' (ne_of_gt hQ)]
  conv_lhs =>
    rw [hGt, ← localPullMetric_subtype_val, ← localPullMetric_subtype_val,
      localPullMetric_comp _ _ _ _ _ hFP,
      H.backwardSurvivorSlabMetric_before first i.castSucc hle j hf hl ht,
      localPullMetric_comp _ _ _ _ _ hmapFP,
      localPullMetric_comp _ _ _ _ _ (isLocalDiffeomorph_comp hmapFP hPhi),
      localPullMetric_inner]
  rfl

private theorem localPullMetric_scale_backwardSurvivorTerminalFaceMetric_inner
    {t : ℝ} (ht : t < H.time i.succ)
    (hGt : G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
      (H.backwardSurvivorFootprintInterior first i hle K))
    (x : M) (v w : TangentSpace I x) :
    (localPullMetric (scaleMetric Q hQ (G t)) Phi hPhi).inner x v w =
      Q * ((H.event i).incoming.flow.metric t).inner
        (H.backwardSurvivorMap first i.castSucc hle i.castSucc hle le_rfl (Phi x).val.val)
        (mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first i.castSucc hle
          i.castSucc hle le_rfl (Phi y).val.val) x v)
        (mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => H.backwardSurvivorMap first i.castSucc hle
          i.castSucc hle le_rfl (Phi y).val.val) x w) := by
  have he : H.backwardSurvivorMap first i.castSucc hle i.castSucc hle le_rfl =
      Subtype.val := by
    funext z
    exact H.backwardSurvivorMap_last first i.castSucc hle z
  have hd : mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel (fun y => (Phi y).val.val.val) x =
      mfderiv I DifferentialGeometry.Topology.Manifold.Background.ThreeModel Phi x := by
    exact (mfderiv_subtypeVal_comp (I := I) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (fun y => (Phi y).val.val) x).trans
      ((mfderiv_subtypeVal_comp (I := I) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        (fun y => (Phi y).val) x).trans
          (mfderiv_subtypeVal_comp (I := I) (J := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) Phi x))
  simp only [localPullMetric_inner, scaleMetric_inner, hGt,
    H.backwardSurvivorTerminalFaceMetric_before first i hle ht]
  conv_rhs =>
    rw [he]
    rw [hd]
  rfl

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {i : Fin H.eventCount} {hle : first ≤ i.castSucc}

private theorem footprint_lift_isSmoothEmbedding
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k)
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorFootprintInterior first i hle K)
    (hΦ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
    (hmap : H.backwardSurvivorFootprintMap first i hle K ∘ Φ = N.chart) :
    IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ := by
  apply Topology.Manifold.localDiffeomorph_isSmoothEmbedding_of_injective hΦ
  intro x y hxy
  apply N.chart_smooth.isEmbedding.injective
  rw [← hmap]
  exact congrArg (H.backwardSurvivorFootprintMap first i hle K) hxy

private theorem footprint_lift_to_domain_isSmoothEmbedding
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k)
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorFootprintInterior first i hle K)
    (hΦ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
    (hmap : H.backwardSurvivorFootprintMap first i hle K ∘ Φ = N.chart) :
    IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x => (Φ x).val.val : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorDomain first i.castSucc hle) := by
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
    DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorTerminalFace first i hle)
  exact DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
    DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorFootprintInterior first i hle K)
      Φ (footprint_lift_isSmoothEmbedding N K Φ hΦ hmap)

theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.exists_incomingBackwardNeck_of_historical_solution
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k)
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorFootprintInterior first i hle K)
    (hΦ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
    (hmap : H.backwardSurvivorFootprintMap first i hle K ∘ Φ = N.chart)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K))
    {θ : ℝ} (hθ : 1 < θ)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith)))
    (hterminal : S.metric 0 = N.normalizedMetric)
    (hmetric : ∀ t ∈ Ico (-1 : ℝ) 0, S.metric t = localPullMetric
      (scaleMetric N.scale N.scale_pos (G (H.time i.succ + t / N.scale))) Φ hΦ)
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
            (H.backwardSurvivorFootprintInterior first i hle K))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    (hstart : H.time first ≤ H.time i.succ - N.scale⁻¹)
    (Z : (b : ℕ) → (v : Icc (-1 : ℝ) 0) →
      DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2)
    (hZ : ∀ b v x, Z b v x = iteratedDerivWithin b
      (fun t => metricTensorField (S.metric t) x -
        metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x)
      (Icc (-1 : ℝ) 0) v.1)
    (hclose : ∃ η : ℝ, η < δ ∧ ∀ a b : ℕ, a + 2*b ≤ k →
      ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
        let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
          ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (a + 2) (cylinderTensorCovDeriv g (Z b v) a x)) ≤ η) :
    ∃ B : IncomingBackwardNeck H i N (Real.sqrt N.scale⁻¹),
      B.metric = S.metric ∧ B.timeDifferenceJet = Z ∧
      ∀ (j : Fin H.eventCount) (hj : j.val ≤ i.val)
        (ha : H.time i.succ - (Real.sqrt N.scale⁻¹)^2 < H.time j.succ)
        (hf : first ≤ j.castSucc) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ),
        B.stageChart j hj ha x =
          H.backwardSurvivorMap first i.castSucc hle j.castSucc hf hj (Φ x).val.val := by
  let r := Real.sqrt N.scale⁻¹
  have hrsq : r ^ 2 = N.scale⁻¹ := Real.sq_sqrt (inv_nonneg.mpr N.scale_pos.le)
  have hf (j : Fin H.eventCount) (ha : H.time i.succ - r^2 < H.time j.succ) :
      first ≤ j.castSucc :=
    first_le_stage_of_time_lt (by rwa [hrsq]) j ha
  let Ψ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorDomain first i.castSucc hle := fun x => (Φ x).val.val
  have hΨ : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Ψ :=
    footprint_lift_to_domain_isSmoothEmbedding N K Φ hΦ hmap
  let chart : (j : Fin H.eventCount) → j.val ≤ i.val →
      H.time i.succ - r^2 < H.time j.succ → C(DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, (H.stage j.castSucc).Carrier) :=
    fun j hj ha => ⟨H.backwardSurvivorMap first i.castSucc hle j.castSucc (hf j ha) hj ∘ Ψ,
      ((H.backwardSurvivorMap_isSmoothEmbedding first i.castSucc hle j.castSucc (hf j ha) hj).contMDiff.comp
        hΨ.contMDiff).continuous⟩
  refine ⟨{
    radius_pos := Real.sqrt_pos.mpr (inv_pos.mpr N.scale_pos)
    left_nonneg := (H.time_nonneg first).trans (by rwa [hrsq])
    stageChart := chart
    stageChart_smooth := ?_
    terminal_chart := ?_
    crossing := ?_
    metric := S.metric
    terminal_metric := hterminal
    metric_on_slab := ?_
    timeDifferenceJet := Z
    timeDifferenceJet_eq := hZ
    parabolic_closeness := hclose
    metric_smooth := ?_ }, rfl, rfl, ?_⟩
  · intro j hj ha
    exact (H.backwardSurvivorMap_isSmoothEmbedding first i.castSucc hle j.castSucc (hf j ha) hj).comp
      hΨ (by decide)
  · intro ha x
    change H.backwardSurvivorMap first i.castSucc hle i.castSucc (hf i ha) le_rfl (Ψ x) = _
    rw [H.backwardSurvivorMap_last]
    exact congrArg Subtype.val (congrFun hmap x)
  · intro j hj next ha hn x
    exact H.backwardSurvivorMap_crossing first i.castSucc hle j (hf j ha)
      (by change j.val + 1 ≤ i.val; omega) (Ψ x)
  · intro j hj ha v hv htlo hthi x V W
    have htime : H.time i.succ + r ^ 2 * v = H.time i.succ + v / N.scale := by
      rw [hrsq, div_eq_mul_inv, mul_comm]
    have hscale : (r ^ 2)⁻¹ = N.scale := by rw [hrsq, inv_inv]
    have hmetric' : S.metric v = localPullMetric
        (scaleMetric N.scale N.scale_pos (G (H.time i.succ + r ^ 2 * v))) Φ hΦ := by
      simpa only [← htime] using hmetric v hv
    have hmetric'' : (S.metric v).inner x V W =
        (localPullMetric (scaleMetric N.scale N.scale_pos
          (G (H.time i.succ + r ^ 2 * v))) Φ hΦ).inner x V W :=
      congrArg (fun g => g.inner x V W) hmetric'
    rw [hmetric'', hscale]
    by_cases he : j = i
    · subst j
      exact H.localPullMetric_scale_backwardSurvivorTerminalFaceMetric_inner first i hle K G
        N.scale N.scale_pos Φ hΦ hthi (hlast _ ⟨htlo, hthi.le⟩) x V W
    · have hl : j.succ ≤ i.castSucc := by
        have hlt := lt_of_le_of_ne hj (fun h => he (Fin.ext h))
        change j.val + 1 ≤ i.val
        omega
      exact H.localPullMetric_scale_backwardSurvivorSlabMetric_inner first i hle K G
        N.scale N.scale_pos Φ hΦ j (hf j ha) hl hthi
        (hslabs j (hf j ha) hl _ ⟨htlo, hthi.le⟩) x V W
  · let _ : SigmaCompactSpace (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
        (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ).isOpen)
    intro p t ht
    have hg := solution_metricCLMSection_contMDiffOn_closed S hS
      (show -θ < (-1 : ℝ) by linarith) (show (-1 : ℝ) < 0 by norm_num)
      (show Icc (-θ) 0 ⊆ (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith)).carrier from Subset.rfl)
      (show Ioo (-θ) 0 ⊆ (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith)).regular from Subset.rfl)
    obtain ⟨U, hU, hp, hUb, A, hA, hEq⟩ :=
      Geometry.Metric.exists_local_metric_coefficient_extension S.metric
        (by norm_num : (-1 : ℝ) < 0) hg p
    exact ⟨U, hU, hp, hUb, univ, isOpen_univ, mem_univ t, A, hA,
      fun s hs x hx v w => hEq s hs.2 x hx v w⟩
  · intro j hj ha hfj x
    rfl

end DifferentialGeometry.RicciFlow.Surgery.Topology

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem eventually_exists_incomingBackwardNeck_of_historical_spatial_convergence
    (H : ℕ → EventData.ObservedHistory.{u}) (i : ∀ n, Fin (H n).eventCount)
    (first : ∀ n, Fin ((H n).eventCount + 1)) (hle : ∀ n, first n ≤ (i n).castSucc)
    {δ θ : ℝ} {k : ℕ} (hθ : 1 < θ)
    (N : ∀ n, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck ((H n).event (i n)).terminal.metric δ k)
    (K : ∀ n, Set ((H n).event (i n)).incoming.terminalRegularOpen)
    (Φ : ∀ n, DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → (H n).backwardSurvivorFootprintInterior
      (first n) (i n) (hle n) (K n))
    (hΦ : ∀ n, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Φ n))
    (hmap : ∀ n, (H n).backwardSurvivorFootprintMap (first n) (i n) (hle n) (K n) ∘ Φ n =
      (N n).chart)
    (G : ∀ n, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((H n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) (K n)))
    (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
    (hS : ∀ n, IsSolutionOn (S n) (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (by linarith)))
    (hterminal : ∀ n, (S n).metric 0 = (N n).normalizedMetric)
    (hmetric : ∀ n t, t ∈ Ico (-1 : ℝ) 0 → (S n).metric t = localPullMetric
      (scaleMetric (N n).scale (N n).scale_pos
        (G n ((H n).time (i n).succ + t / (N n).scale))) (Φ n) (hΦ n))
    (hslabs : ∀ n (j : Fin (H n).eventCount) (hf : first n ≤ j.castSucc)
      (hl : j.succ ≤ (i n).castSucc), ∀ t ∈ Icc ((H n).time j.castSucc) ((H n).time j.succ),
        G n t = (((H n).backwardSurvivorSlabMetric (first n) (i n).castSucc (hle n) j hf hl t).restrictOpen
          ((H n).backwardSurvivorTerminalFace (first n) (i n) (hle n))).restrictOpen
            ((H n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) (K n)))
    (hlast : ∀ n t, t ∈ Icc ((H n).time (i n).castSucc) ((H n).time (i n).succ) →
      G n t = ((H n).backwardSurvivorTerminalFaceMetric (first n) (i n) (hle n) t).restrictOpen
        ((H n).backwardSurvivorFootprintInterior (first n) (i n) (hle n) (K n)))
    (hstart : ∀ n, (H n).time (first n) ≤ (H n).time (i n).succ - (N n).scale⁻¹)
    (hconv : ∀ A : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact A → ∀ r : ℕ,
      ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc (-1 : ℝ) 0,
        metricDerivNormSupOn A r ((S n).metric t)
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) < ε) :
    ∀ᶠ n in atTop,
      ∃ B : IncomingBackwardNeck (H n) (i n) (N n) (Real.sqrt (N n).scale⁻¹),
        B.metric = (S n).metric ∧
        ∀ (j : Fin (H n).eventCount) (hj : j.val ≤ (i n).val)
          (ha : (H n).time (i n).succ - (Real.sqrt (N n).scale⁻¹)^2 < (H n).time j.succ)
          (hf : first n ≤ j.castSucc) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ),
          B.stageChart j hj ha x =
            (H n).backwardSurvivorMap (first n) (i n).castSucc (hle n) j.castSucc hf hj
              (Φ n x).val.val := by
  have hδ : 0 < δ := (N 0).delta_pos
  have hjets := eventually_exists_neck_time_difference_jets_of_spatial_convergence
    hδ (by linarith : -θ < (-1 : ℝ)) k S hS Subset.rfl Subset.rfl hconv
  filter_upwards [hjets] with n hn
  obtain ⟨Z, hZ, hclose⟩ := hn
  obtain ⟨B, hB, _, hchart⟩ := (N n).exists_incomingBackwardNeck_of_historical_solution
    (K n) (Φ n) (hΦ n) (hmap n) (G n) hθ (S n) (hS n) (hterminal n)
      (hmetric n) (hslabs n) (hlast n) (hstart n) Z hZ hclose
  exact ⟨B, hB, hchart⟩

open scoped NNReal in
theorem exists_subsequence_incomingBackwardNeck_of_historical_scalar_bounds
    (H : ℕ → EventData.ObservedHistory.{u}) (event : ∀ i, Fin (H i).eventCount)
    (first : ∀ i, Fin ((H i).eventCount + 1))
    (hle : ∀ i, first i ≤ (event i).castSucc)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    {k : ℕ} (N : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck ((H i).event (event i)).terminal.metric (δ 0) k)
    (K : ∀ i, Set ((H i).event (event i)).incoming.terminalRegularOpen)
    (Phi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0) → (H i).backwardSurvivorFootprintInterior
      (first i) (event i) (hle i) (K i))
    (hPhi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Phi i))
    (hmap : ∀ i, (H i).backwardSurvivorFootprintMap (first i) (event i) (hle i) (K i) ∘ Phi i =
      (N i).chart)
    (G : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((H i).backwardSurvivorFootprintInterior (first i) (event i) (hle i) (K i)))
    (S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
    (hS : ∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-2) 0 (by norm_num)))
    (hzero : ∀ i, (S 0 i).metric 0 = (N i).normalizedMetric)
    (hmetric : ∀ i t, t ∈ Ico (-1 : ℝ) 0 → (S 0 i).metric t = localPullMetric
      (scaleMetric (N i).scale (N i).scale_pos
        (G i ((H i).time (event i).succ + t / (N i).scale))) (Phi i) (hPhi i))
    (hslabs : ∀ i (j : Fin (H i).eventCount) (hf : first i ≤ j.castSucc)
      (hl : j.succ ≤ (event i).castSucc),
      ∀ t ∈ Icc ((H i).time j.castSucc) ((H i).time j.succ),
        G i t = (((H i).backwardSurvivorSlabMetric (first i) (event i).castSucc
          (hle i) j hf hl t).restrictOpen
          ((H i).backwardSurvivorTerminalFace (first i) (event i) (hle i))).restrictOpen
            ((H i).backwardSurvivorFootprintInterior (first i) (event i) (hle i) (K i)))
    (hlast : ∀ i t, t ∈ Icc ((H i).time (event i).castSucc) ((H i).time (event i).succ) →
      G i t = ((H i).backwardSurvivorTerminalFaceMetric (first i) (event i) (hle i) t).restrictOpen
        ((H i).backwardSurvivorFootprintInterior (first i) (event i) (hle i) (K i)))
    (hstart : ∀ i, (H i).time (first i) ≤ (H i).time (event i).succ - (N i).scale⁻¹)
    (hterminal : ∀ n, MetricCInfConvergenceOnCompacts
      (fun i => (S n i).metric 0)
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))))
    (offset : ℕ → ℕ) (hoffset : offset 0 = 0)
    (hcompat : ∀ n m t, t ∈ Icc (-2 : ℝ) 0 →
      (fun i => ((S n (i - offset n)).metric t).restrictOpenOfSubset
        (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) =ᶠ[atTop]
      (fun i => ((S m (i - offset m)).metric t).restrictOpenOfSubset
        (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m))))
    (C : ℝ≥0) (q : ℕ → ℝ) (hq : ∀ᶠ i in atTop, q i ≤ 1)
    (hscale : Tendsto (fun i => (N i).scale) atTop atTop)
    (hderiv : ∀ n, ∀ A : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact A → ∀ᶠ i in atTop,
      ∀ x ∈ A, ∀ t ∈ Ioo (-2 : ℝ) 0,
        q (i + offset n) < (S n i).scalar t x →
        |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
          C * (S n i).scalar t x ^ 2)
    {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
    (hpinch : ∀ n, ∀ᶠ i in atTop, Perelman.PhiAlmostNonnegative (S n i)
      (Icc (-2 : ℝ) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction (N (i + offset n)).scale phi)) :
    ∃ rho : ℕ → ℕ, StrictMono rho ∧ ∀ᶠ i in atTop,
      ∃ B : IncomingBackwardNeck (H (rho i)) (event (rho i)) (N (rho i))
          (Real.sqrt (N (rho i)).scale⁻¹),
        B.metric = (S 0 (rho i)).metric ∧
        ∀ (j : Fin (H (rho i)).eventCount) (hj : j.val ≤ (event (rho i)).val)
          (ha : (H (rho i)).time (event (rho i)).succ - (Real.sqrt (N (rho i)).scale⁻¹)^2 <
            (H (rho i)).time j.succ)
          (hf : first (rho i) ≤ j.castSucc) (x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0)),
          B.stageChart j hj ha x =
            (H (rho i)).backwardSurvivorMap (first (rho i)) (event (rho i)).castSucc
              (hle (rho i)) j.castSucc hf hj (Phi (rho i) x).val.val := by
  obtain ⟨rho,hrho,hconv⟩ :=
    exists_subsequence_converges_to_shrinkingCylinder_on_subinterval_of_scalar_deriv_bound
      hδ hδlim S hS (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2) Subset.rfl Subset.rfl hterminal offset hcompat
      C q (fun i => (N i).scale) hq (fun i => (N i).scale_pos) hscale hderiv hphi hpinch
  refine ⟨rho,hrho,?_⟩
  apply eventually_exists_incomingBackwardNeck_of_historical_spatial_convergence
    (fun i => H (rho i)) (fun i => event (rho i)) (fun i => first (rho i))
    (fun i => hle (rho i)) (by norm_num : (1 : ℝ) < 2)
    (fun i => N (rho i)) (fun i => K (rho i)) (fun i => Phi (rho i))
    (fun i => hPhi (rho i)) (fun i => hmap (rho i)) (fun i => G (rho i))
    (fun i => S 0 (rho i)) (fun i => hS 0 (rho i)) (fun i => hzero (rho i))
    (fun i => hmetric (rho i)) (fun i => hslabs (rho i)) (fun i => hlast (rho i))
    (fun i => hstart (rho i)) ?_
  intro A hA r epsilon hepsilon
  obtain ⟨i0,hi0⟩ := hconv 0 A hA r epsilon hepsilon
  refine ⟨i0,fun i hi t ht => ?_⟩
  simpa only [hoffset,Nat.sub_zero] using hi0 i hi t ht

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end

end IncomingBackwardNeckConstructionSource

section IncomingNeckBandCylinderComparisonSource

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ : ℝ} {k : ℕ}
  {neck : Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}

theorem IncomingBackwardNeck.derivNorm_le (B : IncomingBackwardNeck H i neck r)
    (hk : 2 ≤ k) :
    ∃ η : ℝ, η < δ ∧ ∀ v : ℝ, v ∈ Icc (-1 : ℝ) 0 → ∀ x ∈ Neck.StaticCap.neckClosedTest δ, ∀ m : ℕ, m ≤ 2 →
      metricDerivNorm m (B.metric v)
        ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
          (Neck.StaticCap.neckBuffer δ))
        ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
          (Neck.StaticCap.neckBuffer δ)) x ≤ η := by
  obtain ⟨η, hη, hbound⟩ := B.parabolic_closeness
  refine ⟨η, hη, fun v hv x hx m hm => ?_⟩
  have h := hbound m 0 (by omega) ⟨v, hv⟩ x hx
  have hv1 : v < 1 := hv.2.trans_lt zero_lt_one
  have hgc : Neck.StaticCap.shrinkingCylinderMetric ⟨v, hv1⟩ =
      DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v :=
    shrinkingCylinderMetric_eq_flow ⟨v, hv1⟩
  have hD : B.timeDifferenceJet 0 ⟨v, hv⟩ = metricTensorField (B.metric v) -
      metricTensorField ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
        (Neck.StaticCap.neckBuffer δ)) := by
    ext y w
    rw [B.timeDifferenceJet_eq]
    simp only [iteratedDerivWithin_zero, min_eq_left hv.2, hgc]
    rfl
  simp only at h
  rw [cylinderTensorCovDeriv_eq_tensor02CovDeriv, hD] at h
  rw [hgc] at h
  have h2 := tensor02CovDerivNormWith_metricTensorField_sub_eq_metricDerivNorm (B.metric v)
    ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen (Neck.StaticCap.neckBuffer δ))
    ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen (Neck.StaticCap.neckBuffer δ))
    m x
  rw [← h2]
  exact h

private theorem real_aux (a b W U p : ℝ) (hb : 0 ≤ b) (hW : 2 * a ≤ W) (hU : 2 * b ≤ U)
    (hcs : p ^ 2 ≤ a * b) (hp : U = p) (hU0 : 0 ≤ U) (hW0 : 0 ≤ W) : U ≤ W / 4 := by
  subst hp
  have h1 : (2 * a) * (2 * b) ≤ W * U := mul_le_mul hW hU (by positivity) hW0
  have h4 : 4 * U ^ 2 ≤ W * U := by nlinarith only [h1, hcs]
  rcases hU0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · by_contra hn
    have hmul : 0 < (4 * U - W) * U := mul_pos (by linarith only [hn]) hpos
    nlinarith only [h4, hmul]

theorem ricciSharp_shrinkingCylinder_norm_le {δ v : ℝ} (hv : v ≤ 0) (x : Neck.StaticCap.neckBuffer δ)
    (w : TangentSpace Neck.StaticCap.NeckCylinderModel x) :
    let gRef := (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
      (Neck.StaticCap.neckBuffer δ)
    Real.sqrt (gRef.inner x (ricciSharp gRef x w) (ricciSharp gRef x w)) ≤
      (1 / 2 : ℝ) * Real.sqrt (gRef.inner x w w) := by
  intro gRef
  have hv1 : v < 1 := hv.trans_lt zero_lt_one
  set u := ricciSharp gRef x w with hu
  have hUdef : gRef.inner x u u =
      (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 w.1 u.1 := by
    rw [hu, inner_ricciSharp]
    have h1 := Curvature.ricciTensor_restrictOpen
      (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v) (Neck.StaticCap.neckBuffer δ) x w
      (ricciSharp gRef x w)
    rw [mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at h1
    exact h1.trans (DifferentialGeometry.RicciFlow.ricciTensor_shrinkingCylinderMetric v x.1 w _)
  have hinner : ∀ y : TangentSpace Neck.StaticCap.NeckCylinderModel x, gRef.inner x y y =
      2 * (1 - v) * (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 y.1 y.1 +
        y.2 * y.2 := fun y => DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_inner hv1 x.1 y y
  have hcs := SmoothRiemannianMetric.metric_inner_cauchy_schwarz_sq
    (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)) x.1.1 w.1 u.1
  have ha := metric_inner_self_nonneg (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2))
    x.1.1 w.1
  have hb := metric_inner_self_nonneg (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2))
    x.1.1 u.1
  have hW0 : 0 ≤ gRef.inner x w w := metric_inner_self_nonneg gRef x w
  have hU0 : 0 ≤ gRef.inner x u u := metric_inner_self_nonneg gRef x u
  have hcoeff : (2 : ℝ) ≤ 2 * (1 - v) := by linarith only [hv]
  have hW : 2 * (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 w.1 w.1 ≤
      gRef.inner x w w := by
    rw [hinner]
    exact (mul_le_mul_of_nonneg_right hcoeff ha).trans
      (le_add_of_nonneg_right (mul_self_nonneg w.2))
  have hU : 2 * (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 u.1 u.1 ≤
      gRef.inner x u u := by
    rw [hinner]
    exact (mul_le_mul_of_nonneg_right hcoeff hb).trans
      (le_add_of_nonneg_right (mul_self_nonneg u.2))
  have hle := real_aux _ _ _ _ _ hb hW hU hcs hUdef hU0 hW0
  rw [Real.sqrt_le_left (by positivity)]
  rw [mul_pow, Real.sq_sqrt hW0]
  linarith only [hle]

theorem IncomingBackwardNeck.band_cyl (B : IncomingBackwardNeck H i neck r) (hk : 2 ≤ k)
    (hδ : δ ≤ 1 / 40000) :
    ∀ v : ℝ, v ∈ Icc (-1 / 2 : ℝ) 0 → ∀ x : Neck.StaticCap.neckBuffer δ, x ∈ Neck.StaticCap.neckClosedTest δ →
      3 / 5 ≤ metricScalarAt (B.metric v) x ∧
      ∀ w : TangentSpace Neck.StaticCap.NeckCylinderModel x,
        (show ℝ from mfderiv Neck.StaticCap.NeckCylinderModel 𝓘(ℝ, ℝ) (fun y : Neck.StaticCap.neckBuffer δ => y.1.2) x w) ^ 2 ≤
          2 * (B.metric v).inner x w w := by
  obtain ⟨η, hη, hbound⟩ := B.derivNorm_le hk
  intro v hv x hx
  have hv' : v ∈ Icc (-1 : ℝ) 0 := ⟨by linarith only [hv.1], hv.2⟩
  have hv1 : v < 1 := hv.2.trans_lt zero_lt_one
  set gRef := (DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) v).restrictOpen
    (Neck.StaticCap.neckBuffer δ) with hgRef
  have hsmall : ∀ m : ℕ, m ≤ 2 → metricDerivNorm m (B.metric v) gRef gRef x ≤ η :=
    fun m hm => hbound v hv' x hx m hm
  have hηs : η ≤ 1 / 40000 := hη.le.trans hδ
  refine ⟨?_, fun w => ?_⟩
  · have h := abs_scalar_curvature_sub_le_of_small_metric_derivatives (B.metric v) gRef x η
      (by linarith only [hηs]) hsmall (1 / 2)
      (fun w => ricciSharp_shrinkingCylinder_norm_le hv.2 x w)
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
    rw [hdim] at h
    have hR : metricScalarAt gRef x = (1 - v)⁻¹ := by
      rw [hgRef, RicciRestriction.metricScalarAt_restrictOpen]
      exact DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_scalar hv1 x.1
    rw [hR] at h
    have h23 : (2 : ℝ) / 3 ≤ (1 - v)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (sub_pos.mpr hv1)]
      norm_num
      linarith only [hv.1]
    have hfrac : (3 : ℝ) * ((240 * 3 * η + η * (1 / 2)) / (1 - η)) ≤ 3 / 50 := by
      rw [← mul_div_assoc, div_le_iff₀ (by linarith only [hηs])]
      linarith only [hηs]
    have := (abs_le.mp h).1
    push_cast at this
    linarith only [this, h23, hfrac]
  · have h0 := hsmall 0 (by norm_num)
    have hcmp := (Geometry.Metric.sqrt_inner_comparison_of_metric_difference (B.metric v) gRef x
      η (by linarith only [hηs]) h0 w).1
    have hA : 0 ≤ gRef.inner x w w := metric_inner_self_nonneg _ _ _
    have hB' : 0 ≤ (B.metric v).inner x w w := metric_inner_self_nonneg _ _ _
    have hsq := pow_le_pow_left₀ (by positivity) hcmp 2
    rw [mul_pow, Real.sq_sqrt (by linarith only [hηs]), Real.sq_sqrt hA,
      Real.sq_sqrt hB'] at hsq
    have hinner : gRef.inner x w w =
        2 * (1 - v) * (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2)).inner x.1.1 w.1 w.1 +
          w.2 * w.2 := DifferentialGeometry.RicciFlow.shrinkingCylinderMetric_inner hv1 x.1 w w
    have hround := metric_inner_self_nonneg (Geometry.roundMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) (n := 2))
      x.1.1 w.1
    have hlow : w.2 ^ 2 ≤ gRef.inner x w w := by
      rw [hinner]
      nlinarith only [mul_nonneg (by linarith only [hv.2] : (0 : ℝ) ≤ 2 * (1 - v)) hround]
    have hhalf : (1 / 2 : ℝ) * gRef.inner x w w ≤ (B.metric v).inner x w w :=
      (mul_le_mul_of_nonneg_right (by linarith only [hηs]) hA).trans hsq
    rw [Neck.mfderiv_height_apply]
    linarith only [hlow, hhalf]

end DifferentialGeometry.RicciFlow.Surgery.Topology
end

end IncomingNeckBandCylinderComparisonSource
