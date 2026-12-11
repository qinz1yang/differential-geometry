module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricWindowCapture
public import DifferentialGeometry.Geometry.Metric.Comparison.CurveLength
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

section FirstExitMoved


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.FirstExit.EuclideanAmbientSpace := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.FirstExit.CylinderModel := (𝓡 2).prod 𝓘(ℝ)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.FirstExit.EuclideanAmbientSpace (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
private theorem first_exit_distance_lower
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold ThreeModel ∞ X]
    (gX : SmoothRiemannianMetric ThreeModel X) {K : Set X} (hK : IsClosed K)
    (pole : X) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hball : riemannianBallOf gX pole R ⊆ interior K)
    (γ : ℝ → X) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 γ (Icc 0 T))
    (hstart : γ 0 ∈ riemannianBallOf gX pole (R / 2))
    (hexit : γ T ∉ K) :
    ∃ τ : ℝ, τ ∈ Ioc 0 T ∧ (∀ t ∈ Icc 0 τ, γ t ∈ K) ∧ γ τ ∈ frontier K ∧
      ENNReal.ofReal (R / 2) ≤ riemannianEDistOf gX (γ 0) (γ τ) ∧
      riemannianEDistOf gX (γ 0) (γ τ) ≠ ⊤ ∧
      R / 2 ≤ (riemannianEDistOf gX (γ 0) (γ τ)).toReal := by
  obtain ⟨τ, hτ, hstay, hfront, hdist⟩ :=
    DifferentialGeometry.exists_first_exit_edist_ge hK hR hT
      (riemannianEDistOf gX) hball
      (fun x y z => riemannianEDistOf_triangle gX x y z)
      hγ.continuousOn hstart hexit
  have hfinite : riemannianEDistOf gX (γ 0) (γ τ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (DifferentialGeometry.riemannianEDistOf_le_arcLength gX hτ.1.le
        (hγ.mono (Icc_subset_Icc le_rfl hτ.2)))
  refine ⟨τ, hτ, hstay, hfront, hdist, hfinite, ?_⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hdist

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.FirstExit.CylinderModel I ∞ (f i))
local notation "ModelGQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "ModelGRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "ModelGOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "ModelGB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)

theorem finiteFullPreparedMetric_exists_window_first_exit_distance
    (b : ModelGB) (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ < D) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.FirstExit.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
    let Φ := F ∘ (w b).window
    let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
    let gQ := scaleMetric Q (d b).scalar_pos gRet
    let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
    ∀ (γ : ℝ → ModelGRet) {T : ℝ}, 0 < T →
      ContMDiffOn 𝓘(ℝ, ℝ) ThreeModel 1 γ (Icc 0 T) →
      γ 0 ∈ Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ / 32} → γ T ∉ K →
      ∃ τ : ℝ, τ ∈ Ioc 0 T ∧ (∀ t ∈ Icc 0 τ, γ t ∈ K) ∧ γ τ ∈ frontier K ∧
        ENNReal.ofReal (ρ / 4) ≤ riemannianEDistOf gQ (γ 0) (γ τ) ∧
        riemannianEDistOf gQ (γ 0) (γ τ) ≠ ⊤ ∧
        ρ / 4 ≤ (riemannianEDistOf gQ (γ 0) (γ τ)).toReal := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.FirstExit.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
  let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
  let Φ := F ∘ (w b).window
  let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
  let gQ := scaleMetric Q (d b).scalar_pos gRet
  let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
  dsimp only
  intro γ T hT hγ hstart hexit
  have hΦ : Continuous Φ :=
    (contMDiff_finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b).continuous.comp
      (w b).window.continuous
  have hsource : IsCompact {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ} := by
    apply _root_.Topology.IsInducing.subtypeVal.isCompact_preimage'
      (show IsCompact {x : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace | ‖x‖ ≤ ρ} from by
        simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ρ)
    intro x hx
    refine ⟨⟨x, ?_⟩, rfl⟩
    change ‖x‖ < D + 1
    change ‖x‖ ≤ ρ at hx
    linarith
  have hK : IsCompact K := hsource.image hΦ
  have hcap : riemannianBallOf gQ (F ((w b).data.tip)) (ρ / 2) ⊆ K :=
    finiteFullPreparedMetric_normalized_tip_ball_subset_window_image
      I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b heps hρ hρD
  have hopen : IsOpen (riemannianBallOf gQ (F ((w b).data.tip)) (ρ / 2)) :=
    isOpen_lt (continuous_riemannianEDist gQ _) continuous_const
  have hinterior := interior_maximal hcap hopen
  have hstart8 : γ 0 ∈ riemannianBallOf gQ (F ((w b).data.tip)) (ρ / 8) := by
    have hh := finiteFullPreparedMetric_window_image_subset_normalized_tip_ball
      I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b heps
      (by linarith : 0 < ρ / 8) (by linarith : ρ / 8 < D)
    apply hh
    have hr32 : (ρ / 8) / 4 = ρ / 32 := by ring
    simpa only [hr32] using hstart
  have hstart4 : γ 0 ∈ riemannianBallOf gQ (F ((w b).data.tip)) ((ρ / 2) / 2) :=
    hstart8.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨τ, hτ, hstay, hfront, hdistENN, hfinite, hdist⟩ :=
    first_exit_distance_lower gQ hK.isClosed (F ((w b).data.tip)) (half_pos hρ) hT
      hinterior γ hγ hstart4 hexit
  have hr4 : (ρ / 2) / 2 = ρ / 4 := by ring
  rw [hr4] at hdist hdistENN
  exact ⟨τ, hτ, hstay, hfront, hdistENN, hfinite, hdist⟩

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end
end FirstExitMoved

section CapActionMoved


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CapAction.EuclideanAmbientSpace := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CapAction.CylinderModel := (𝓡 2).prod 𝓘(ℝ)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CapAction.EuclideanAmbientSpace (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CapAction.CylinderModel I ∞ (f i))
local notation "ModelGQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "ModelGRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "ModelGOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "ModelGB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)

theorem finiteFullPreparedMetric_action_ge_of_leaves_window
    (b : ModelGB) (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ < D) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CapAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
    let Φ := F ∘ (w b).window
    let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
    let gQ := scaleMetric Q (d b).scalar_pos gRet
    let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
    ∀ (Δ : Analysis.TimeInterval.RealTimeInterval) (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := ModelGRet)),
      IsSolutionOn S Δ → ∀ (poleClock : ℝ) (γ : ℝ → ModelGRet) {v μ B : ℝ},
      0 ≤ μ → 0 ≤ B → ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
      (∀ u ∈ Icc 0 v, poleClock - u ^ 2 ∈ Δ.carrier) →
      (∀ u ∈ Icc 0 v, γ u ∈ K →
        μ * gQ.inner (γ u) (Defs.lVelocity γ u) (Defs.lVelocity γ u) ≤
          (S.metric (poleClock - u ^ 2)).inner (γ u) (Defs.lVelocity γ u) (Defs.lVelocity γ u)) →
      (∀ u ∈ Icc 0 v, -B ≤ S.scalar (poleClock - u ^ 2) (γ u)) →
      γ 0 ∈ Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ / 32} →
      (∃ u ∈ Ioc 0 v, γ u ∉ K) →
      μ * ρ ^ 2 / (32 * v) - 2 * B * v ^ 3 ≤ lRegularizedAction S poleClock γ 0 v := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CapAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
  let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
  let Φ := F ∘ (w b).window
  let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
  let gQ := scaleMetric Q (d b).scalar_pos gRet
  let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
  dsimp only
  intro Δ S hS poleClock γ v μ B hμ hB hγ htime hmetric hscalar hstart hexit
  obtain ⟨u, hu, hexit⟩ := hexit
  obtain ⟨τ, hτ, hstay, _, hsep, _, _⟩ :=
    finiteFullPreparedMetric_exists_window_first_exit_distance
      I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b heps hρ hρD
      γ hu.1 hγ.contMDiffOn hstart hexit
  have hact := lRegularizedAction_ge_of_initial_segment_separation S hS poleClock γ
    hτ.1 (hτ.2.trans hu.2) hμ hB (by linarith : 0 ≤ ρ / 4) gQ hγ htime
    (fun s hs => hmetric s ⟨hs.1, hs.2.trans (hτ.2.trans hu.2)⟩ (hstay s hs)) hscalar hsep
  convert hact using 1
  ring

theorem finiteFullPreparedMetric_curve_mem_window_of_action_lt
    (b : ModelGB) (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ < D) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CapAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
    let Φ := F ∘ (w b).window
    let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
    let gQ := scaleMetric Q (d b).scalar_pos gRet
    let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
    ∀ (Δ : Analysis.TimeInterval.RealTimeInterval) (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := ModelGRet)),
      IsSolutionOn S Δ → ∀ (poleClock : ℝ) (γ : ℝ → ModelGRet) {v μ B : ℝ},
      0 ≤ μ → 0 ≤ B → ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
      (∀ u ∈ Icc 0 v, poleClock - u ^ 2 ∈ Δ.carrier) →
      (∀ u ∈ Icc 0 v, γ u ∈ K →
        μ * gQ.inner (γ u) (Defs.lVelocity γ u) (Defs.lVelocity γ u) ≤
          (S.metric (poleClock - u ^ 2)).inner (γ u) (Defs.lVelocity γ u) (Defs.lVelocity γ u)) →
      (∀ u ∈ Icc 0 v, -B ≤ S.scalar (poleClock - u ^ 2) (γ u)) →
      γ 0 ∈ Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ / 32} →
      lRegularizedAction S poleClock γ 0 v < μ * ρ ^ 2 / (32 * v) - 2 * B * v ^ 3 →
      ∀ u ∈ Icc 0 v, γ u ∈ K := by
  intro instLPC instCS instM instT2
  let := instLPC
  let := instCS
  let := instM
  let := instT2
  intro gRet F Φ Q gQ K Δ S hS poleClock γ v μ B hμ hB hγ htime hmetric hscalar hstart hact u hu
  by_contra hnot
  have hu0 : 0 < u := by
    by_contra hn
    have hueq : u = 0 := le_antisymm (le_of_not_gt hn) hu.1
    subst u
    apply hnot
    obtain ⟨x, hx, hx0⟩ := hstart
    change ‖x.val‖ ≤ ρ / 32 at hx
    exact ⟨x, hx.trans (div_le_self hρ.le (by norm_num)), hx0⟩
  have hge : μ * ρ ^ 2 / (32 * v) - 2 * B * v ^ 3 ≤ lRegularizedAction S poleClock γ 0 v :=
    finiteFullPreparedMetric_action_ge_of_leaves_window
      I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b heps hρ hρD
      Δ S hS poleClock γ hμ hB hγ htime hmetric hscalar hstart ⟨u, ⟨hu0, hu.2⟩, hnot⟩
  exact (not_lt_of_ge hge) hact

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end
end CapActionMoved


set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.ThreeManifold.Surgery DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.EuclideanAmbientSpace := EuclideanSpace ℝ (Fin 3)
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CylinderModel := (𝓡 2).prod 𝓘(ℝ)
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.EuclideanAmbientSpace (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
private theorem metric_inner_ge_initial_of_curvature_bound
    {X : Type*} [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
    [IsManifold ThreeModel ∞ X] [T2Space X] {Δ : Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := X)) (hS : IsSolutionOn S Δ)
    {σ C t : ℝ} (hC : 0 ≤ C) (hcarrier : Icc 0 σ ⊆ Δ.carrier)
    (hregular : Ioo 0 σ ⊆ Δ.regular) (x : X)
    (hRm : ∀ r ∈ Icc 0 σ,
      Real.sqrt (normSq0S (S.metric r) x 4 (S.rm04 r x)) ≤ C)
    (ht : t ∈ Icc 0 σ) (v : TangentSpace ThreeModel x) :
    Real.exp (-(18 * C * σ)) * (S.metric 0).inner x v v ≤
      (S.metric t).inner x v v := by
  have hsq : ∀ r ∈ Icc 0 σ,
      normSq0S (S.metric r) x 4 (S.rm04 r x) ≤ C ^ 2 := by
    intro r hr
    have hb := hRm r hr
    have hn := normSq0S_nonneg (S.metric r) x 4 (S.rm04 r x)
    have he := Real.sq_sqrt hn
    nlinarith [Real.sqrt_nonneg (normSq0S (S.metric r) x 4 (S.rm04 r x))]
  have hcmp := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hregular x hsq
    ht ⟨le_rfl, ht.1.trans ht.2⟩ v).1
  have heq : 2 * (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace : ℝ) ^ 2 * Real.sqrt (C ^ 2) * |t - 0| =
      18 * C * t := by
    rw [Real.sqrt_sq hC, sub_zero, abs_of_nonneg ht.1]
    norm_num [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  rw [heq] at hcmp
  have htime : 18 * C * t ≤ 18 * C * σ :=
    mul_le_mul_of_nonneg_left ht.2 (by positivity)
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg htime))
    (metric_inner_self_nonneg (S.metric 0) x v)).trans hcmp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
variable [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
variable {ι : Type*} [Finite ι] {precision : ι → ℝ}
variable (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
variable (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
variable (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
variable (hs : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.CylinderModel I ∞ (f i))
local notation "ModelGQ" => FiniteCapQuotient transitionEnd_pos hδ f (fun i => _root_.Topology.IsEmbedding.injective (_root_.Topology.IsOpenEmbedding.toIsEmbedding (hf i))) hdisj
variable (U : Opens M) (g : SmoothRiemannianMetric I U)
variable (R : Set (ConnectedComponents (cutCore f)))
variable (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
variable (c : ℝ) (hc : 4 ≤ c)
local notation "ModelGRet" => finiteCapRetained transitionEnd_pos hδ f hf hdisj R
local notation "ModelGOld" => finiteRetainedInteriorOpens transitionEnd_pos hδ f hf hdisj R
local notation "ModelGB" => {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}
variable (x₀ : ι → U) (order : ι → ℕ)
variable (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
variable (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
variable {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
variable (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
variable (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
  ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
variable (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀ b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
variable (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).retainedSide = true)
variable {A D ε : ℝ} {hA : 0 < A} {m : ℕ}
variable (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, CanonicalStaticInsertionWitness (d b) A hA D m ε)

theorem finiteFullPreparedMetric_action_ge_of_window_exit_curvature_bound
    (b : ModelGB) (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ < D) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
    let Φ := F ∘ (w b).window
    let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
    let gQ := scaleMetric Q (d b).scalar_pos gRet
    let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
    ∀ (Δ : Analysis.TimeInterval.RealTimeInterval) (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := ModelGRet)),
      IsSolutionOn S Δ → S.metric 0 = gQ →
      ∀ {σ C : ℝ}, 0 ≤ C → Icc 0 σ ⊆ Δ.carrier → Ioo 0 σ ⊆ Δ.regular →
      (∀ x ∈ K, ∀ t ∈ Icc 0 σ,
        Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) ≤ C) →
      ∀ (poleClock : ℝ) (γ : ℝ → ModelGRet) {v B : ℝ},
      0 ≤ B → ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
      (∀ u ∈ Icc 0 v, poleClock - u ^ 2 ∈ Icc 0 σ) →
      (∀ u ∈ Icc 0 v, -B ≤ S.scalar (poleClock - u ^ 2) (γ u)) →
      γ 0 ∈ Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ / 32} →
      (∃ u ∈ Ioc 0 v, γ u ∉ K) →
      Real.exp (-(18 * C * σ)) * ρ ^ 2 / (32 * v) - 2 * B * v ^ 3 ≤ lRegularizedAction S poleClock γ 0 v := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
  let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
  let Φ := F ∘ (w b).window
  let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
  let gQ := scaleMetric Q (d b).scalar_pos gRet
  let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
  dsimp only
  intro Δ S hS hzero σ C hC hcarrier hregular hRm poleClock γ v B hB hγ htime hscalar hstart hexit
  apply finiteFullPreparedMetric_action_ge_of_leaves_window
    I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b heps hρ hρD
    Δ S hS poleClock γ (Real.exp_pos _).le hB hγ (fun u hu => hcarrier (htime u hu))
    ?_ hscalar hstart hexit
  intro u hu hx
  have hcmp := metric_inner_ge_initial_of_curvature_bound S hS hC hcarrier hregular (γ u)
    (hRm (γ u) hx) (htime u hu) (Defs.lVelocity γ u)
  rw [hzero] at hcmp
  exact hcmp

theorem finiteFullPreparedMetric_curve_mem_window_of_curvature_bound_action_lt
    (b : ModelGB) (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ < D) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
    let Φ := F ∘ (w b).window
    let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
    let gQ := scaleMetric Q (d b).scalar_pos gRet
    let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
    ∀ (Δ : Analysis.TimeInterval.RealTimeInterval) (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := ModelGRet)),
      IsSolutionOn S Δ → S.metric 0 = gQ →
      ∀ {σ C : ℝ}, 0 ≤ C → Icc 0 σ ⊆ Δ.carrier → Ioo 0 σ ⊆ Δ.regular →
      (∀ x ∈ K, ∀ t ∈ Icc 0 σ,
        Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) ≤ C) →
      ∀ (poleClock : ℝ) (γ : ℝ → ModelGRet) {v B : ℝ},
      0 ≤ B → ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 γ →
      (∀ u ∈ Icc 0 v, poleClock - u ^ 2 ∈ Icc 0 σ) →
      (∀ u ∈ Icc 0 v, -B ≤ S.scalar (poleClock - u ^ 2) (γ u)) →
      γ 0 ∈ Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ / 32} →
      lRegularizedAction S poleClock γ 0 v <
        Real.exp (-(18 * C * σ)) * ρ ^ 2 / (32 * v) - 2 * B * v ^ 3 →
      ∀ u ∈ Icc 0 v, γ u ∈ K := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
  let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
  let Φ := F ∘ (w b).window
  let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
  let gQ := scaleMetric Q (d b).scalar_pos gRet
  let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
  dsimp only
  intro Δ S hS hzero σ C hC hcarrier hregular hRm poleClock γ v B hB hγ htime hscalar hstart hact
  apply finiteFullPreparedMetric_curve_mem_window_of_action_lt
    I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b heps hρ hρD
    Δ S hS poleClock γ (Real.exp_pos _).le hB hγ (fun u hu => hcarrier (htime u hu))
    ?_ hscalar hstart hact
  intro u hu hx
  have hcmp := metric_inner_ge_initial_of_curvature_bound S hS hC hcarrier hregular (γ u)
    (hRm (γ u) hx) (htime u hu) (Defs.lVelocity γ u)
  rw [hzero] at hcmp
  exact hcmp

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem finiteFullPreparedMetric_lRegularizedCurve_mem_window_of_action_lt
    (b : ModelGB) (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ < D) :
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w
    let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
    let Φ := F ∘ (w b).window
    let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
    let gQ := scaleMetric Q (d b).scalar_pos gRet
    let K := Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ}
    ∀ (Δ : Analysis.TimeInterval.RealTimeInterval) (S : SolutionBasic.SolutionFamily (I := ThreeModel) (M := ModelGRet)),
      IsSolutionOn S Δ → S.metric 0 = gQ →
      ∀ {σ C : ℝ}, 0 ≤ C → Icc 0 σ ⊆ Δ.carrier → Ioo 0 σ ⊆ Δ.regular →
      (∀ x ∈ K, ∀ t ∈ Icc 0 σ,
        Real.sqrt (normSq0S (S.metric t) x 4 (S.rm04 t x)) ≤ C) →
      ∀ (poleClock : ℝ) (x : ModelGRet) (Z : TangentSpace ThreeModel x) {v B : ℝ},
      0 < v → v ∈ lRegularizedDomain S Δ poleClock x Z → 0 ≤ B →
      let γ := lRegularizedCurve S Δ poleClock x Z
      (∀ u ∈ Icc 0 v, poleClock - u ^ 2 ∈ Icc 0 σ) →
      (∀ u ∈ Icc 0 v, -B ≤ S.scalar (poleClock - u ^ 2) (γ u)) →
      x ∈ Φ '' {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ ρ / 32} →
      lRegularizedAction S poleClock γ 0 v <
        Real.exp (-(18 * C * σ)) * ρ ^ 2 / (32 * v) - 2 * B * v ^ 3 →
      ∀ u ∈ Icc 0 v, γ u ∈ K := by
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.CapCurvatureAction.EuclideanAmbientSpace ModelGQ := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ ModelGQ := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space ModelGQ := finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  dsimp only
  intro Δ S hS hzero σ C hC hcarrier hregular hRm poleClock x Z v B hv hvdom hB htime hscalar hstart hact
  obtain ⟨η, hη, hηid, _, hηrange⟩ := exists_lRegularizedDomain_smoothClamp S poleClock x Z hv hvdom
  let γ := lRegularizedCurve S Δ poleClock x Z
  let β : ℝ → ModelGRet := fun u => γ (η u)
  have hβinf : ContMDiff 𝓘(ℝ, ℝ) ThreeModel ∞ β := by
    have hpair : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace).prod 𝓘(ℝ, ℝ)) ∞
        (fun u : ℝ => (show DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace from Z, η u)) := contMDiff_const.prodMk (contMDiff_iff_contDiff.mpr hη)
    rw [← contMDiffOn_univ]
    exact (lRegularizedCurve_smoothOn S hS poleClock x).comp hpair.contMDiffOn
      (fun u _ => by change η u ∈ lRegularizedDomain S Δ poleClock x Z; exact hηrange u)
  have hβ : ContMDiff 𝓘(ℝ, ℝ) ThreeModel 1 β := hβinf.of_le (by norm_num)
  have heq : EqOn β γ (Icc 0 v) := fun u hu => congrArg γ (hηid hu)
  have hβzero : β 0 = x := (heq ⟨le_rfl, hv.le⟩).trans (lRegularizedCurve_zero S poleClock x Z)
  have hβact : lRegularizedAction S poleClock β 0 v = lRegularizedAction S poleClock γ 0 v :=
    lRegularizedAction_congr S poleClock β γ 0 v
      (fun u hu => heq (by rw [uIoo_of_le hv.le] at hu; exact Ioo_subset_Icc_self hu))
  have hstay := finiteFullPreparedMetric_curve_mem_window_of_curvature_bound_action_lt
    I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal hrec d hmap hside w b heps hρ hρD
    Δ S hS hzero hC hcarrier hregular hRm poleClock β hB hβ htime
    (fun u hu => by rw [heq hu]; exact hscalar u hu)
    (by rw [hβzero]; exact hstart) (hβact.trans_lt hact)
  intro u hu
  simpa only [heq hu] using hstay u hu

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
