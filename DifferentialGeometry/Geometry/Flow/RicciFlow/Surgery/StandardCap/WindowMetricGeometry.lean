module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricWindowCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.InitialFlowComparison
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCompactness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWindowVolume
public import DifferentialGeometry.Geometry.Neck.StandardCapWindowRadius

@[expose] public section

section FullMetricInitialComparisonSource

set_option autoImplicit false
noncomputable section
open Set Function TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Metric
  DifferentialGeometry.Topology.ThreeManifold.Surgery
  DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap
private local instance {B : ℝ} {hB : 0 < B} : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance {B : ℝ} {hB : 0 < B} : IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
private theorem initial_standard_cap_comparison_parameters
    (N : ℕ) (r D σ C ε : ℝ) (hr : 0 < r) (hfit : 2 * r ≤ D)
    (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ η ε₀ : ℝ, 0 < η ∧ η ≤ σ ∧ η < 1 ∧
      (∀ S : StandardSolution, ENNReal.ofReal η < S.val.lifetime) ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
        [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
        [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
        {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
        {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {m : ℕ} {ζ : ℝ}
        (w : CanonicalStaticInsertionWitness d A hA D m ζ),
      N ≤ m → ζ ≤ ε₀ →
      ∀ (J : Analysis.TimeInterval.RealTimeInterval), Icc 0 σ ⊆ J.carrier → Ioo 0 σ ⊆ J.regular →
        ∀ L : SolutionBasic.SolutionFamily (I := Background.ThreeModel) (M := StaticCap.standardCapWindow D),
        IsSolutionOn L J → L.metric 0 = w.windowMetric →
        (∀ (p : StaticCap.standardCapWindow D) (i j : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)),
          ContMDiffOn (𝓘(ℝ, ℝ).prod Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
            (fun q : ℝ × StaticCap.standardCapWindow D =>
              DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (L.metric q.1) p q.2 i
                j)
            (Icc 0 σ ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace Background.ThreeModel) p).baseSet)) →
        (∀ j ≤ N, ∀ t ∈ Icc 0 σ, ∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ 2 * r →
          nablaKRm04NormSqIntrinsic L j t x ≤ C) →
        ∀ S : StandardSolution, ∀ t ∈ Icc 0 η,
          metricDerivNormSupOn {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r} N
            (L.metric t) ((S.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
            (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (StaticCap.standardCapWindow D)) < ε := by
  obtain ⟨η₀, ε₀, hη₀, hη₀σ, hε₀, hε₀half, hcompare⟩ :=
    exists_uniform_initial_standard_cap_comparison D r (2 * r) σ ε
      (by linarith) hfit hσ hε N (fun _ => Real.sqrt C)
  obtain ⟨α, hα, _, _, hlife, _⟩ := standard_uniform_initial_window
  let η := min η₀ (min (1 / 2) α)
  have hη : 0 < η := lt_min hη₀ (lt_min (by norm_num) hα)
  have hη₀le : η ≤ η₀ := min_le_left _ _
  have hησ : η ≤ σ := hη₀le.trans hη₀σ
  have hη1 : η < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hηlife (S : StandardSolution) : ENNReal.ofReal η < S.val.lifetime :=
    (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (hlife S)
  refine ⟨η, ε₀, hη, hησ, hη1, hηlife, hε₀, hε₀half, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ g x₀ δ k d A hA m ζ w hNm hζ
    J hcarrier hregular L hL hzero hgram hcurv S t ht
  apply hcompare w hNm hζ J σ hσ.le le_rfl hcarrier hregular L hL hzero hgram
    (fun j hj s hs x hx => ?_) S t (by rw [min_eq_left hη₀σ];exact ⟨ht.1,ht.2.trans hη₀le⟩)
  unfold CurvatureOperator.Derivatives.curvDerivNorm
  rw [DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.curvNormSq_eq]
  exact Real.sqrt_le_sqrt (hcurv j hj s hs x hx.le)

theorem exists_uniform_finiteFullPreparedMetric_initial_standard_cap_comparison
    (N : ℕ) (r D P B εtarget : ℝ) (hr : 0 < r) (hD : 64 * r < D)
    (hP : 0 < P) (hεtarget : 0 < εtarget) :
    ∃ τ ε₀ : ℝ, 0 < τ ∧ τ < 1 ∧
      (∀ S : StandardSolution, ENNReal.ofReal τ < S.val.lifetime) ∧
      0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧
      ∀ {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [Fact (Module.finrank ℝ E = 3)] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
        [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
      {ι : Type*} [Finite ι] {precision : ι → ℝ}
      (hδ : ∀ i, 0 < precision i) (f : ∀ i : ι, bufferedCylinder (precision i) → M)
      (hf : ∀ i, _root_.Topology.IsOpenEmbedding (f i))
      (hdisj : Pairwise (fun i j => Disjoint (range (f i)) (range (f j))))
      (hs : ∀ i, IsLocalDiffeomorph CylinderModel I ∞ (f i))
      (U : Opens M) (g : SmoothRiemannianMetric I U)
      (R : Set (ConnectedComponents (cutCore f)))
      (hRet : MapsTo (Subtype.val : cutCore f → M) (retainedCore f R) U)
      (c : ℝ) (hc : 4 ≤ c)
      (x₀ : ι → U) (order : ι → ℕ)
      (d₀ : ∀ i, normalizedDatum g (x₀ i) (precision i) (order i))
      (hOriginal : ∀ i, f i = neckAmbientMap U (d₀ i))
      {k' : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R} → ℕ}
      (hrec : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (c * precision
        b.val.1)⁻¹ + 1 ≤ (precision b.val.1)⁻¹)
      (d : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, normalizedDatum g
      ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2)) (c * precision b.val.1) (k' b))
      (hmap : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d b).map = (d₀
        b.val.1).recenteringMap (cuttingSign_sq b.val.2) (hrec b))
      (hside : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}, (d
        b).retainedSide = true)
      {A ε : ℝ} {hA : 0 < A} {m : ℕ}
      (w : ∀ b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R},
        CanonicalStaticInsertionWitness (d b) A hA D m ε)
      [SigmaCompactSpace M] (b : {b : ι × Bool // cuttingSphereComponent hδ f hf hdisj b ∈ R}), ε
        ≤ ε₀ → N + 2 ≤ m →
    let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
    let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf
      i).injective) hdisj) := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
    let : IsManifold (𝓡 3) ∞ (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective)
      hdisj) := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
    let : T2Space (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) :=
      finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
    let : SigmaCompactSpace (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective)
      hdisj) := finiteCapQuotient_sigmaCompactSpace transitionEnd_pos hδ f hf hdisj
    let : SigmaCompactSpace (finiteCapRetained transitionEnd_pos hδ f hf hdisj R) :=
      isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) ((finiteCapRetained
        transitionEnd_pos hδ f hf hdisj R)).isOpen)
    let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal
      hrec d hmap hside w
    let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
    let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
    ∀ [CompactSpace (finiteCapRetained transitionEnd_pos hδ f hf hdisj R)], ∀ a : ℝ, P ≤ a * Q →
      (∀ x, InFixedHamiltonIveyRegion gRet a x) →
      (∀ x, metricScalarAt gRet x ≤ B * Q) →
      ∃ T : ℝ, τ < T ∧ ∃ H : FlowTo (scaleMetric Q (d b).scalar_pos gRet) T,
        ∃ L : SolutionBasic.SolutionFamily (I := 𝓡 3) (M := StaticCap.standardCapWindow D),
          IsSolutionOn L (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T H.time_pos) ∧ L.metric 0 = (w b).windowMetric ∧
          (∀ t (x : StaticCap.standardCapWindow D) (v z : TangentSpace (𝓡 3) x),
            (L.metric t).inner x v z = (H.S.metric t).inner ((F ∘ (w b).window) x)
              (mfderiv (𝓡 3) (𝓡 3) (F ∘ (w b).window) x v)
              (mfderiv (𝓡 3) (𝓡 3) (F ∘ (w b).window) x z)) ∧
          (∀ (p : StaticCap.standardCapWindow D) (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
            ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
              (fun q : ℝ × StaticCap.standardCapWindow D =>
                DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (L.metric q.1) p q.2
                  i j)
              (Icc 0 τ ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)) p).baseSet)) ∧
          ∀ S : StandardSolution, ∀ t ∈ Icc 0 τ,
            metricDerivNormSupOn {x : StaticCap.standardCapWindow D | ‖x.val‖ ≤ r} N
              (L.metric t) ((S.val.metric t).restrictOpen (StaticCap.standardCapWindow D))
              (DifferentialGeometry.Geometry.Neck.standardCapMetric.restrictOpen (StaticCap.standardCapWindow D)) < εtarget := by
  obtain ⟨σ, C, hσ, hC, hproduce⟩ :=
    exists_uniform_finiteFullPreparedMetric_window_flow_curvature_derivative_bound
      N (64 * r) P B (mul_pos (by norm_num) hr) hP
  obtain ⟨τ, ε₀, hτ, hτσ, hτ1, hτlife, hε₀, hε₀half, hcompare⟩ :=
    initial_standard_cap_comparison_parameters N r D σ C εtarget hr
      (by linarith only [hr, hD]) hσ hεtarget
  refine ⟨τ, ε₀, hτ, hτ1, hτlife, hε₀, hε₀half, ?_⟩
  intro E H M _ _ _ _ _ I _ _ _ _ _ ι _ precision hδ f hf hdisj hs U g R hRet
    c hc x₀ order d₀ hOriginal k' hrec d hmap hside A ε hA m w _ b heps hm
  let : LocallyPathConnectedSpace M := originalModel_locallyPathConnected I Fact.out
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf
    i).injective) hdisj) := finiteCapChartedSpace I Fact.out transitionEnd_pos hδ f hf hdisj
  let : IsManifold (𝓡 3) ∞ (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective)
    hdisj) := finiteCapQuotient_isManifold Fact.out transitionEnd_pos hδ f hf hdisj hs
  let : T2Space (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective) hdisj) :=
    finiteCapQuotient_t2Space transitionEnd_pos hδ f hf hdisj
  let : SigmaCompactSpace (FiniteCapQuotient transitionEnd_pos hδ f (fun i => (hf i).injective)
    hdisj) := finiteCapQuotient_sigmaCompactSpace transitionEnd_pos hδ f hf hdisj
  let : SigmaCompactSpace (finiteCapRetained transitionEnd_pos hδ f hf hdisj R) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen (𝓡 3) ((finiteCapRetained
      transitionEnd_pos hδ f hf hdisj R)).isOpen)
  let gRet := finiteFullPreparedMetric I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal
    hrec d hmap hside w
  let F := finiteFullWitnessMap I Fact.out transitionEnd_pos hδ f hf hdisj hs R c hc b
  let Q := metricScalarAt g ((d₀ b.val.1).offsetPoint (cuttingSign_sq b.val.2))
  change ∀ [CompactSpace (finiteCapRetained transitionEnd_pos hδ f hf hdisj R)], _
  intro hcompact a ha hfixed hscalar
  obtain ⟨T, hσT, H, L, hL, hLstart, hmetric, hgram, hamb, hcurv⟩ :=
    hproduce (E := E) (H := H) (M := M) (ι := ι) (precision := precision)
      I hδ f hf hdisj hs U g R hRet c hc x₀ order d₀ hOriginal
      (k' := k') hrec d hmap hside (A := A) (D := D) (ε := ε) (hA := hA) (m := m) w b (heps.trans
        hε₀half) hm hD a ha hfixed hscalar
  refine ⟨T, hτσ.trans_lt hσT, H, L, hL, hLstart, hmetric, ?_, ?_⟩
  · intro p i j
    exact (hgram p i j).mono (prod_mono (Icc_subset_Icc le_rfl hτσ) subset_rfl)
  · intro S t ht
    have hcarrier : Icc 0 σ ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T H.time_pos).carrier :=
      fun s hs => ⟨hs.1, hs.2.trans_lt hσT⟩
    have hregular : Ioo 0 σ ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T H.time_pos).regular :=
      fun s hs => ⟨hs.1, hs.2.trans hσT⟩
    exact hcompare (w b) ((Nat.le_add_right N 2).trans hm) heps _ hcarrier hregular L hL
      hLstart hgram
      (fun j hj s hs x hx => hcurv j hj s hs x (by nlinarith only [hr, hx])) S t ht

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end
end FullMetricInitialComparisonSource

section FineCapRealizationSource

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap

universe u

def FineCapRealization {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) (D' : ℝ) (m' : ℕ) (ε' : ℝ) : Prop :=
  ∃ (x₀ : E.incoming.terminalRegularOpen) (δ : ℝ) (k : ℕ)
    (d : normalizedDatum E.terminal.metric x₀ δ k)
    (w : DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness d
      fixed.collarLength fixed.collar_pos D' m' ε')
    (J : StaticCap.standardCapWindow D' → Q.Carrier),
    IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ J ∧
    metricScalarAt E.terminal.metric x₀ = S.neck.scale ∧
    (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
      S.neck.scale * E.outputMetric.inner (J x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J x z)) ∧
    ∀ z : Topology.Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow D',
      ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      J x = S.inclusion (S.witness.cap z)

namespace FineCapRealization

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ} {b : E.RetainedBoundaryIndex}

theorem mono {S : E.PresentedStaticCap fixed D m ε b}
    {D' D'' ε' ε'' : ℝ} {m' m'' : ℕ} (h : FineCapRealization S D' m' ε')
    (hD'' : 0 < D'') (hDD : D'' ≤ D')
    (hcap : DifferentialGeometry.Geometry.Neck.transitionEnd < D'' + 1)
    (hm : m'' ≤ m') (hε : ε' ≤ ε'') : FineCapRealization S D'' m'' ε'' := by
  obtain ⟨x₀, δ, k, d, w, J, hJ, hscale, hmetric, hcover⟩ := h
  let hsub : StaticCap.standardCapWindow D'' ≤ StaticCap.standardCapWindow D' :=
    fun _ hx => hx.trans_le (add_le_add hDD (le_refl 1))
  refine ⟨x₀, δ, k, d, (w.weakenOrderAccuracy hm hε).restrictWindow hD'' hDD,
    J ∘ TopologicalSpace.Opens.inclusion hsub,
    hJ.comp (isSmoothEmbedding_opens_inclusion hsub) (by simp), hscale, ?_, ?_⟩
  · intro x v z
    rw [DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric,
      DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness.weakenOrderAccuracy_windowMetric]
    refine (hmetric (TopologicalSpace.Opens.inclusion hsub x) v z).trans ?_
    have hmd : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel J
        (TopologicalSpace.Opens.inclusion hsub x) :=
      hJ.contMDiff.mdifferentiableAt (by simp)
    have hmd' : MDifferentiableAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (TopologicalSpace.Opens.inclusion hsub) x :=
      (contMDiff_inclusion (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (n := ∞) hsub).contMDiffAt.mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    rw [mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hsub) (g := J) hmd hmd' v,
      mfderiv_comp_apply x (f := TopologicalSpace.Opens.inclusion hsub) (g := J) hmd hmd' z,
      mfderiv_opens_incl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) hsub x]
    rfl
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    refine ⟨⟨x.val, hx.trans_lt hcap⟩, hx, ?_⟩
    change J ⟨x.val, (hx.trans_lt hcap).trans_le (add_le_add hDD (le_refl 1))⟩ = _
    exact hpoint

end FineCapRealization

theorem fineCapRealization_of_sameCap {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    {E : EventData.MetricCutCapEvent P Q a s} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b)
    {D' ε' : ℝ} {m' : ℕ} (S' : E.PresentedStaticCap fixed D' m' ε' b)
    (hS' : S'.hasCanonicalWindow) (hscale : S'.neck.scale = S.neck.scale)
    (hcap : ∀ z, S'.inclusion (S'.witness.cap z) = S.inclusion (S.witness.cap z)) :
    FineCapRealization S D' m' ε' := by
  obtain ⟨x₀, δ, k, d, w, hsc, hmetric, hcover⟩ := hS'
  refine ⟨x₀, δ, k, d, w, S'.window, S'.window_smooth, hsc.trans hscale, ?_, ?_⟩
  · intro x v z
    rw [← hscale]
    exact hmetric x v z
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    exact ⟨x, hx, hpoint.trans (hcap z)⟩

end DifferentialGeometry.RicciFlow.Surgery.StandardCap
end
end FineCapRealizationSource

section WindowIntrinsicBallSource

open DifferentialGeometry.Geometry.Metric.Convergence

set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ}
  {m : ℕ} {ε : ℝ}

theorem exists_window_intrinsic_ball_control
    (w : CanonicalStaticInsertionWitness d A hA D m ε)
    (heps : ε ≤ 1 / 2) {ρ : ℝ} (hρ : 0 < ρ) (hρD : ρ < D) :
    ∃ p : StaticCap.standardCapWindow D, p.val = 0 ∧
      IsCompact {y : StaticCap.standardCapWindow D |
        riemannianEDistOf w.windowMetric p y ≤ ENNReal.ofReal (ρ / 4)} ∧
      ({y : StaticCap.standardCapWindow D |
        riemannianEDistOf w.windowMetric p y ≤ ENNReal.ofReal (ρ / 4)} ⊆
        {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ ρ}) ∧
      (∀ x : StaticCap.standardCapWindow D, ‖x.val‖ ≤ ρ / 32 →
        riemannianEDistOf w.windowMetric p x ≤ ENNReal.ofReal (ρ / 8)) := by
  let p : StaticCap.standardCapWindow D := ⟨0, by
    change ‖(0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < D + 1
    simp only [norm_zero]
    linarith⟩
  have hid : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (@id (StaticCap.standardCapWindow D)) :=
    (Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel (StaticCap.standardCapWindow D) ∞).isLocalDiffeomorph
  have hmodel : riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric p.val ρ = Metric.closedBall 0 ρ := by
    ext x
    change riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric 0 x ≤ ENNReal.ofReal ρ ↔ dist x 0 ≤ ρ
    rw [StandardCap.edist_zero, dist_zero_right, ENNReal.ofReal_le_ofReal_iff hρ.le]
  have hsource : riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric p.val ρ ⊆ StaticCap.standardCapWindow D := by
    intro x hx
    have hh : ‖x‖ ≤ ρ := by simpa only [hmodel, Metric.mem_closedBall, dist_zero_right] using hx
    change ‖x‖ < D + 1
    linarith
  have hcpt : IsCompact (riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric p.val ρ) := by
    rw [hmodel]
    exact isCompact_closedBall 0 ρ
  have hnorm (x : StaticCap.standardCapWindow D)
      (hx : x.val ∈ riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric p.val ρ) : ‖x.val‖ ≤ ρ := by
    simpa only [hmodel, Metric.mem_closedBall, dist_zero_right] using hx
  have hlow (x : StaticCap.standardCapWindow D)
      (hx : x.val ∈ riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.metric p.val ρ)
      (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
      DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤ (2 : ℝ)^2 * w.windowMetric.inner (id x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel id x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel id x v) := by
    rw [mfderiv_id]
    change DifferentialGeometry.Geometry.Neck.metric.inner x.val v v ≤ 2^2 * w.windowMetric.inner x v v
    have hb := (w.window_inner_bounds heps ((hnorm x hx).trans_lt hρD) v).1
    rw [standardCapMetric_eq_metric, SmoothRiemannianMetric.restrictOpen_inner] at hb
    have hn := metric_inner_self_nonneg w.windowMetric x v
    nlinarith
  have hcap := DifferentialGeometry.Geometry.Comparison.ball_subset_image_of_metric_lower_on_opens w.windowMetric DifferentialGeometry.Geometry.Neck.metric
    (StaticCap.standardCapWindow D) id hid injective_id p hρ (by norm_num : (0 : ℝ) < 2)
    hcpt hsource hlow
  have hsub : {y : StaticCap.standardCapWindow D |
      riemannianEDistOf w.windowMetric p y ≤ ENNReal.ofReal (ρ/4)} ⊆
      {y : StaticCap.standardCapWindow D | ‖y.val‖ ≤ ρ} := by
    intro y hy
    have hy' : y ∈ riemannianBallOf w.windowMetric (id p) (ρ/2) :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ρ/2)).mpr
        (by linarith))
    obtain ⟨z,hz,hzy⟩ := hcap hy'
    change z = y at hzy
    subst y
    exact hnorm z hz
  have hc : IsCompact {y : StaticCap.standardCapWindow D |
      riemannianEDistOf w.windowMetric p y ≤ ENNReal.ofReal (ρ/4)} :=
    DifferentialGeometry.Geometry.Comparison.isCompact_riemannianClosedBallOf_of_metric_lower_on_opens w.windowMetric DifferentialGeometry.Geometry.Neck.metric
      (StaticCap.standardCapWindow D) id hid injective_id p hρ (by norm_num : (0 : ℝ) < 2)
      (by linarith : ρ/4 < ρ/2) hcpt hsource hlow
  refine ⟨p,rfl,hc,hsub,?_⟩
  obtain ⟨q,hq,hinner⟩ := DifferentialGeometry.Geometry.Neck.window_image_closedBall_subset_ball_of_metric_upper
    w.windowMetric (r := ρ/32) (R := ρ) (by positivity) (by linarith) hρD
    id hid injective_id (by
      intro x hx v
      rw [mfderiv_id]
      change w.windowMetric.inner x v v ≤ 2 * DifferentialGeometry.Geometry.Neck.metric.inner x.val v v
      have hb := (w.window_inner_bounds heps (hx.trans_lt hρD) v).2
      rw [standardCapMetric_eq_metric, SmoothRiemannianMetric.restrictOpen_inner] at hb
      have hn := metric_inner_self_nonneg DifferentialGeometry.Geometry.Neck.metric x.val v
      nlinarith)
  have hqp : q = p := Subtype.ext hq
  subst q
  intro x hx
  have hb := hinner (mem_image_of_mem id hx)
  change riemannianEDistOf w.windowMetric p x < ENNReal.ofReal (2*(ρ/32)) at hb
  exact hb.le.trans (ENNReal.ofReal_le_ofReal (by linarith))

end DifferentialGeometry.RicciFlow.Surgery.StandardCap.CanonicalStaticInsertionWitness
end
end WindowIntrinsicBallSource
