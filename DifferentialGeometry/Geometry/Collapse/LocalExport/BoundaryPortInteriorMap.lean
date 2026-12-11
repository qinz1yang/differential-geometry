module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryAugmentedInterior
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMap
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Analysis.Calculus.Cutoff DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Analysis DifferentialGeometry

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
    U₁ U₂ Ue₁ Ue₂)

theorem cgpHeight_eq_edgeBHeight : edgeHeight L = L.edgeBHeight :=
  rfl

theorem cgpEdgeMarker_eq_edgeBMarker : edgeMarker L = L.edgeBMarker :=
  rfl

theorem cgpEdgeDomain_eq_edgeBDomain : edgeSmoothDomain L = L.edgeBDomain :=
  rfl

theorem contMDiff_cgpGlobalMap_family
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (he : e ≤ 1 / 8) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞
      (globalBlockMap L Z) :=
  contMDiff_globalBlockMap_of_edge_cutoff_tsupport_subset_ball L Z hΔ he fun _ hj =>
    (L.tsupport_edgeB_cutoff_subset hΛ hΔ hμ hτ hΔΛ hj).2.2

theorem row_family
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (he : e ≤ 1 / 8) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞
        (globalBlockMap L Z) ∧
      (∀ p, (globalBlockMap L Z p (scaleBlockTag L Z)).snd = ρ p) ∧
      (∀ p, ‖(globalBlockMap L Z p (edgeMarkerBlockTag L Z)).fst‖ =
          ρ p * edgeHeight L p * edgeMarker L p ∧
        (globalBlockMap L Z p (edgeMarkerBlockTag L Z)).snd = ρ p * edgeMarker L p) ∧
      (∀ p, 0 ≤ edgeHeight L p) ∧
      (∀ p, edgeMarker L p = cgpEdgeH (edgeHeight L p / Δ) *
        cfsRamp edgeTransition (1 / 2) 1
          (∑ j : L.edgeB.finite_centres.toFinset, L.edgeB.cutoff j p)) ∧
      (∀ u, cgpEdgeH u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, 3 / 10 ≤ u → cgpEdgeH u = 1 - cfsRamp edgeTransition 8 9 u) ∧
      (∀ (j : L.edgeB.finite_centres.toFinset) p,
        (globalBlockMap L Z p (edgeBlockTag L Z j)).fst =
            (ρ j * L.edgeB.cutoff j p) • planeAxis (L.edgeB.coord j p) ∧
          (globalBlockMap L Z p (edgeBlockTag L Z j)).snd =
            ρ j * L.edgeB.cutoff j p) ∧
      (∀ j p, L.edgeB.cutoff j p ∈ Icc (0 : ℝ) 1) ∧
      (∀ j p, p ∉ ball j (100 * Δ * ρ j) → L.edgeB.cutoff j p = 0) ∧
      (∀ j ∈ L.edgeB.centres, ∀ p ∈ ball j (100 * Δ * ρ j), |L.edgeB.coord j p| < 8 * Δ →
        L.edgeB.cutoff j p = 1 - cfsRamp edgeTransition 8 9 (edgeHeight L p / Δ)) :=
  globalBlockMap_contMDiff_and_edge_rows L Z hΔ he fun _ hj =>
    (L.tsupport_edgeB_cutoff_subset hΛ hΔ hμ hτ hΔΛ hj).2.2

end Generic

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

section Components

variable {K : ℕ} {β : ℕ → ℝ}
  {Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (M : BoundaryCompletion W g) (Bscale : BoundaryScale W g w Λ)
  (F : BoundaryCharts W g M w Λ Bscale β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
    ζ Λz oM)

theorem intTag_eq_cgpTag :
    LocalExport.IntTag M Bscale F =
      (letI := inducedMetricSpace M.metric
       letI := M.complete
       letI := F.instMetricN
       letI := F.instChartedN
       letI := F.instMetricC
       BlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero) :=
  rfl

theorem scaleTag_eq_cgpScaleTag :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    letI := F.instMetricN
    letI := F.instChartedN
    letI := F.instMetricC
    LocalExport.scaleTag (M := M) (Bscale := Bscale) (F := F) =
      scaleBlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero :=
  rfl

theorem edgeTag_eq_cgpEdgeTag :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    letI := F.instMetricN
    letI := F.instChartedN
    letI := F.instMetricC
    LocalExport.edgeTag (M := M) (Bscale := Bscale) (F := F) =
      edgeMarkerBlockTag F.toLocalChartFamilyWithEdgeFamilyOn F.zero :=
  rfl

theorem interiorMapOn_eq_cgpGlobalMap :
    letI := inducedMetricSpace M.metric
    letI := M.complete
    letI := F.instMetricN
    letI := F.instChartedN
    letI := F.instMetricC
    LocalExport.interiorMapOn M Bscale F =
      globalBlockMap F.toLocalChartFamilyWithEdgeFamilyOn F.zero := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  have hcoord : LocalExport.intCoord M Bscale F =
      blockCoord F.toLocalChartFamilyWithEdgeFamilyOn F.zero := by
    funext t
    rcases t with j | j | j | i | bb
    · have hj := (Set.Finite.mem_toFinset _).mp j.2
      change F.circle.coord j.1 = _
      unfold CircleFamilyOn.coord
      rw [dite_eq_left hj]
      rfl
    · rfl
    · rfl
    · rfl
    · cases bb <;> rfl
  have hrad : LocalExport.intRadius M Bscale F =
      blockRadius F.toLocalChartFamilyWithEdgeFamilyOn F.zero := by
    funext t
    rcases t with j | j | j | i | bb
    · rfl
    · rfl
    · rfl
    · rfl
    · cases bb <;> rfl
  have hcut : LocalExport.intCutoff M Bscale F =
      blockCutoff F.toLocalChartFamilyWithEdgeFamilyOn F.zero := by
    funext t
    rcases t with j | j | j | i | bb
    · rfl
    · rfl
    · rfl
    · rfl
    · cases bb <;> rfl
  funext x
  change DifferentialGeometry.Geometry.Metric.blockMap (LocalExport.intRadius M Bscale F) (LocalExport.intCutoff M Bscale F)
      (LocalExport.intCoord M Bscale F) x =
    DifferentialGeometry.Geometry.Metric.blockMap (blockRadius F.toLocalChartFamilyWithEdgeFamilyOn F.zero)
      (blockCutoff F.toLocalChartFamilyWithEdgeFamilyOn F.zero)
      (blockCoord F.toLocalChartFamilyWithEdgeFamilyOn F.zero) x
  rw [hrad, hcut, hcoord]

theorem contMDiff_interiorMapOn (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (he : e ≤ 1 / 8) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : LocalExport.IntTag M Bscale F => ℝ²)) ∞
      (LocalExport.interiorMapOn M Bscale F) := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  rw [interiorMapOn_eq_cgpGlobalMap M Bscale F]
  exact contMDiff_cgpGlobalMap_family F.toLocalChartFamilyWithEdgeFamilyOn F.zero hΛ hΔ hμ hτ
    hΔΛ he

theorem interiorMapOn_scale (x : W.pieceInterior ⊤) :
    (LocalExport.interiorMapOn M Bscale F x LocalExport.scaleTag).snd = Bscale.rho x := by
  let _ := inducedMetricSpace M.metric
  let _ := M.complete
  let _ := F.instMetricN
  let _ := F.instChartedN
  let _ := F.instMetricC
  rw [interiorMapOn_eq_cgpGlobalMap M Bscale F]
  exact globalBlockMap_scaleBlockTag_snd F.toLocalChartFamilyWithEdgeFamilyOn F.zero x

end Components

namespace BoundarySupplyCore

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}
  (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
    W g δn n B oM)

theorem intTag_eq_cgpTag :
    S.IntTag =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       letI := S.family.instMetricN
       letI := S.family.instChartedN
       letI := S.family.instMetricC
       BlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero) :=
  Collapse.intTag_eq_cgpTag S.boundaryCompletion S.scale S.charts

theorem scaleTag_eq_cgpScaleTag :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    S.scaleTag = scaleBlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero :=
  Collapse.scaleTag_eq_cgpScaleTag S.boundaryCompletion S.scale S.charts

theorem edgeTag_eq_cgpEdgeTag :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    S.edgeTag = edgeMarkerBlockTag S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero :=
  Collapse.edgeTag_eq_cgpEdgeTag S.boundaryCompletion S.scale S.charts

theorem interiorMapOn_eq_cgpGlobalMap :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    letI := S.family.instMetricN
    letI := S.family.instChartedN
    letI := S.family.instMetricC
    S.interiorMapOn = globalBlockMap S.family.toLocalChartFamilyWithEdgeFamilyOn S.family.zero := by
  rw [S.interiorMapOn_eq_component]
  exact Collapse.interiorMapOn_eq_cgpGlobalMap S.boundaryCompletion S.scale S.charts

theorem contMDiff_interiorMapOn (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ) (hμ : μ ≤ 1 / 100)
    (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (he : e ≤ 1 / 8) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : S.IntTag => ℝ²)) ∞
      S.interiorMapOn := by
  rw [S.interiorMapOn_eq_component]
  exact Collapse.contMDiff_interiorMapOn S.boundaryCompletion S.scale S.charts hΛ hΔ hμ hτ hΔΛ he

theorem interiorMapOn_scale (x : W.pieceInterior ⊤) :
    (S.interiorMapOn x S.scaleTag).snd = S.rho x := by
  rw [S.interiorMapOn_eq_component]
  exact Collapse.interiorMapOn_scale S.boundaryCompletion S.scale S.charts x

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
