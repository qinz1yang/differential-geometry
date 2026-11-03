module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortEdgeClausesB

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupply

variable (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz
  θ W g δn n B oM) (sgnf cf : S.EdgeIdx → S.IntTag → ℝ)
  (jref : (actualSlots S).stageCloud 1 → S.EdgeIdx)
  (pre : (actualSlots S).stageCloud 1 → W.pieceInterior ⊤)

theorem stage_table_small_marker_kernel (hΔ1 : 1 ≤ Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000)
    (hV : 0 ≤ V) (hβ1 : 0 < β 1) (hb : 0 < b)
    (hpre : ∀ x, (letI := inducedMetricSpace S.completion.metric
        dist (pre x) (jref x).1 < 100 * Δ * S.rho (jref x).1) ∧
      |S.edgeEta (jref x).1 (pre x)| ≤ 7 * Δ ∧ S.edgeHeightRaw (pre x) ≤ 7 * Δ ∧
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap (pre x).val) = x.1) :
    ∀ x (hx : x ∈ (actualSlots S).stageCloud 1), ∀ q : W.pieceInterior ⊤,
      (actualSlots S).stageProj 1 (S.boundaryOriginalMap q.val) = x →
      ∀ m : S.MarkerIdx, S.rho (S.markerCentre m) < S.rho q / 5 →
        ∀ v : ℝ, ((fderiv ℝ
            (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
              S.edgeStageModel sgnf cf (jref ⟨x, hx⟩).1)
          (S.edgeEta (jref ⟨x, hx⟩).1 (pre ⟨x, hx⟩)) v) (S.markerTag m)).snd = 0 := by
  intro x hx q hq m hm v
  have h := hpre ⟨x, hx⟩
  have hj := (Set.Finite.mem_toFinset _).mp (jref ⟨x, hx⟩).2
  rw [S.edgeStageModel_comp sgnf cf hj]
  have hΔ0 : 0 < Δ := by linarith only [hΔ1]
  exact S.edge_pp_point hΔ1 hΛ hΛΔ hV hβ1 hb _ _ _ h.1 (by linarith only [h.2.1, hΔ0])
    (by linarith only [h.2.2.1, hΔ0]) (hq.trans h.2.2.2.symm) m hm _ v

theorem stage_table_small_block (hΔ0 : 0 < Δ) (hΛ : 0 ≤ Λ) (hΛΔ : 1000000 * Δ * Λ < 1 / 100000) :
    ∀ a ∈ S.stageCentres 1, ∀ m : S.MarkerIdx,
      S.rho (S.markerCentre m) ≤ smallBlockFactor 1 * S.rho a →
      ∀ u, (⇑(ContinuousLinearMap.id ℝ (BlockSpace (fun _ : S.IntTag => ℝ²))) ∘
        S.edgeStageModel sgnf cf a) u (S.markerTag m) = 0 := by
  intro a ha m hm u
  have ha' : a ∈ (letI := inducedMetricSpace S.completion.metric
      letI := S.completion.complete
      S.family.edgeB.centres) := ha
  rw [S.edgeStageModel_comp sgnf cf ha']
  exact S.edge_small_block hΔ0 hΛ hΛΔ _ _ _ m
    (show S.rho (S.markerCentre m) ≤ 99 / 100 * S.rho a from hm) u

end BoundarySupply

end DifferentialGeometry.Geometry.Collapse
