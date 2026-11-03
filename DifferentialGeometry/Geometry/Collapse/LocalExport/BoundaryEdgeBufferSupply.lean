module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeBuffer
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeRimBlocks

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.Analysis DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] interiorCharted interiorManifold
  connectedSpace_interior

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

theorem isProper_interior :
    letI := inducedMetricSpace S.completion.metric
    ProperSpace (W.pieceInterior ⊤) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  exact inducedMetricSpace_properSpace_of_riemannianMetricComplete
    ((riemannianMetricComplete_iff_completeSpace
      (inducedMetricSpace_hmetric S.completion.metric)).mpr S.completion.complete)

def edgeH0 : W.pieceInterior ⊤ → ℝ :=
  edgeRowHeight Δ S.edgeSmoothing (fun x => S.rho x.val)

def edgeSource (j : S.EdgeIdx) : Set (W.pieceInterior ⊤) :=
  letI := inducedMetricSpace S.completion.metric
  {q | dist q j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 q| < 5 * Δ ∧
    S.edgeHeightRaw q < 5 * Δ}

theorem edgeEta_fun_eq (j : S.EdgeIdx) :
    S.edgeEta j.1 =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.edgeB.coord j.1) :=
  funext fun q => S.edgeEta_eq_coord j q

theorem mem_edgeB_centres (j : S.EdgeIdx) :
    (letI := inducedMetricSpace S.completion.metric
     letI := S.completion.complete
     j.1 ∈ S.family.edgeB.centres) :=
  (Set.Finite.mem_toFinset _).mp j.2

theorem isOpen_edgeSource (j : S.EdgeIdx) : IsOpen (S.edgeSource j) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have h := S.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn.isOpen_edgeBSource
    (S.mem_edgeB_centres j)
  have he : S.edgeSource j = {p | p ∈ ball j.1 (100 * Δ * S.rho j.1) ∧
      |S.family.edgeB.coord j.1 p| < 5 * Δ ∧
      S.family.edgeB.smoothing p / S.rho p.val < 5 * Δ} := by
    ext q
    simp only [edgeSource, mem_ofPred_eq, mem_ball, S.edgeEta_eq_coord j q]
    rfl
  rw [he]
  exact h

theorem edge_buffer (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hlam : 100 * Δ * Λ ≤ 1 / 10 ^ 8) (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1)
    (j : S.EdgeIdx) :
    (letI := inducedMetricSpace S.completion.metric
     S.edgeSource j ⊆ ball j.1 (8 * Δ * S.rho j.1)) ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S.edgeEta j.1) (S.edgeSource j) ∧
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ S.edgeH0 (S.edgeSource j) ∧
    (∀ q ∈ S.edgeSource j, ∃ w : TangentSpace (𝓡 3) q,
      S.completion.metric.inner q w w = S.rho j.1 ^ 2 ∧
      99 / 100 < mvfderiv (𝓡 3) (S.edgeEta j.1) q w) ∧
    ∃ Q : Set (W.pieceInterior ⊤), IsCompact Q ∧ Q ⊆ S.edgeSource j ∧
      (letI := inducedMetricSpace S.completion.metric
       {q | dist q j.1 < 100 * Δ * S.rho j.1 ∧ |S.edgeEta j.1 q| < 21 / 5 * Δ ∧
        S.edgeHeightRaw q < 21 / 5 * Δ} ⊆ interior Q) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  let _ : ProperSpace (W.pieceInterior ⊤) := S.isProper_interior
  have h := S.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.toLocalChartFamilyWithEdgeFamilyOn.edgeB_buffer hΔ hμ hτ hlam hσc hb
    (S.mem_edgeB_centres j)
  have he : S.edgeSource j = {p | p ∈ ball j.1 (100 * Δ * S.rho j.1) ∧
      |S.family.edgeB.coord j.1 p| < 5 * Δ ∧
      S.family.edgeB.smoothing p / S.rho p.val < 5 * Δ} := by
    ext q
    simp only [edgeSource, mem_ofPred_eq, mem_ball, S.edgeEta_eq_coord j q]
    rfl
  have hη := S.edgeEta_fun_eq j
  obtain ⟨h8, hηs, hHs, hdη, Q, hQ, hQY, hQi⟩ := h
  refine ⟨?_, ?_, ?_, ?_, Q, hQ, ?_, ?_⟩
  · rw [he]; exact h8
  · rw [he, hη]; exact hηs
  · rw [he]; exact hHs
  · intro q hq
    rw [he] at hq
    obtain ⟨w, hw, hlt⟩ := hdη q hq
    exact ⟨w, hw, by rw [hη]; exact hlt⟩
  · rw [he]; exact hQY
  · intro q hq
    refine hQi ⟨mem_ball.mpr hq.1, ?_, hq.2.2⟩
    rw [← S.edgeEta_eq_coord j q]
    exact hq.2.1

theorem edge_zeroDisk (hΔ : 0 < Δ) (j : S.EdgeIdx) :
    ∃ φ : ClosedCell 2 → W.pieceInterior ⊤, IsSmoothEmbedding (𝓡∂ 2) (𝓡 3) ∞ φ ∧
      range φ = (letI := inducedMetricSpace S.completion.metric
        {q | dist q j.1 < 100 * Δ * S.rho j.1 ∧ S.edgeEta j.1 q = 0 ∧
          S.edgeH0 q ≤ 4 * Δ}) ∧
      range (φ ∘ cellBoundaryInclusion 2) = (letI := inducedMetricSpace S.completion.metric
        {q | dist q j.1 < 100 * Δ * S.rho j.1 ∧ S.edgeEta j.1 q = 0 ∧
          S.edgeH0 q = 4 * Δ}) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  obtain ⟨φ, hφ, hr, hb⟩ := S.family.toLocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn.edgeB_smoothDisk hΔ
    (S.mem_edgeB_centres j)
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [hr]
    ext q
    simp only [mem_ofPred_eq, mem_ball, S.edgeEta_eq_coord j q]
    rfl
  · rw [hb]
    ext q
    simp only [mem_ofPred_eq, mem_ball, S.edgeEta_eq_coord j q]
    rfl

end BoundarySupplyCore

end DifferentialGeometry.Geometry.Collapse
