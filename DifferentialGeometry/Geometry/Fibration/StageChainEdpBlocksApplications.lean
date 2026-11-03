module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Fibration.StageChainEdpBlocks

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

local instance instMetricN_EDPEa
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedN_EDPEa
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricC_EDPEa
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem height_edge_coord_smooth_and_close
    (L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz)
    (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw) {j : X} (hj : j ∈ L.edge.centres) :
    let jF : L.edge.finite_centres.toFinset := ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
    let η := L.edge.coord j
    let t : X → ℝ := fun z => L.edge.smoothing z / ρ z
    let A : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (C.E z))
    let Tq : X → ℝ := fun z => A z / C.scale z
    let gq : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafEdgeVector L.toLocalChartFamily L.zero jF (C.E z)) / ρ j
    let Y : Set X := {p | p ∈ ball j (100 * Δ * ρ j) ∧ |η p| < 5 * Δ ∧ t p < 5 * Δ}
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ A Y ∧ ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ Tq Y ∧
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ gq Y ∧ (∀ p, 0 < C.scale p) ∧
    (∀ p ∈ Y, |gq p - η p| < 5 / 4 * c 2) ∧
    (∀ p ∈ Y, 3 / 10 * Δ ≤ t p → |A p - L.edge.smoothing p| < c 2 * ρ p) ∧
    ∃ Hd : ℝ, Hd < c 2 ∧
      (∀ p ∈ Y, ∀ W : TangentSpace 𝓘(ℝ, E3) p,
        |mvfderiv 𝓘(ℝ, E3) gq p W - mvfderiv 𝓘(ℝ, E3) η p W| ≤
          Hd * Real.sqrt ((ρ j)⁻¹ ^ 2 * g.inner p W W)) ∧
      ∀ p ∈ Y, 3 / 10 * Δ < t p → ∀ W : TangentSpace 𝓘(ℝ, E3) p,
        |mvfderiv 𝓘(ℝ, E3) A p W - mvfderiv 𝓘(ℝ, E3) L.edge.smoothing p W| ≤
          Hd * Real.sqrt (g.inner p W W) := by
  intro jF η t A Tq gq Y
  obtain ⟨-, hΔ, -⟩ := C.std
  have hΔ0 : 0 < Δ := by linarith
  obtain ⟨hA, -, hs, hT, hg⟩ := C.contMDiff_height_scale_and_normalized_coordinates
  obtain ⟨Hd, hHd, -, -, hband, hedge⟩ := C.derivative
  refine ⟨hA.contMDiffOn, hT.contMDiffOn, (hg jF).contMDiffOn, hs, fun p hp => ?_,
    fun p hp ht => ?_, Hd, hHd, fun p hp W => ?_, fun p hp ht W => ?_⟩
  · exact ((C.edgeAxis_value jF p).2 hp.1 (by linarith [hp.2.1]) (by linarith [hp.2.2])).2
  · have hz := edgeMarker_eq_one L.toLocalChartAtlas hΔ0 hj hp.1 (by linarith [hp.2.1])
      ht (by linarith [hp.2.2])
    have h := (C.heightAxis_value p).1
    rw [hz, one_mul] at h
    exact h
  · exact hedge jF p hp.1 (by linarith [hp.2.1]) (by linarith [hp.2.2]) W
  · exact hband jF p hp.1 (by linarith [hp.2.1]) ht (by linarith [hp.2.2]) W

theorem clauses
    (L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz)
    (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 100000) {j : X}
    (hj : j ∈ L.edge.centres) :
    let jF : L.edge.finite_centres.toFinset := ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩
    let η := L.edge.coord j
    let t : X → ℝ := fun z => L.edge.smoothing z / ρ z
    let A : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector L.toLocalChartFamily L.zero (C.E z))
    let Tq : X → ℝ := fun z => A z / C.scale z
    let gq : X → ℝ := fun z => EuclideanSpace.proj (0 : Fin 2)
      (gafEdgeVector L.toLocalChartFamily L.zero jF (C.E z)) / ρ j
    (∀ p ∈ ball j (100 * Δ * ρ j), |η p| ≤ 7 / 2 * Δ → t p ≤ 7 / 2 * Δ →
      |gq p| < 4 * Δ ∧ Tq p < 4 * Δ) ∧
    (∀ p, t p < 3 / 10 * Δ → Tq p < 31 / 100 * Δ) ∧
    {p | t p ≤ 7 / 20 * Δ} ∪ {p | 0 < C.scale p ∧ Tq p ≤ 4 * Δ} = {p | Tq p ≤ 4 * Δ} := by
  intro jF η t A Tq gq
  obtain ⟨-, hΔ, -⟩ := C.std
  obtain ⟨h35, h03, hV⟩ := C.low_branch hc
  refine ⟨fun p hp hη ht => ⟨?_, h35 p ht⟩, h03, hV⟩
  have h := ((C.edgeAxis_value jF p).2 hp (by linarith) (by linarith)).2
  have h1 := abs_sub_abs_le_abs_sub (gq p) (η p)
  have h2 : |gq p| - |η p| ≤ |gq p - η p| := h1
  have h3 : 5 / 4 * c 2 < 1 / 2 * Δ := by linarith
  change |gq p| < 4 * Δ
  linarith

theorem normalized_edge_coord_close {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (L : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM)
    (C : StageChain L.toLocalChartAtlas Kj Ξ Γ S eg c cw) {j : X} (hj : j ∈ L.edge.centres)
    {p : X} (hp : p ∈ ball j (100 * Δ * ρ j)) (hη : |L.edge.coord j p| < 5 * Δ)
    (ht : L.edge.smoothing p / ρ p < 5 * Δ) :
    |EuclideanSpace.proj (0 : Fin 2) (gafEdgeVector L.toLocalChartFamily L.zero
        ⟨j, (Set.Finite.mem_toFinset _).mpr hj⟩ (C.E p)) / ρ j - L.edge.coord j p| <
      5 / 4 * c 2 := by
  have h := height_edge_coord_smooth_and_close L.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections C hj
  exact h.2.2.2.2.1 p ⟨hp, hη, ht⟩

theorem StageChain.eq_original_of_empty
    {P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V}
    (C : StageChain P Kj Ξ Γ S eg c cw) (h0 : P.circle.centres = ∅) (h1 : P.edge.centres = ∅)
    (h2 : P.slim.centres = ∅) :
    C.E = cgpGlobalMap P.toLocalChartFamily P.zero ∧ C.scale = ρ ∧
    (∀ p, EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) =
      cgpEdgeMarker P.toLocalChartFamily p * P.edge.smoothing p) ∧
    ∀ p, EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) /
      C.scale p = cgpEdgeMarker P.toLocalChartFamily p * (P.edge.smoothing p / ρ p) := by
  obtain ⟨k0, k1, k2⟩ := C.empty_family_stage_id
  have hE : C.E = cgpGlobalMap P.toLocalChartFamily P.zero := by
    funext p
    simp only [StageChain.E, StageChain.g₂, StageChain.g₁, Function.comp_apply, k0 h0, k1 h1,
      k2 h2, id]
  have hs : C.scale = ρ := by
    funext p
    simp only [StageChain.scale, hE]
    exact gafScaleMarker_globalMap P.toLocalChartFamily P.zero p
  have hA : ∀ p, EuclideanSpace.proj (0 : Fin 2)
      (gafHeightVector P.toLocalChartFamily P.zero (C.E p)) =
      cgpEdgeMarker P.toLocalChartFamily p * P.edge.smoothing p := fun p => by
    rw [hE]
    exact globalMap_heightAxis P p
  refine ⟨hE, hs, hA, fun p => ?_⟩
  rw [hA p, hs, mul_div_assoc]

end DifferentialGeometry.Geometry.Collapse
