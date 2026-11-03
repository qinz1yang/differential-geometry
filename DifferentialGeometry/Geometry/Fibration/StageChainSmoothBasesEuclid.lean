module

public import DifferentialGeometry.Geometry.Fibration.StageChainSmoothBases

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.Manifold

variable {H E E' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {ι : Type*}

theorem linearChart_iso (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H) (O : ι → Set H)
    (r : ℝ) (e : E ≃ₗᵢ[ℝ] E') (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y) :
    (∀ i, ContDiffOn ℝ ∞ (φ i ∘ e.symm) (ball 0 r)) ∧
      (∀ i, ∀ b ∈ ball (0 : E') r, (φ i ∘ e.symm) b ∈ W ∩ O i ∧
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp (κ i)) ((φ i ∘ e.symm) b) = b) ∧
      (∀ i, ∀ y ∈ W ∩ O i,
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp (κ i)) y ∈ ball (0 : E') r ∧
        (φ i ∘ e.symm) ((e.toContinuousLinearEquiv.toContinuousLinearMap.comp (κ i)) y) = y) := by
  have hb : ∀ b : E', b ∈ ball (0 : E') r → e.symm b ∈ ball (0 : E) r := fun b hb => by
    rw [mem_ball_zero_iff] at hb ⊢
    rwa [LinearIsometryEquiv.norm_map]
  refine ⟨fun i => (hφs i).comp e.symm.contDiff.contDiffOn fun b h => hb b h, fun i b hb' => ?_,
    fun i y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hφ i (e.symm b) (hb b hb')
    refine ⟨h1, ?_⟩
    change e (κ i (φ i (e.symm b))) = b
    rw [h2, LinearIsometryEquiv.apply_symm_apply]
  · obtain ⟨h1, h2⟩ := hκ i y hy
    refine ⟨?_, ?_⟩
    · change e (κ i y) ∈ ball (0 : E') r
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, ← mem_ball_zero_iff]
      exact h1
    · change φ i (e.symm (e (κ i y))) = y
      rw [LinearIsometryEquiv.symm_apply_apply, h2]

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

def oneDimIso : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace SmoothStageBasis

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}

@[reducible]
def edgeChartedSpace1 (A : SmoothStageBasis C) :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (C.finalBase 1) :=
  continuousLinearChartedSpace (C.finalBase 1) _ _ _ (11 / 2 * Δ)
    (fun _ => isOpen_markedCondition _ _ _ _)
    (linearChart_iso (C.finalBase 1)
      (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (fun j => C.laterTransport 1 ∘ A.edgeChart j)
      (fun j => markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) (Δ)) (11 / 2 * Δ) oneDimIso
      A.charts.edge_smooth A.charts.edge_param A.charts.edge_coord).1
    (linearChart_iso (C.finalBase 1)
      (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (fun j => C.laterTransport 1 ∘ A.edgeChart j)
      (fun j => markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) (Δ)) (11 / 2 * Δ) oneDimIso
      A.charts.edge_smooth A.charts.edge_param A.charts.edge_coord).2.1
    (linearChart_iso (C.finalBase 1)
      (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (fun j => C.laterTransport 1 ∘ A.edgeChart j)
      (fun j => markedCondition
        (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) (Δ)) (11 / 2 * Δ) oneDimIso
      A.charts.edge_smooth A.charts.edge_param A.charts.edge_coord).2.2
    A.charts.edge_cover

@[reducible]
def slimChartedSpace1 (A : SmoothStageBasis C) :
    ChartedSpace (EuclideanSpace ℝ (Fin 1)) (C.finalBase 2) :=
  continuousLinearChartedSpace (C.finalBase 2) _ _ _ (11 / 2 * (10 ^ 5 * Δ))
    (fun _ => isOpen_markedCondition _ _ _ _)
    (linearChart_iso (C.finalBase 2)
      (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (fun j => C.laterTransport 2 ∘ A.slimChart j)
      (fun j => markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ))
      (11 / 2 * (10 ^ 5 * Δ)) oneDimIso
      A.charts.slim_smooth A.charts.slim_param A.charts.slim_coord).1
    (linearChart_iso (C.finalBase 2)
      (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (fun j => C.laterTransport 2 ∘ A.slimChart j)
      (fun j => markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ))
      (11 / 2 * (10 ^ 5 * Δ)) oneDimIso
      A.charts.slim_smooth A.charts.slim_param A.charts.slim_coord).2.1
    (linearChart_iso (C.finalBase 2)
      (fun j => (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (fun j => C.laterTransport 2 ∘ A.slimChart j)
      (fun j => markedCondition
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ))
      (11 / 2 * (10 ^ 5 * Δ)) oneDimIso
      A.charts.slim_smooth A.charts.slim_param A.charts.slim_coord).2.2
    A.charts.slim_cover

theorem edge_isManifold1 (A : SmoothStageBasis C) :
    let _ := A.edgeChartedSpace1
    IsManifold (𝓡 1) ∞ (C.finalBase 1) ∧
      ContMDiff (𝓡 1) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        (Subtype.val : C.finalBase 1 → _) ∧
      ∀ y, Injective (mfderiv (𝓡 1)
        𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (Subtype.val : C.finalBase 1 → _) y) :=
  by
    let κ := fun j : P.edge.finite_centres.toFinset =>
      (ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)
    let φ := fun j : P.edge.finite_centres.toFinset => C.laterTransport 1 ∘ A.edgeChart j
    let O := fun j : P.edge.finite_centres.toFinset => markedCondition
      (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
      (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) (Δ)
    have ht := linearChart_iso (C.finalBase 1) κ φ O (11 / 2 * Δ) oneDimIso
      A.charts.edge_smooth A.charts.edge_param A.charts.edge_coord
    let κ' := fun j => oneDimIso.toContinuousLinearEquiv.toContinuousLinearMap.comp (κ j)
    let φ' := fun j => φ j ∘ oneDimIso.symm
    exact ⟨continuousLinearIsManifold (C.finalBase 1) κ' φ' O (11 / 2 * Δ)
        (fun _ => isOpen_markedCondition _ _ _ _) ht.1 ht.2.1 ht.2.2 A.charts.edge_cover,
      contMDiff_subtypeVal_of_continuousLinearChart (C.finalBase 1) κ' φ' O (11 / 2 * Δ)
        (fun _ => isOpen_markedCondition _ _ _ _) ht.1 ht.2.1 ht.2.2 A.charts.edge_cover,
      mfderiv_subtypeVal_injective_of_continuousLinearChart (C.finalBase 1) κ' φ' O (11 / 2 * Δ)
        (fun _ => isOpen_markedCondition _ _ _ _) ht.1 ht.2.1 ht.2.2 A.charts.edge_cover⟩

theorem slim_isManifold1 (A : SmoothStageBasis C) :
    let _ := A.slimChartedSpace1
    IsManifold (𝓡 1) ∞ (C.finalBase 2) ∧
      ContMDiff (𝓡 1) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
        (Subtype.val : C.finalBase 2 → _) ∧
      ∀ y, Injective (mfderiv (𝓡 1)
        𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (Subtype.val : C.finalBase 2 → _) y) :=
  by
    let κ := fun j : P.slim.finite_centres.toFinset =>
      (ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)
    let φ := fun j : P.slim.finite_centres.toFinset => C.laterTransport 2 ∘ A.slimChart j
    let O := fun j : P.slim.finite_centres.toFinset => markedCondition
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)
    have ht := linearChart_iso (C.finalBase 2) κ φ O (11 / 2 * (10 ^ 5 * Δ)) oneDimIso
      A.charts.slim_smooth A.charts.slim_param A.charts.slim_coord
    let κ' := fun j => oneDimIso.toContinuousLinearEquiv.toContinuousLinearMap.comp (κ j)
    let φ' := fun j => φ j ∘ oneDimIso.symm
    exact ⟨continuousLinearIsManifold (C.finalBase 2) κ' φ' O (11 / 2 * (10 ^ 5 * Δ))
        (fun _ => isOpen_markedCondition _ _ _ _) ht.1 ht.2.1 ht.2.2 A.charts.slim_cover,
      contMDiff_subtypeVal_of_continuousLinearChart (C.finalBase 2) κ' φ' O (11 / 2 * (10 ^ 5 * Δ))
        (fun _ => isOpen_markedCondition _ _ _ _) ht.1 ht.2.1 ht.2.2 A.charts.slim_cover,
      mfderiv_subtypeVal_injective_of_continuousLinearChart (C.finalBase 2) κ' φ' O (11 / 2 * (10 ^ 5 * Δ))
        (fun _ => isOpen_markedCondition _ _ _ _) ht.1 ht.2.1 ht.2.2 A.charts.slim_cover⟩

end SmoothStageBasis

end DifferentialGeometry.Geometry.Collapse
