module

public import DifferentialGeometry.Geometry.Fibration.MarkerKernelLocality
public import DifferentialGeometry.Geometry.Fibration.BlockLocality

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem blockRestrict_singleton_eq_zero {κ : Type*} [Finite κ] [DecidableEq κ] (t : κ)
    (w : BlockSpace (fun _ : κ => ℝ²)) (hw : w t = 0) :
    blockRestrict {t} w = 0 := by
  have := Fintype.ofFinite κ
  refine PiLp.ext fun s => ?_
  rw [blockRestrict_apply]
  split_ifs with hs
  · rw [Finset.mem_singleton.mp hs, hw]
    rfl
  · rfl

namespace StageChainWithPlanes

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X]
  [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

open Classical in
theorem blockRestrict_marker_starProjection_eq_zero (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (st : Fin 3)
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st)
      (gafCloud P.toLocalChartFamily P.zero st) (gafCloudEnlarged P.toLocalChartFamily P.zero st)
      (fun x => S st * ρ (C.toChain.sel st x)) (C.toChain.plane st))
    (hO : C.toChain.slot st = .active O) {p : X}
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hpx : cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) p =
      x) (hx : x ∈ gafCloud P.toLocalChartFamily P.zero st)
    (i : RetainedMarkerIndex P.toLocalChartFamily)
    (hi : ρ (cgpMarkerCentre P.toLocalChartFamily i) < ρ p / 16) :
    ∀ z ∈ ball x (S st * ρ (C.toChain.sel st x)),
      blockRestrict {cgpMarkerTag P.toLocalChartFamily P.zero i}
        ((gafStageQ P.toLocalChartFamily P.zero st).starProjection ((C.toChain.slot st).map z)) =
        0 := by
  have hZL : ∀ u ∈ O.I, (closedBall u (80 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st u))) ∩
      ball x (8 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st x)))).Nonempty →
      blockRestrict {cgpMarkerTag P.toLocalChartFamily P.zero i} u = 0 ∧
        C.toChain.plane st u ≤ LinearMap.ker
          ((blockRestrict (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
            {cgpMarkerTag P.toLocalChartFamily P.zero i} :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ]
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :
            BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ]
              BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) := by
    intro u hu hmeet
    have h := C.whole_block_locality st hpx hx (O.I_subset hu) hmeet i hi
    refine ⟨blockRestrict_singleton_eq_zero _ u h.1, fun w hw => ?_⟩
    exact blockRestrict_singleton_eq_zero _ w (h.2 w hw)
  exact (marker_locality C.toChain st O hO {cgpMarkerTag P.toLocalChartFamily P.zero i} hx
    hZL).2.2.1

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
