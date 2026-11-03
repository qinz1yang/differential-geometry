module

public import DifferentialGeometry.Geometry.Fibration.StageChainESmallBlock
public import DifferentialGeometry.Geometry.Fibration.StageChainPatches
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity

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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem vector (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) {st : Fin 3}
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st) (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.toChain.sel st x))
      (C.toChain.plane st))
    {a : RetainedMarkerIndex P.toLocalChartFamily}
    (ha : cgpMarkerTag P.toLocalChartFamily P.zero a ∈ gafStageTags P.toLocalChartFamily P.zero st)
    {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hy : y ∈ O.I)
    (hry : ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel st y) / 16)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hw : w ∈ O.zeroSet)
    (hwy : w ∈ ball y (20 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st y)))) :
    blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a) w = 0 := by
  have h : w (cgpMarkerTag P.toLocalChartFamily P.zero a) = 0 :=
    C.smallBlock_eq_zero O ha hy hry hw hwy
  rw [blockVectorCLM_apply, h]
  rfl

theorem marker_of_block (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw) {st : Fin 3}
    (O : CloudManifold (gafStageDim st) Kj (Ξ st) (cw st) (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => S st * ρ (C.toChain.sel st x))
      (C.toChain.plane st))
    {a : RetainedMarkerIndex P.toLocalChartFamily}
    (ha : cgpMarkerTag P.toLocalChartFamily P.zero a ∈ gafStageTags P.toLocalChartFamily P.zero st)
    {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hy : y ∈ O.I)
    (hry : ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ (C.toChain.sel st y) / 16)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)} (hw : w ∈ O.zeroSet)
    (hwy : w ∈ ball y (20 * (Ξ st)⁻¹ * (S st * ρ (C.toChain.sel st y)))) :
    blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (cgpMarkerTag P.toLocalChartFamily P.zero a) w = 0 := by
  have h : w (cgpMarkerTag P.toLocalChartFamily P.zero a) = 0 :=
    C.smallBlock_eq_zero O ha hy hry hw hwy
  rw [blockMarkerCLM_apply, h]
  rfl

theorem blockProj_ne_zero_of_marker_pos {t : GlobalBlockIndex P.toLocalChartFamily P.zero}
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hv : 0 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) t w) :
    blockProjCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) t w ≠ 0 := by
  intro h
  have h' : w t = 0 := h
  rw [blockMarkerCLM_apply, h'] at hv
  exact lt_irrefl _ hv

theorem slimPatch_selected_scale (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.toChain.slimPatch j) :
    ∃ y ∈ gafCloud P.toLocalChartFamily P.zero 2,
      w ∈ ball y (20 * (Ξ 2)⁻¹ * (S 2 * ρ (C.toChain.sel 2 y))) ∧
      ρ (C.toChain.sel 2 y) ≤ 16 * ρ j.1 := by
  have hρj := hρ j.1
  have hpatch := C.slim_block j hw.1
  obtain ⟨y, hy, hwy, himp⟩ := hpatch
  have h : 9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j))) w := hw.2.1
  exact ⟨y, hy, hwy, himp (blockProj_ne_zero_of_marker_pos
    (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 9 / 10) hρj) h))⟩

theorem circlePatch_selected_scale (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.toChain.circlePatch j) :
    ∃ y ∈ gafCloud P.toLocalChartFamily P.zero 0,
      w ∈ ball y (20 * (Ξ 0)⁻¹ * (S 0 * ρ (C.toChain.sel 0 y))) ∧
      ρ (C.toChain.sel 0 y) ≤ 16 * ρ j.1 := by
  have hρj := hρ j.1
  have hpatch := C.circle_block j hw.1
  obtain ⟨y, hy, hwy, himp⟩ := hpatch
  have h : 9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (cgpMarkerTag P.toLocalChartFamily P.zero (.inl j)) w := hw.2.1
  exact ⟨y, hy, hwy, himp (blockProj_ne_zero_of_marker_pos
    (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 9 / 10) hρj) h))⟩

theorem edgePatch_selected_scale (C : StageChainWithPlanes P Kj Ξ Γ S eg c cw)
    (j : P.toLocalChartFamily.edge.finite_centres.toFinset)
    {w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.toChain.edgePatch j) :
    ∃ y ∈ gafCloud P.toLocalChartFamily P.zero 1,
      w ∈ ball y (20 * (Ξ 1)⁻¹ * (S 1 * ρ (C.toChain.sel 1 y))) ∧
      ρ (C.toChain.sel 1 y) ≤ 16 * ρ j.1 := by
  have hρj := hρ j.1
  have hpatch := C.edge_block j hw.1
  obtain ⟨y, hy, hwy, himp⟩ := hpatch
  have h : 9 / 10 * ρ j.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inr j))) w := hw.2.1
  exact ⟨y, hy, hwy, himp (blockProj_ne_zero_of_marker_pos
    (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 9 / 10) hρj) h))⟩

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
