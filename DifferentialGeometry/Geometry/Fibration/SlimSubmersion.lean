module

public import DifferentialGeometry.Topology.Ehresmann.SurfaceIntervalProduct
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimZeroFaces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithAdjustmentBound

section Submersion

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {cadj : ℝ}

def slimRegion (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (i : P.slim.finite_centres.toFinset) :
    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
  markedCondition (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero i))
      (gafSlimMarker P.toLocalChartFamily P.zero i) (ρ i.1) (10 ^ 5 * Δ) ∩
    ({w | 9 / 10 * ρ i.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (.inr (.inl i)) w ∧
      ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i)) w‖ <
        4 * (10 ^ 5 * Δ) * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (.inr (.inl i)) w} ∪ (range C.slimMap)ᶜ)

theorem isOpen_slimRegion (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj)
    (i : P.slim.finite_centres.toFinset) : IsOpen (C.slimRegion i) := by
  refine (isOpen_markedCondition _ _ _ _).inter (IsOpen.union ?_ ?_)
  · rw [ofPred_and]
    exact (isOpen_lt continuous_const
      (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) _).continuous).inter
      (isOpen_lt (continuous_norm.comp
        (blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) _).continuous)
        (continuous_const.mul
          (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) _).continuous))
  · exact (isCompact_range C.continuous_slimMap).isClosed.isOpen_compl

private theorem contMDiff_comp_endomorphism_EFE {Y F : Type}
    [TopologicalSpace Y] [ChartedSpace E3 Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F →L[ℝ] F) {f : Y → F} (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, F) ∞ f) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, F) ∞ (L ∘ f) :=
  L.contMDiff.comp hf

theorem contMDiff_slimMap (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      C.slimMap := by
  exact contMDiff_comp_endomorphism_EFE
    (gafStageQ P.toLocalChartFamily P.zero 2).starProjection C.toChain.stage_smooth.2.2

def slimSubmersion (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    ProperSmoothSurfaceSubmersion 𝓘(ℝ, E3) X P.slim.finite_centres.toFinset
      C.slimBs where
  toFun := C.slimMap
  smooth := C.contMDiff_slimMap
  isOpen_source := C.isOpen_slimSource
  proper Kc hKc _ := (C.toChain.proper 2 C.slimBs).2 Kc hKc
  atlas := C.slimAtlas
  region := C.slimRegion
  isOpen_region := C.isOpen_slimRegion
  region_cover := by
    intro w hw
    by_cases hwr : w ∈ range C.slimMap
    · obtain ⟨p, rfl⟩ := hwr
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw.2
      obtain ⟨hY, -⟩ := C.toChain.slim_submersion C.c_two_lt i p hi.1 hi.2
      exact mem_iUnion.mpr ⟨i, (C.slim_param_coord i hY).1.2, Or.inl hi⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (C.toChain.finalBase_slim_cover hw.1)
      exact mem_iUnion.mpr ⟨j, hj, Or.inr hwr⟩
  region_piece := by
    intro i w hw
    obtain ⟨hb, hψ⟩ := (C.slimParam_spec i).2.2 w ⟨hw.2.1, hw.1.1⟩
    refine ⟨_, ⟨hb, ?_⟩, hψ⟩
    change C.slimParam i _ ∈ slimRatio P.toLocalChartAtlas
    rw [hψ]
    exact hw.2.2
  submersion := by
    intro i p hp
    have hratio : 9 / 10 * ρ i.1 <
          blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
            (C.slimMap p) ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inr (.inl i))
            (C.slimMap p)‖ <
          4 * (10 ^ 5 * Δ) *
            blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
              (.inr (.inl i)) (C.slimMap p) := by
      rcases hp.1.2 with h | h
      · exact h
      · exact absurd (mem_range_self p) h
    obtain ⟨-, hsurj⟩ :=
      C.toChain.slim_submersion C.c_two_lt i p hratio.1 hratio.2
    have hfun : (fun y => C.slimAtlas.coord i (C.slimMap y)) =
        C.toChain.slimChartCoord i :=
      funext fun q => StageChainWithPlanes.slim_retained_coord_eq (P := P) i _
    change Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (fun y => C.slimAtlas.coord i (C.slimMap y)) p)
    rw [hfun]
    exact hsurj

theorem slimSubmersion_toFun (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    C.slimSubmersion.toFun = C.slimMap :=
  rfl

theorem slimSubmersion_atlas (C : StageChainWithAdjustmentBound P Kj Ξ Γ S eg c cw cadj) :
    C.slimSubmersion.atlas = C.slimAtlas :=
  rfl

end Submersion

section Final

end Final

end StageChainWithAdjustmentBound

section Consumer

end Consumer

end DifferentialGeometry.Geometry.Collapse
