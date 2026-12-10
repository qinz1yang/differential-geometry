module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSmoothBases
public import DifferentialGeometry.Analysis.Calculus.Manifold.ChainRule

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

section StageChainSmoothBasesFibres

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem StageChain.stageMap_mem_markedBase
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (st : Fin 3) {p : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    C.stageMap st p ∈ C.markedBase st := by
  fin_cases st
  · obtain ⟨j, hj, hη⟩ := hp
    exact mem_iUnion.mpr ⟨j, C.circle_mem_patch_of_domain5 j hj hη⟩
  · obtain ⟨j, hj, hη, ht⟩ := hp
    exact mem_iUnion.mpr ⟨j, C.edge_mem_patch_of_domain5 j hj hη ht⟩
  · obtain ⟨j, hj, hη⟩ := hp
    exact mem_iUnion.mpr ⟨j, C.slim_mem_patch_of_domain5 j hj hη⟩

namespace SmoothStageBasis

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}

theorem stage_map_eq_iff (A : SmoothStageBasis C) {st : Fin 3} {p p' : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st)
    (hp' : p' ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p') ↔
      C.stageMap st p = C.stageMap st p' := by
  rw [A.later.projection_eq_laterTransport_stageMap st p, A.later.projection_eq_laterTransport_stageMap st p']
  exact ⟨fun h => A.later.later_injOn st (C.stageMap_mem_markedBase st hp)
    (C.stageMap_mem_markedBase st hp') h, fun h => by rw [h]⟩

theorem fibre_domain5 (A : SmoothStageBasis C) (st : Fin 3)
    {w₀ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hw₀ : w₀ ∈ C.markedBase st) :
    {p | p ∈ gafStageDomain5 P.toLocalChartAtlas st ∧
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) = C.laterTransport st w₀} =
      {p | p ∈ gafStageDomain5 P.toLocalChartAtlas st ∧ C.stageMap st p = w₀} := by
  ext p
  refine ⟨fun ⟨hp, he⟩ => ⟨hp, ?_⟩, fun ⟨hp, hf⟩ => ⟨hp, ?_⟩⟩
  · rw [A.later.projection_eq_laterTransport_stageMap st p] at he
    exact A.later.later_injOn st (C.stageMap_mem_markedBase st hp) hw₀ he
  · rw [A.later.projection_eq_laterTransport_stageMap st p, hf]

end SmoothStageBasis

end StageChainSmoothBasesFibres

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem ker_mfderiv_of_patch {E H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H' M] {H E' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (Z : Set H) (u : H →L[ℝ] E') (vm : H →L[ℝ] ℝ)
    (R ℓ : ℝ) (Θ : H → H) (φ : E' → H) {f : M → H} {p : M} (hfc : Continuous f)
    (hfd : MDifferentiableAt I 𝓘(ℝ, H) f p) (hΘ : DifferentiableAt ℝ Θ (f p))
    (hret : ∀ w, u (Θ w) = u w) (hφ : ContDiffOn ℝ ∞ φ (ball (0 : E') (11 / 2 * ℓ)))
    (hinv : InvOn φ (R⁻¹ • u) (markedPatch Z u vm R ℓ) (ball (0 : E') (11 / 2 * ℓ)))
    (hmaps : MapsTo (R⁻¹ • u) (markedPatch Z u vm R ℓ) (ball (0 : E') (11 / 2 * ℓ)))
    (hp : f p ∈ markedPatch Z u vm R ℓ) (hZ : ∀ᶠ q in 𝓝 p, f q ∈ Z) :
    LinearMap.ker (mfderiv I 𝓘(ℝ, H) (Θ ∘ f) p).toLinearMap =
      LinearMap.ker (mfderiv I 𝓘(ℝ, H) f p).toLinearMap := by
  let κ : H →L[ℝ] E' := R⁻¹ • u
  have hκ : ∀ w, κ (Θ w) = κ w := fun w =>
    congrArg (fun z : E' => R⁻¹ • z) (hret w)
  have hb : κ (Θ (f p)) ∈ ball (0 : E') (11 / 2 * ℓ) :=
    (hκ (f p)).symm ▸ hmaps hp
  have hφd : DifferentiableAt ℝ φ (κ (Θ (f p))) :=
    (hφ.contDiffAt (isOpen_ball.mem_nhds hb)).differentiableAt (by decide)
  have hmark : ∀ᶠ q in 𝓝 p, f q ∈ markedCondition u vm R ℓ :=
    hfc.continuousAt.eventually_mem ((isOpen_markedCondition u vm R ℓ).mem_nhds hp.2)
  exact DifferentialGeometry.Analysis.ker_mfderiv_comp_eq_of_left_inverse hfd hΘ
    (hφd.comp _ κ.differentiableAt)
    ((hZ.and hmark).mono fun q hq =>
      (congrArg φ (hκ (f q))).trans (hinv.1 ⟨hq.1, hq.2⟩))

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem eq_comp (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) (st : Fin 3) :
    (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p)) =
      C.laterTransport st ∘ C.stageMap st :=
  funext (C.factor st)

theorem eventually_mem_zeroSet (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (st : Fin 3) {p : X} (hp : p ∈ gafStagePlateau P.toLocalChartAtlas st) :
    ∀ᶠ q in 𝓝 p, C.stageMap st q ∈ (C.slot st).zeroSet :=
  Filter.eventually_of_mem ((isOpen_gafStagePlateau P.toLocalChartAtlas st).mem_nhds hp)
    fun _ hq => C.plat_mem_zeroSet hq

theorem domain5_subset_carrier (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (st : Fin 3) :
    gafStageDomain5 P.toLocalChartAtlas st ⊆ C.carrier st := fun _ hp =>
  ⟨gafStageDomain5_subset_plateau P.toLocalChartAtlas (zero_le_one.trans C.std.2.1) st hp,
    C.stageMap_mem_markedBase st hp⟩

end StageChain

namespace StageBases

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw} {R : RoughStratumCharts P Ξ S eg cw}

theorem ker_circle (B : StageBases C)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) {p : X}
    (hp : p ∈ gafStagePlateau P.toLocalChartAtlas 0)
    (hpj : C.stageMap 0 p ∈ C.circlePatch j) :
    LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (fun q =>
        (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E q)) p).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
        (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (C.stageMap 0) p).toLinearMap := by
  rw [C.eq_comp 0]
  exact ker_mfderiv_of_patch (C.slot 0).zeroSet (gafCircleVector P.toLocalChartAtlas j)
    (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 (C.laterTransport 0) (B.circle.chart j)
    (C.stageMap_contMDiff 0).continuous
    ((C.stageMap_contMDiff 0).mdifferentiableAt (by simp))
    ((C.contDiffAt_theta 0 p).differentiableAt (by simp))
    (fun w => (C.theta_retains_circle j w).1) (B.circle.spec.patch j).2.1
    (B.circle.spec.patch j).2.2.1 (B.circle.spec.patch j).1.mapsTo hpj
    (C.eventually_mem_zeroSet 0 hp)

theorem ker_edge (B : StageBases C) (j : P.edge.finite_centres.toFinset) {p : X}
    (hp : p ∈ gafStagePlateau P.toLocalChartAtlas 1)
    (hpj : C.stageMap 1 p ∈ C.edgePatch j) :
    LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (fun q =>
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.E q)) p).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
        (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (C.stageMap 1) p).toLinearMap := by
  rw [C.eq_comp 1]
  exact ker_mfderiv_of_patch (C.slot 1).zeroSet
    (axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
    (gafEdgeMarker P.toLocalChartFamily P.zero j) (ρ j.1) Δ (C.laterTransport 1) (B.edge.chart j)
    (C.stageMap_contMDiff 1).continuous
    ((C.stageMap_contMDiff 1).mdifferentiableAt (by simp))
    ((C.contDiffAt_theta 1 p).differentiableAt (by simp))
    (fun w => (C.theta_retains_edgeAxis j w).1) (B.edge.spec.patch j).2.1
    (B.edge.spec.patch j).2.2.1 (B.edge.spec.patch j).1.mapsTo hpj
    (C.eventually_mem_zeroSet 1 hp)

theorem ker_slim (B : StageBases C) (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ gafStagePlateau P.toLocalChartAtlas 2)
    (hpj : C.stageMap 2 p ∈ C.slimPatch j) :
    LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (fun q =>
        (gafStageQ P.toLocalChartFamily P.zero 2).starProjection (C.E q)) p).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
        (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (C.stageMap 2) p).toLinearMap := by
  rw [C.eq_comp 2]
  exact ker_mfderiv_of_patch (C.slot 2).zeroSet
    (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) (C.laterTransport 2) (B.slim.chart j)
    (C.stageMap_contMDiff 2).continuous
    ((C.stageMap_contMDiff 2).mdifferentiableAt (by simp))
    ((C.contDiffAt_theta 2 p).differentiableAt (by simp))
    (fun w => by rw [C.theta_two_eq_id]; rfl) (B.slim.spec.patch j).2.1
    (B.slim.spec.patch j).2.2.1 (B.slim.spec.patch j).1.mapsTo hpj
    (C.eventually_mem_zeroSet 2 hp)

theorem ker_eq (B : StageBases C) (st : Fin 3) {p : X}
    (hp : p ∈ C.carrier st) :
    LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (fun q =>
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E q)) p).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
        (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (C.stageMap st) p).toLinearMap := by
  rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) st with rfl | rfl | rfl
  · have hm : C.stageMap 0 p ∈ ⋃ j, C.circlePatch j := hp.2
    exact (mem_iUnion.mp hm).elim fun j hj => B.ker_circle j hp.1 hj
  · have hm : C.stageMap 1 p ∈ ⋃ j, C.edgePatch j := hp.2
    exact (mem_iUnion.mp hm).elim fun j hj => B.ker_edge j hp.1 hj
  · have hm : C.stageMap 2 p ∈ ⋃ j, C.slimPatch j := hp.2
    exact (mem_iUnion.mp hm).elim fun j hj => B.ker_slim j hp.1 hj

theorem projection_mfderiv_eq_zero_iff (B : StageBases C) {st : Fin 3} {p : X}
    (hp : p ∈ C.carrier st) {v : TangentSpace 𝓘(ℝ, E3) p} :
    mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (fun q => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E q)) p v = 0 ↔
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
        (C.stageMap st) p v = 0 := by
  have h := congrArg (fun K => v ∈ K) (B.ker_eq st hp)
  simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, eq_iff_iff] using h

theorem ker_eq_domain5 (B : StageBases C) (st : Fin 3) {p : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartAtlas st) :
    LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (fun q =>
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E q)) p).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
        (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (C.stageMap st) p).toLinearMap :=
  B.ker_eq st (C.domain5_subset_carrier st hp)

end StageBases

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem ker_eq (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (st : Fin 3) {p : X} (hp : p ∈ C.carrier st) :
    LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (fun q =>
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E q)) p).toLinearMap =
      LinearMap.ker (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace
        (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (C.stageMap st) p).toLinearMap :=
  (C.bases R).ker_eq st hp

end StageChain

end DifferentialGeometry.Geometry.Collapse
