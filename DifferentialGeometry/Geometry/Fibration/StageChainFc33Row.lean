import DifferentialGeometry.Geometry.Fibration.StageChainBasesKernel
import DifferentialGeometry.Geometry.Fibration.StageChainFc33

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

theorem kl1346_patch {H E' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (V : Set H) (u : H →L[ℝ] E') (R : ℝ)
    (φ : E' → H) (r : ℝ) (hbij : BijOn (R⁻¹ • u) V (ball (0 : E') r))
    (hφ : ContDiffOn ℝ ∞ φ (ball (0 : E') r)) (hinv : InvOn φ (R⁻¹ • u) V (ball (0 : E') r))
    (hproper : ∀ K ⊆ ball (0 : E') r, IsCompact K → IsCompact (V ∩ (R⁻¹ • u) ⁻¹' K)) :
    ((R⁻¹ • u) '' V = ball (0 : E') r ∧
      (∀ K ⊆ ball (0 : E') r, IsCompact K → IsCompact (V ∩ (R⁻¹ • u) ⁻¹' K)) ∧
      ContDiffOn ℝ ∞ φ (ball (0 : E') r) ∧ InvOn φ (R⁻¹ • u) V (ball (0 : E') r)) ∧
    ∀ b ∈ ball (0 : E') r, ∃! w, w ∈ V ∧ (R⁻¹ • u) w = b :=
  ⟨⟨hbij.image_eq, hproper, hφ, hinv⟩, fun _ hb =>
    (hbij.surjOn hb).elim fun w hw => ⟨w, ⟨hw.1, hw.2⟩, fun _ hw' =>
      hbij.injOn hw'.1 hw.1 (hw'.2.trans hw.2.symm)⟩⟩

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace Gaf02Bases

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
  {C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw} {R : Gaf02RoughData C}

theorem exists_plateau_preimage (B : Gaf02Bases C R) (st : Fin 3)
    {w : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)}
    (hw : w ∈ C.markedBase st) :
    ∃ p, p ∈ gafStagePlateau P.toLocalChartPackets st ∧ C.stageMap st p = w := by
  rcases (by decide : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2) st with rfl | rfl | rfl
  · have hm : w ∈ ⋃ j, C.circlePatch j := hw
    exact (mem_iUnion.mp hm).elim fun j hj =>
      (B.circle.spec.exhaust j w hj).elim fun p hp => ⟨p, ⟨j, hp.1⟩, hp.2⟩
  · have hm : w ∈ ⋃ j, C.edgePatch j := hw
    exact (mem_iUnion.mp hm).elim fun j hj =>
      (B.edge.spec.exhaust j w hj).elim fun p hp => ⟨p, ⟨j, hp.1⟩, hp.2⟩
  · have hm : w ∈ ⋃ j, C.slimPatch j := hw
    exact (mem_iUnion.mp hm).elim fun j hj =>
      (B.slim.spec.exhaust j w hj).elim fun p hp => ⟨p, ⟨j, hp.1⟩, hp.2⟩

theorem finalBase_subset_stageQ (B : Gaf02Bases C R) (st : Fin 3) :
    C.finalBase st ⊆ (gafStageQ P.toLocalChartFamily P.zero st : Set
      (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²))) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨p, -, rfl⟩ := B.exists_plateau_preimage st hw
  rw [← C.factor st p]
  exact Submodule.starProjection_apply_mem _ _

theorem kl1346_circle (B : Gaf02Bases C R)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    (((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) '' C.circlePatch j =
        ball (0 : ℝ²) (11 / 2 * 1) ∧
      (∀ K ⊆ ball (0 : ℝ²) (11 / 2 * 1), IsCompact K → IsCompact (C.circlePatch j ∩
        ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) ⁻¹' K)) ∧
      ContDiffOn ℝ ∞ (B.circle.chart j) (ball (0 : ℝ²) (11 / 2 * 1)) ∧
      InvOn (B.circle.chart j) ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j)
        (C.circlePatch j) (ball (0 : ℝ²) (11 / 2 * 1))) ∧
    ∀ y ∈ ball (0 : ℝ²) (11 / 2 * 1), ∃! w, w ∈ C.circlePatch j ∧
      ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartPackets j) w = y :=
  kl1346_patch _ _ _ _ _ (B.circle.spec.patch j).1 (B.circle.spec.patch j).2.1
    (B.circle.spec.patch j).2.2.1 (B.circle.spec.proper j)

theorem kl1346_edge (B : Gaf02Bases C R) (j : P.edge.finite_centres.toFinset) :
    (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) ''
        C.edgePatch j = ball (0 : ℝ) (11 / 2 * Δ) ∧
      (∀ K ⊆ ball (0 : ℝ) (11 / 2 * Δ), IsCompact K → IsCompact (C.edgePatch j ∩
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) ⁻¹' K)) ∧
      ContDiffOn ℝ ∞ (B.edge.chart j) (ball (0 : ℝ) (11 / 2 * Δ)) ∧
      InvOn (B.edge.chart j)
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j))
        (C.edgePatch j) (ball (0 : ℝ) (11 / 2 * Δ))) ∧
    ∀ y ∈ ball (0 : ℝ) (11 / 2 * Δ), ∃! w, w ∈ C.edgePatch j ∧
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) w = y :=
  kl1346_patch _ _ _ _ _ (B.edge.spec.patch j).1 (B.edge.spec.patch j).2.1
    (B.edge.spec.patch j).2.2.1 (B.edge.spec.proper j)

theorem kl1346_slim (B : Gaf02Bases C R) (j : P.slim.finite_centres.toFinset) :
    (((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) ''
        C.slimPatch j = ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)) ∧
      (∀ K ⊆ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), IsCompact K → IsCompact (C.slimPatch j ∩
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) ⁻¹' K)) ∧
      ContDiffOn ℝ ∞ (B.slim.chart j) (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ))) ∧
      InvOn (B.slim.chart j)
        ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.slimPatch j) (ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)))) ∧
    ∀ y ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), ∃! w, w ∈ C.slimPatch j ∧
      ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w = y :=
  kl1346_patch _ _ _ _ _ (B.slim.spec.patch j).1 (B.slim.spec.patch j).2.1
    (B.slim.spec.patch j).2.2.1 (B.slim.spec.proper j)

theorem stageQ_eq_iff_stageMap_eq (B : Gaf02Bases C R) {st : Fin 3} {p p' : X}
    (hp : p ∈ gafStageDomain5 P.toLocalChartPackets st)
    (hp' : p' ∈ gafStageDomain5 P.toLocalChartPackets st) :
    (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p') ↔
      C.stageMap st p = C.stageMap st p' := by
  rw [B.later.projection_eq_laterTransport st p, B.later.projection_eq_laterTransport st p']
  exact ⟨fun h => B.later.later_injOn st (C.stageMap_mem_markedBase st hp)
    (C.stageMap_mem_markedBase st hp') h, fun h => by rw [h]⟩

theorem bases_embedded (B : Gaf02Bases C R) :
    (∀ st, C.finalBase st ⊆ (gafStageQ P.toLocalChartFamily P.zero st : Set
      (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)))) ∧
    (∀ st, C.finalBase st = C.laterTransport st '' C.markedBase st) ∧
    (∀ j : P.toLocalChartFamily.circle.finite_centres.toFinset, C.circlePatch j =
      {w | w ∈ (C.slot 0).zeroSet ∧ 9 / 10 * ρ j.1 < gafCircleMarker P.toLocalChartPackets j w ∧
        ‖gafCircleVector P.toLocalChartPackets j w‖ < 11 / 2 * 1 * ρ j.1}) ∧
    (∀ j : P.edge.finite_centres.toFinset, C.edgePatch j =
      {w | w ∈ (C.slot 1).zeroSet ∧
        9 / 10 * ρ j.1 < gafEdgeMarker P.toLocalChartFamily P.zero j w ∧
        ‖(axisCoordCLM.comp (gafEdgeVector P.toLocalChartFamily P.zero j)) w‖ <
          11 / 2 * Δ * ρ j.1}) ∧
    (∀ j : P.slim.finite_centres.toFinset, C.slimPatch j =
      {w | w ∈ (C.slot 2).zeroSet ∧
        9 / 10 * ρ j.1 < gafSlimMarker P.toLocalChartFamily P.zero j w ∧
        ‖(axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) w‖ <
          11 / 2 * (10 ^ 5 * Δ) * ρ j.1}) ∧
    (∀ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
      type_of% (B.circle.spec.base_chart j)) ∧
    (∀ j : P.edge.finite_centres.toFinset, type_of% (B.edge.spec.base_chart j)) ∧
    (∀ j : P.slim.finite_centres.toFinset, type_of% (B.slim.spec.base_chart j)) ∧
    type_of% B.circle.spec.cover ∧ type_of% B.edge.spec.cover ∧ type_of% B.slim.spec.cover := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact B.finalBase_subset_stageQ
  · intro st
    rfl
  · intro j
    rfl
  · intro j
    rfl
  · intro j
    rfl
  · exact fun j => B.circle.spec.base_chart j
  · exact fun j => B.edge.spec.base_chart j
  · exact fun j => B.slim.spec.base_chart j
  · exact B.circle.spec.cover
  · exact B.edge.spec.cover
  · exact B.slim.spec.cover

theorem bases_manifolds (B : Gaf02Bases C R) :
    type_of% B.toSmoothStageBases74.circle_isManifold ∧
      type_of% B.toSmoothStageBases74.edge_isManifold ∧
      type_of% B.toSmoothStageBases74.slim_isManifold :=
  ⟨B.toSmoothStageBases74.circle_isManifold, B.toSmoothStageBases74.edge_isManifold,
    B.toSmoothStageBases74.slim_isManifold⟩

theorem submersions (B : Gaf02Bases C R) :
    (∀ st, IsOpen (gafStageDomain5 P.toLocalChartPackets st)) ∧
    gafStageDomain5 P.toLocalChartPackets 0 =
      {p | ∃ j : P.toLocalChartFamily.circle.finite_centres.toFinset,
        p ∈ ball j.1 (200 * ρ j.1) ∧ ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 5} ∧
    gafStageDomain5 P.toLocalChartPackets 1 =
      {p | ∃ j : P.edge.finite_centres.toFinset, p ∈ ball j.1 (100 * Δ * ρ j.1) ∧
        |P.edge.coord j.1 p| < 5 * Δ ∧ cgpHeight P.toLocalChartFamily p < 5 * Δ} ∧
    gafStageDomain5 P.toLocalChartPackets 2 =
      {p | ∃ j : P.slim.finite_centres.toFinset, p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| <
          5 * (10 ^ 5 * Δ)} ∧
    (∀ st, MapsTo (fun p => (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p))
      (gafStageDomain5 P.toLocalChartPackets st) (C.finalBase st)) ∧
    type_of% B.circle.spec.submersion ∧ type_of% B.edge.spec.submersion ∧
    type_of% B.slim.spec.submersion :=
  ⟨fun st => isOpen_gafStageDomain5 P.toLocalChartPackets st, rfl, rfl, rfl,
    B.later.mapsTo_base, B.circle.spec.submersion, B.edge.spec.submersion,
    B.slim.spec.submersion⟩

theorem kl1346 (B : Gaf02Bases C R) :
    (∀ j : P.toLocalChartFamily.circle.finite_centres.toFinset, type_of% (B.kl1346_circle j)) ∧
    (∀ j : P.edge.finite_centres.toFinset, type_of% (B.kl1346_edge j)) ∧
    (∀ j : P.slim.finite_centres.toFinset, type_of% (B.kl1346_slim j)) ∧
    (∀ (st : Fin 3) (w : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)),
      w ∈ C.markedBase st → ∃ p, p ∈ gafStagePlateau P.toLocalChartPackets st ∧
        C.stageMap st p = w) ∧
    (∀ (st : Fin 3) (p p' : X), p ∈ gafStageDomain5 P.toLocalChartPackets st →
      p' ∈ gafStageDomain5 P.toLocalChartPackets st →
      ((gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p) =
        (gafStageQ P.toLocalChartFamily P.zero st).starProjection (C.E p') ↔
          C.stageMap st p = C.stageMap st p')) ∧
    (∀ st, InjOn (C.laterTransport st) (C.markedBase st)) :=
  ⟨fun j => B.kl1346_circle j, fun j => B.kl1346_edge j, fun j => B.kl1346_slim j,
    fun st _ hw => B.exists_plateau_preimage st hw,
    fun _ _ _ hp hp' => B.stageQ_eq_iff_stageMap_eq hp hp', B.later.later_injOn⟩

theorem kernels (B : Gaf02Bases C R) :
    ∀ (st : Fin 3) (p : X) (hp : p ∈ C.carrier st), type_of% (B.ker_eq st hp) :=
  fun st _ hp => B.ker_eq st hp

theorem embedded_bases_row (B : Gaf02Bases C R) {cadj : ℝ} (hc : c 2 < cadj) :
    type_of% (C.map_close_to_original hc) ∧ type_of% B.bases_embedded ∧
      type_of% B.bases_manifolds ∧ type_of% B.submersions ∧
      type_of% B.kl1346 ∧ type_of% B.kernels :=
  ⟨C.map_close_to_original hc, B.bases_embedded, B.bases_manifolds,
    B.submersions, B.kl1346, B.kernels⟩

end Gaf02Bases

namespace Gaf02Chain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem row (C : Gaf02Chain P.toLocalChartPackets Kj Ξ Γ S eg c cw)
    (R : Gaf02RoughData C) {cadj : ℝ} (hc : c 2 < cadj) :
    type_of% ((C.gaf02Bases R).embedded_bases_row hc) :=
  (C.gaf02Bases R).embedded_bases_row hc

end Gaf02Chain

end DifferentialGeometry.Geometry.Collapse
