module

public import DifferentialGeometry.Geometry.Fibration.EdgeZeroFaceLocal
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimEndFace
public import DifferentialGeometry.Topology.Ehresmann.ArcEndDescent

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

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_free_end_tube_descent
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (D₃ : SmoothCompactOneDomain C.slimBs)
    {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hy : ∃ k : Fin D₃.m, y = D₃.arc k 0 ∨ y = D₃.arc k 1)
    (hyC : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) :
    ∃ (U : Set X) (h : X → ℝ)
      (a : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ),
      IsOpen U ∧ C.slimMap ⁻¹' {y} ⊆ U ∧ U ⊆ (interior C.zeroUnion)ᶜ ∧
      ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ h U ∧
      (∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = C.slimMap ⁻¹' {y} ∧
      U ∩ C.slimMap ⁻¹' D₃.carrier = {x | x ∈ U ∧ h x ≤ 0} ∧
      ContDiff ℝ ∞ a ∧ ∀ x, h x = a (C.slimMap x) := by
  obtain ⟨hsat, -⟩ := C.slim_saturated hεr
  obtain ⟨-, G, hG, hyG, hGC⟩ := mem_image_interior_preimage_val_iff.mp hyC
  obtain ⟨U, h, a, hUo, hfU, hUB, -, hh, hsurj, hlev, hside, ha, hha⟩ :=
    exists_arc_end_tube_descent (P := C.slimSubmersion) D₃ hy hG hyG
  refine ⟨U, h, a, hUo, hfU, ?_, hh, hsurj, hlev, hside, ha, hha⟩
  intro x hx
  have hx' := hUB hx
  have hxB : C.slimMap x ∈ C.slimBs := hx'.2
  have hxC : C.slimMap x ∈ C.slimC3 := hGC ⟨hx'.1, hx'.2⟩
  have : x ∈ C.slimMap ⁻¹' C.slimBs ∩ C.slimMap ⁻¹' C.slimC3 :=
    ⟨hxB, hxC⟩
  rw [← hsat] at this
  exact this.1

theorem edge_slim_face_descent
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier)
    {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hy : ∃ k : Fin D₃.m, y = D₃.arc k 0 ∨ y = D₃.arc k 1)
    (hyC : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs))
    {x : X} (hxy : C.slimMap x = y) :
    (∀ z : X, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E z) =
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E x) →
      z ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier) ∧
    ∃ N : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E x) ∈ N ∧
      ∃ hh : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
        ContDiff ℝ ∞ hh ∧
        (∀ z : X, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E z) ∈ N →
          (z ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ↔
            0 ≤ hh ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
              (C.toChain.E z)))) ∧
        ∃ F : X → ℝ, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ∧
          mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ≠ 0 ∧
          ∀ z : X, F z = hh ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (C.toChain.E z)) := by
  obtain ⟨U, h, a, hUo, hfU, hUM, hh, hsurj, hlev, hside, ha, hha⟩ :=
    C.slim_free_end_tube_descent (P := P) hεr D₃ hy hyC
  have hS : C.slimPiece K₃.carrier ∩ U = {x | x ∈ U ∧ h x ≤ 0} := by
    rw [hSD, inter_comm]
    exact hside
  have hM2 : C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∩ U = {z | z ∈ U ∧ 0 ≤ h z} :=
    free_end hUo hUM hh hsurj hS
  have hQ3 : ∀ w : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection w) =
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection w :=
    gafStageQ_two_starProjection_one P.toLocalChartFamily P.zero
  have hsl : ∀ z : X, C.slimMap z = (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E z)) :=
    fun z => (hQ3 _).symm
  have hcont2 : Continuous fun z : X =>
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E z) :=
    (gafStageQ P.toLocalChartFamily P.zero 1).starProjection.continuous.comp
      C.toChain.stage_smooth.2.2.continuous
  have hxU : x ∈ U := hfU hxy
  have hxh0 : h x = 0 := by
    have : x ∈ {z | z ∈ U ∧ h z = 0} := by
      rw [hlev]
      exact hxy
    exact this.2
  refine ⟨fun z hz => ?_, ((fun z => (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
    (C.toChain.E z)) '' Uᶜ)ᶜ, (hUo.isClosed_compl.isCompact.image hcont2).isClosed.isOpen_compl,
    ?_, fun w => a ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection w),
    ha.comp (gafStageQ P.toLocalChartFamily P.zero 2).starProjection.contDiff, ?_, h, ?_, ?_, ?_⟩
  · have hzy : C.slimMap z = y :=
      (hsl z).trans ((congrArg _ hz).trans ((hsl x).symm.trans hxy))
    have hzU : z ∈ {w | w ∈ U ∧ h w = 0} := by
      rw [hlev]
      exact hzy
    have : z ∈ {w | w ∈ U ∧ 0 ≤ h w} := ⟨hzU.1, hzU.2.ge⟩
    rw [← hM2] at this
    exact this.1
  · rintro ⟨z, hz, hzx⟩
    apply hz
    apply hfU
    have hzx' : (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E z) =
        (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E x) := hzx
    exact (hsl z).trans ((congrArg _ hzx').trans ((hsl x).symm.trans hxy))
  · intro z hz
    beta_reduce
    have hzU : z ∈ U := by
      by_contra hzU
      exact hz ⟨z, hzU, rfl⟩
    have hhz : h z = a ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (C.toChain.E z))) :=
      (hha z).trans (congrArg a (hsl z))
    constructor
    · intro hz2
      have : z ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∩ U := ⟨hz2, hzU⟩
      rw [hM2] at this
      rw [← hhz]
      exact this.2
    · intro hz0
      have : z ∈ {w | w ∈ U ∧ 0 ≤ h w} := ⟨hzU, hhz ▸ hz0⟩
      rw [← hM2] at this
      exact this.1
  · exact ((hh x hxU).contMDiffAt (hUo.mem_nhds hxU)).mdifferentiableAt (by decide)
  · intro h0
    obtain ⟨v, hv⟩ := hsurj x hxU (1 : ℝ)
    rw [h0, zero_apply] at hv
    have h01 : (0 : ℝ) = 1 := hv
    exact zero_ne_one h01
  · intro z
    exact (hha z).trans (congrArg a (hsl z))

end Final

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
