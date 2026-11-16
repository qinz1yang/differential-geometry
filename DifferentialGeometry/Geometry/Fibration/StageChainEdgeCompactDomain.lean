module

public import DifferentialGeometry.Topology.Ehresmann.DiskPieceCompactDomain
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import DifferentialGeometry.Topology.Maps.SaturatedFaces
public import DifferentialGeometry.Topology.Connected.FacePoint
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeBaseProjection
public import DifferentialGeometry.Geometry.Fibration.EdgeSlimDescent
public import DifferentialGeometry.Geometry.Fibration.StageChainEdgeSublevel
public import DifferentialGeometry.Geometry.Fibration.EdgeZeroFaceDescent
public import DifferentialGeometry.Geometry.Fibration.SlimRemainderDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

def edgeHeightGlobal (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) : X → ℝ := fun x =>
  EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero (Ĉ.toChain.E x)) /
    Ĉ.toChain.scale x

theorem continuous_edgeHeightGlobal (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    Continuous Ĉ.edgeHeightGlobal := by
  have hE : Continuous Ĉ.toChain.E := Ĉ.toChain.stage_smooth.2.2.continuous
  refine (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
    (gafHeightVector L.toLocalChartFamily L.zero).continuous).comp hE).div
    ((gafScaleMarker L.toLocalChartFamily L.zero).continuous.comp hE)
    fun x => (Ĉ.toChain.scale_pos x).2.ne'

theorem edgeDisk_eq (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (cc : Ĉ.edgeBaseOpens) :
    Subtype.val '' {x : Ĉ.edgeSource | Ĉ.edgeProj x = cc ∧ Ĉ.edgeHeight x ≤ 4 * Δ} =
      {y : X | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E y) =
          (cc.1.1 : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) ∧
        Ĉ.edgeHeightGlobal y ≤ 4 * Δ} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨congrArg (fun v : Ĉ.edgeBaseOpens => (v.1.1 : BlockSpace (fun _ : GlobalBlockIndex
      L.toLocalChartFamily L.zero => ℝ²))) hx1, hx2⟩
  · rintro ⟨hy1, hy2⟩
    have hR : (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E y) ∈
        edgeRatio L := by
      rw [hy1]
      exact cc.2
    have hys : y ∈ Ĉ.edgeSource := Ĉ.mem_edgeSource hΔ2 hR hy2
    refine ⟨⟨y, hys⟩, ⟨Subtype.ext (Subtype.ext hy1), hy2⟩, rfl⟩

theorem edgePiece_eq (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ) (M₂ : Set X) :
    M₂ ∩ Subtype.val '' {x : Ĉ.edgeSource | Ĉ.edgeHeight x ≤ 4 * Δ} =
      M₂ ∩ ({x | (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
          Ĉ.toChain.finalBase 1 ∧
          ∃ k : L.edge.finite_centres.toFinset,
            9 / 10 * ρ k.1 < blockMarkerCLM
              (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) (.inr (.inr (.inl k)))
              ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x)) ∧
            ‖blockVectorCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
              (.inr (.inr (.inl k)))
              ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))‖ <
            4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)
              (.inr (.inr (.inl k)))
              ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x))} ∩
        ({p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
          EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
            (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) := by
  rw [Ĉ.edgeBase_eq_heightSublevel]
  ext y
  constructor
  · rintro ⟨hyM, x, hx, rfl⟩
    refine ⟨hyM, ⟨(Ĉ.edgeSource_mem x.2).1, (Ĉ.edgeSource_mem x.2).2⟩, hx⟩
  · rintro ⟨hyM, ⟨hyW, hyR⟩, hyT⟩
    exact ⟨hyM, ⟨y, Ĉ.mem_edgeSource hΔ2 hyR hyT⟩, hyT, rfl⟩

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem frontier_outsideSlimPieceInterior_cases
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    {x : X} (hx : x ∈ frontier (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier)) :
    (∃ k : P.zero.finite_centres.toFinset,
        x ∈ frontier (zspDomain P.toLocalChartFamily P.zero k C.E) ∧
          C.slimMap x ∉ K₃.carrier) ∨
      (∃ y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        (∃ k : Fin D₃.m, y = D₃.arc k 0 ∨ y = D₃.arc k 1) ∧
          y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) ∧
          C.slimMap x = y) := by
  obtain ⟨hSD, hSeq, hSc, -, -, -, hfz, -, hfp⟩ :=
    C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  have hfr := C.frontier_slim_remainder hεr K₃ D₃ hD hKs hDreg
  have hx' : x ∈ frontier ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
      (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) := hx
  rw [hfr] at hx'
  rcases hx' with ⟨hx1, hxp⟩ | ⟨hx2, hx3⟩
  · left
    have hxF := C.toStageChainWithPlanes.frontier_outsideZeroUnionInterior_subset_zeroFaces hεr hx1
    obtain ⟨k, hk⟩ := mem_iUnion.mp hxF
    refine ⟨k, hk, fun hxK => hxp ?_⟩
    rw [hSeq]
    exact ⟨C.toStageChainWithPlanes.frontier_zspDomain_subset hεr k hk, hxK⟩
  · right
    have hx2' := hx2
    rw [hfp] at hx2'
    have hyb : C.slimMap x ∈ D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) := hx2'
    have hends := hyb
    rw [D₃.relFrontier_eq] at hends
    obtain ⟨k, hk⟩ := mem_iUnion.mp hends
    rw [hdD] at hyb
    rcases hyb with hfree | hzero'
    · exact ⟨_, ⟨k, hk⟩, hfree.2, rfl⟩
    · exfalso
      apply hx3
      have hxp : x ∈ C.slimPiece K₃.carrier ∩ frontier C.zeroUnion := by
        rw [hfz]
        have hyK : C.slimMap x ∈ K₃.carrier := by
          obtain ⟨hyB, O, -, hyO, hOK⟩ := mem_image_interior_preimage_val_iff.mp hzero'.1
          exact hOK ⟨hyO, hyB⟩
        exact ⟨hyK, hzero'.2⟩
      obtain ⟨-, hzfr⟩ := C.slim_zero_domain hεr
      exact hzfr hxp.2

end Final

end StageChainWithAdjustmentBound

open DifferentialGeometry.Topology.Handle in
theorem isPreconnected_range_closedCell {Y : Type*} [TopologicalSpace Y]
    {φ : ClosedCell 2 → Y} (hφ : Continuous φ) :
    IsPreconnected (range φ) ∧ (range φ).Nonempty := by
  have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set _) := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ))
  let _ : PreconnectedSpace (ClosedCell 2) := Subtype.preconnectedSpace hconv.isPreconnected
  exact ⟨isPreconnected_range hφ, ⟨φ ⟨0, by simp⟩, mem_range_self _⟩⟩

namespace StageChainWithPlanes

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem edgeBase_frontier_facePoint (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    {M₂ : Set X}
    (hdisk : ∀ cc : Ĉ.edgeBaseOpens, ∃ φ : ClosedCell 2 → X, Continuous φ ∧
      range φ = Subtype.val '' {x : Ĉ.edgeSource | Ĉ.edgeProj x = cc ∧
        Ĉ.edgeHeight x ≤ 4 * Δ})
    (hproj : Continuous Ĉ.edgeProj)
    (hcpt : IsCompact (M₂ ∩ Subtype.val '' {x : Ĉ.edgeSource |
      Ĉ.edgeHeight x ≤ 4 * Δ}))
    {c₀ : Ĉ.edgeBaseOpens}
    (hc₀ : c₀ ∈ frontier (Ĉ.edgeProj '' {x : Ĉ.edgeSource |
      (x : X) ∈ M₂ ∧ Ĉ.edgeHeight x ≤ 4 * Δ})) :
    ∃ x : Ĉ.edgeSource, Ĉ.edgeProj x = c₀ ∧ Ĉ.edgeHeight x ≤ 4 * Δ ∧
      (x : X) ∈ frontier M₂ := by
  have hconnne : ∀ cc : Ĉ.edgeBaseOpens,
      IsPreconnected (Subtype.val '' {x : Ĉ.edgeSource | Ĉ.edgeProj x = cc ∧
        Ĉ.edgeHeight x ≤ 4 * Δ}) ∧
      (Subtype.val '' {x : Ĉ.edgeSource | Ĉ.edgeProj x = cc ∧
        Ĉ.edgeHeight x ≤ 4 * Δ}).Nonempty := fun cc => by
    obtain ⟨φ, hφ, hr⟩ := hdisk cc
    rw [← hr]
    exact isPreconnected_range_closedCell hφ
  have hC2eq : {cc : Ĉ.edgeBaseOpens | ((Subtype.val '' {x : Ĉ.edgeSource |
        Ĉ.edgeProj x = cc ∧ Ĉ.edgeHeight x ≤ 4 * Δ}) ∩ M₂).Nonempty} =
      Ĉ.edgeProj '' {x : Ĉ.edgeSource |
        (x : X) ∈ M₂ ∧ Ĉ.edgeHeight x ≤ 4 * Δ} := by
    ext cc
    constructor
    · rintro ⟨y, ⟨x, ⟨hx1, hx2⟩, rfl⟩, hyM⟩
      exact ⟨x, ⟨hyM, hx2⟩, hx1⟩
    · rintro ⟨x, ⟨hM, hx⟩, rfl⟩
      exact ⟨x, ⟨x, ⟨rfl, hx⟩, rfl⟩, hM⟩
  have hC : IsCompact {cc : Ĉ.edgeBaseOpens | ((Subtype.val '' {x : Ĉ.edgeSource |
        Ĉ.edgeProj x = cc ∧ Ĉ.edgeHeight x ≤ 4 * Δ}) ∩ M₂).Nonempty} := by
    rw [hC2eq]
    exact EdgeDisk.isCompact_edgeBase (Ĉ.edgeSource : Set X) hproj Ĉ.edgeHeight
      (4 * Δ) M₂ hcpt
  have hcont2 : Continuous fun y : X =>
      (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E y) :=
    (gafStageQ L.toLocalChartFamily L.zero 1).starProjection.continuous.comp
      Ĉ.toChain.stage_smooth.2.2.continuous
  have hι : Topology.IsEmbedding (fun cc : Ĉ.edgeBaseOpens =>
      (cc.1.1 : BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  rw [← hC2eq] at hc₀
  obtain ⟨y, hyD, hyF⟩ := exists_frontier_point_of_compact_family hι hcont2
    Ĉ.continuous_edgeHeightGlobal (L := 4 * Δ) (M₂ := M₂)
    (fun cc => Subtype.val '' {x : Ĉ.edgeSource | Ĉ.edgeProj x = cc ∧
      Ĉ.edgeHeight x ≤ 4 * Δ})
    (fun cc => Ĉ.edgeDisk_eq hΔ2 cc) (fun cc => (hconnne cc).1) (fun cc => (hconnne cc).2)
    hC hc₀
  obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hyD
  exact ⟨x, hx1, hx2, hyF⟩

end StageChainWithPlanes

namespace StageChainWithAdjustmentBound

section Assembly

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem edgeDisk_face_saturated
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (cc : C.edgeBaseOpens) :
    (Subtype.val '' {x : C.edgeSource | C.edgeProj x = cc ∧
      C.edgeHeight x ≤ 4 * Δ} ∩ frontier (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier)).Nonempty →
      Subtype.val '' {x : C.edgeSource | C.edgeProj x = cc ∧
        C.edgeHeight x ≤ 4 * Δ} ⊆ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier := by
  have hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier :=
    (C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg).1
  rintro ⟨x, hxD, hxF⟩
  rw [C.toStageChainWithPlanes.edgeDisk_eq hΔ2] at hxD ⊢
  rcases C.frontier_outsideSlimPieceInterior_cases hεr K₃ D₃ hD hKs hKF hDreg hdD hxF with
    ⟨k, hk, hK⟩ | ⟨y, hy, hyC, hxy⟩
  · intro z hz
    exact (C.toStageChainWithPlanes.edge_zero_fibre_subset hεr K₃.carrier k hk hK
      (hz.1.trans hxD.1.symm)).2
  · intro z hz
    exact (C.edge_slim_face_descent hεr K₃ D₃ hSD hy hyC hxy).1 z (hz.1.trans hxD.1.symm)

theorem edgeBase_descent
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain) (hεr : εr < 1 / 2)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    {c₀ : C.edgeBaseOpens}
    (hfp : ∃ x : C.edgeSource, C.edgeProj x = c₀ ∧ C.edgeHeight x ≤ 4 * Δ ∧
      (x : X) ∈ frontier (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier)) :
    let _ := A.edgeChartedSpace1
    ∃ U : TopologicalSpace.Opens C.edgeBaseOpens, c₀ ∈ U ∧
      ∃ b : C.edgeBaseOpens → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧
        (∀ x : C.edgeSource, C.edgeProj x ∈ U → C.edgeHeight x ≤ 4 * Δ →
          ((x : X) ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ↔ 0 ≤ b (C.edgeProj x))) ∧
        ∃ x : C.edgeSource, C.edgeProj x = c₀ ∧ ∃ F : X → ℝ,
          MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ∧ mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ≠ 0 ∧
          (fun z : C.edgeSource => F z) =ᶠ[nhds x] b ∘ C.edgeProj := by
  intro _
  have hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier :=
    (C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg).1
  have hKc : IsClosed K₃.carrier := K₃.isCompact_carrier.isClosed
  obtain ⟨x, hxc, -, hxF⟩ := hfp
  subst c₀
  rcases C.frontier_outsideSlimPieceInterior_cases hεr K₃ D₃ hD hKs hKF hDreg hdD hxF with
    ⟨k, hk, hK⟩ | ⟨y, hy, hyC, hxy⟩
  · obtain ⟨N, hNo, hxN, hh, hhN, hdef, F, hF, hFne, hFeq⟩ :=
      C.toStageChainWithPlanes.edge_zero_face_descent hεr hKc k hk hK
    exact C.toStageChainWithPlanes.edge_descent_wrap A
      (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier) (4 * Δ) x hNo hxN hhN hdef hF hFne hFeq
  · obtain ⟨-, N, hNo, hxN, hh, hhs, hdef, F, hF, hFne, hFeq⟩ :=
      C.edge_slim_face_descent hεr K₃ D₃ hSD hy hyC hxy
    exact C.toStageChainWithPlanes.edge_descent_wrap A
      (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier) (4 * Δ) x hNo hxN hhs.contDiffOn hdef hF hFne hFeq

theorem edgeCompactDomain
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (A : SmoothStageBasis C.toChain) (hεr : εr < 1 / 2) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000)
    (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hKF : Disjoint (K₃.carrier \
        Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
      C.slimFacePoints)
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs)))
    (hdD : D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) =
      ((K₃.carrier \ Subtype.val '' interior
            (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs)) ∩
          Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) ∪
        (Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs) ∩
          C.slimFacePoints))
    (hcpt : IsCompact (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∩
      Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ})) :
    let _ := A.edgeChartedSpace1
    IsCompact (C.edgeProj '' {x : C.edgeSource |
        (x : X) ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∧ C.edgeHeight x ≤ 4 * Δ}) ∧
      C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∩
          Subtype.val '' {x : C.edgeSource | C.edgeHeight x ≤ 4 * Δ} =
        Subtype.val '' {x : C.edgeSource | C.edgeProj x ∈ C.edgeProj ''
          {x : C.edgeSource | (x : X) ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∧
            C.edgeHeight x ≤ 4 * Δ} ∧ C.edgeHeight x ≤ 4 * Δ} ∧
      ∀ c₀ ∈ frontier (C.edgeProj '' {x : C.edgeSource |
          (x : X) ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∧ C.edgeHeight x ≤ 4 * Δ}),
        ∃ U : TopologicalSpace.Opens C.edgeBaseOpens, c₀ ∈ U ∧
          ∃ φ : C.edgeBaseOpens → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ φ U ∧ φ c₀ = 0 ∧
            mfderiv (𝓡 1) 𝓘(ℝ, ℝ) φ c₀ ≠ 0 ∧
            C.edgeProj '' {x : C.edgeSource |
              (x : X) ∈ C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier ∧ C.edgeHeight x ≤ 4 * Δ} ∩ U =
              {c | c ∈ U ∧ 0 ≤ φ c} := by
  intro _
  have hproj := C.edgeProj_contMDiff A
  have hDiskCont {φ : ClosedCell 2 → X}
      (hφ : IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ) : Continuous φ :=
    hφ.isEmbedding.continuous
  have hdisk : ∀ cc : C.edgeBaseOpens, ∃ φ : ClosedCell 2 → X, Continuous φ ∧
      range φ = Subtype.val '' {x : C.edgeSource | C.edgeProj x = cc ∧
        C.edgeHeight x ≤ 4 * Δ} := fun cc =>
    (C.toStageChainWithPlanes.edgeProj_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1 hβc1 cc).imp
      (fun φ hφ => ⟨hDiskCont hφ.1, hφ.2⟩)
  refine EdgeDisk.edgeCompactDomain_of_faces74 (I := 𝓘(ℝ, E3)) (IB := 𝓡 1)
    C.edgeSource C.edgeProj hproj C.edgeHeight (4 * Δ)
    (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier) hdisk ?_ hcpt ?_
  · exact fun cc => C.edgeDisk_face_saturated hεr hΔ2 K₃ D₃ hD hKs hKF hDreg hdD cc
  · intro c₀ hc₀
    apply C.edgeBase_descent A hεr K₃ D₃ hD hKs hKF hDreg hdD
    exact C.toStageChainWithPlanes.edgeBase_frontier_facePoint hΔ2 hdisk hproj.continuous hcpt hc₀

end Assembly

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
