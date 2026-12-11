module

public import DifferentialGeometry.Topology.Attachment.ClosedCellConnected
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
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeZeroFaceLocal
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEZeroRatio
public import DifferentialGeometry.Geometry.Collapse.Fibration.SlimPieceDecomposition
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimEndFace
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSlimFullRow
public import DifferentialGeometry.Topology.Ehresmann.ZeroDomainLocal
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainCutChoice
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeBaseExactApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainSmoothBasesEuclid
public import DifferentialGeometry.Topology.Manifold.LinearChartAtlas
public import DifferentialGeometry.Geometry.Collapse.Fibration.EdgeSlimDescent
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeSublevel

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace StageChainWithPlanes

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem edge_zero_face_descent (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    {Kb : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))}
    (hKc : IsClosed Kb) (k : P.zero.finite_centres.toFinset) {q : X}
    (hq : q ∈ frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E))
    (hK : Ĉ.slimMap q ∉ Kb) :
    ∃ N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)), IsOpen N ∧
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E q) ∈ N ∧
      ∃ hh : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → ℝ,
        ContDiffOn ℝ ∞ hh N ∧
        (∀ y : X, (gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E y) ∈ N →
          (y ∈ Ĉ.outsideSlimPieceInterior Kb ↔
            0 ≤ hh ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
              (Ĉ.toChain.E y)))) ∧
        ∃ F : X → ℝ, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F q ∧
          mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F q ≠ 0 ∧
          ∀ z : X, F z = hh ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
            (Ĉ.toChain.E z)) := by
  obtain ⟨N0, hN0o, hqN0, hN0⟩ := Ĉ.edge_zero_face_carrier_local hεr hKc k hq hK
  obtain ⟨F, N, hNo, hZN, hNcl, hFs, hFr, hFle, hF0, hFreg⟩ := Ĉ.global_ratio hεr k
  have hfr := (Ĉ.zeroDomain_isCompact_and_defined hεr k).2.2.1
  have hqF : q ∈ zspFace P.toLocalChartFamily P.zero k Ĉ.E := hfr ▸ hq
  have hqN : q ∈ N := hZN hqF
  have hv : 0 < (Ĉ.E q (.inr (.inr (.inr (.inl k))))).snd := by
    have h1 := (hNcl q (subset_closure hqN)).2.2
    have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
    nlinarith
  have hmc : Continuous fun w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) =>
      (w (.inr (.inr (.inr (.inl k))) : GlobalBlockIndex P.toLocalChartFamily P.zero)).snd :=
    (blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
      (.inr (.inr (.inr (.inl k))))).continuous
  have hmo : IsOpen {w : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) |
      (w (.inr (.inr (.inr (.inl k))) : GlobalBlockIndex P.toLocalChartFamily P.zero)).snd ≠ 0} :=
    (isClosed_singleton.isOpen_compl).preimage hmc
  have hmark : ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E q)
      (.inr (.inr (.inr (.inl k))) : GlobalBlockIndex P.toLocalChartFamily P.zero)).snd ≠ 0 := by
    rw [gafStageQ_starProjection_zeroTag P 1 k]
    exact hv.ne'
  have hQ1 := (Ĉ.toChain.zero_base_function 1 k).1
  have hEq : (fun z : X => zspBaseFun P k ((gafStageQ P.toLocalChartFamily P.zero 1
      ).starProjection (Ĉ.toChain.E z))) =ᶠ[nhds q] F :=
    Filter.eventuallyEq_of_mem (hNo.mem_nhds hqN) fun z hz => by
      rw [hFr z hz]
      exact hQ1 z
  have hFq : F q = 0 := (Set.ext_iff.mp hF0 q).mpr hqF
  have hFd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F q :=
    hFs.contMDiffAt.mdifferentiableAt (by decide)
  have hFd' := hFd.congr_of_eventuallyEq hEq
  have hFne : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F q ≠ 0 := hFreg q hFq
  have hFm : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z : X => zspBaseFun P k
      ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection (Ĉ.toChain.E z))) q =
      mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F q := Filter.EventuallyEq.mfderiv_eq hEq
  refine ⟨N0 ∩ {w | (w (.inr (.inr (.inr (.inl k))) : GlobalBlockIndex P.toLocalChartFamily P.zero)).snd ≠ 0},
    hN0o.inter hmo, ⟨hqN0, hmark⟩, zspBaseFun P k, fun w hw => ?_, fun y hy => hN0 y hy.1,
    fun z => zspBaseFun P k ((gafStageQ P.toLocalChartFamily P.zero 1).starProjection
      (Ĉ.toChain.E z)), ?_, ?_, fun z => rfl⟩
  · exact (zero_base_function_smooth _ w hw.2).contDiffWithinAt
  · exact hFd'
  · exact fun h0 => hFne (hFm.symm.trans h0)

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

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

theorem slim_zero_domain
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    (∀ x ∈ frontier (interior C.zeroUnion)ᶜ, ∃ (φ : X → ℝ) (U : Set X), IsOpen U ∧ x ∈ U ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ φ ∧
      (∀ z, φ z = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) φ z ≠ 0) ∧
      (interior C.zeroUnion)ᶜ ∩ U = {z | z ∈ U ∧ 0 ≤ φ z}) ∧
    frontier C.zeroUnion ⊆ frontier (interior C.zeroUnion)ᶜ := by
  have hex := fun k : P.zero.finite_centres.toFinset =>
    C.toStageChainWithPlanes.global_ratio hεr k
  choose F N hNo hFN hNr hFs hFr hFle hF0 hFreg using hex
  have hcl : ∀ k : P.zero.finite_centres.toFinset,
      IsClosed (zspDomain P.toLocalChartFamily P.zero k C.E) := fun k =>
    (C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  have hdisj : ∀ k k' : P.zero.finite_centres.toFinset, k ≠ k' →
      Disjoint (zspDomain P.toLocalChartFamily P.zero k C.E)
        (zspDomain P.toLocalChartFamily P.zero k' C.E) := fun k k' hkk =>
    C.toStageChainWithPlanes.disjoint hεr hkk
  have hZ : C.zeroUnion = ⋃ k : P.zero.finite_centres.toFinset,
      zspDomain P.toLocalChartFamily P.zero k C.E := rfl
  rw [hZ]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨k, U, hUo, hxU, -, hM⟩ := zero_domain_local (I := 𝓘(ℝ, E3)) hcl hdisj hFs hFle
      hFreg hx
    exact ⟨F k, U, hUo, hxU, hFs k, hFreg k, hM⟩
  · obtain ⟨-, hfr⟩ := frontier_iUnion_of_finite_disjoint_isClosed _ hcl hdisj
    rw [hfr] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rw [(C.toStageChainWithPlanes.zeroDomain_isCompact_and_defined hεr k).2.2.1, ← hF0 k] at hk
    exact zero_mem_frontier (I := 𝓘(ℝ, E3)) hcl hdisj hFs hFle hFreg hk

theorem frontier_slim_remainder
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs))) :
    frontier ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
        (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) =
      (frontier (interior C.zeroUnion)ᶜ \ C.slimPiece K₃.carrier) ∪
        (frontier (C.slimPiece K₃.carrier) \ frontier (interior C.zeroUnion)ᶜ) := by
  have hreg' : K₃.carrier ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs)) := hD ▸ hDreg
  obtain ⟨-, -, -, -, -, -, hM⟩ :=
    C.slimPiece_spec hεr K₃.isCompact_carrier K₃.subset_base
      (subset_union_right.trans hKs) hreg'
  obtain ⟨-, -, hfr, -⟩ := hM
  exact hfr

theorem slim_free_end
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hSD : C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier)
    {y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hy : ∃ k : Fin D₃.m, y = D₃.arc k 0 ∨ y = D₃.arc k 1)
    (hyC : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) :
    ∃ (U : Set X) (h : X → ℝ), IsOpen U ∧ C.slimMap ⁻¹' {y} ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ h U ∧
      (∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) h x)) ∧
      ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
        (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
          Set ↥(interior C.zeroUnion)ᶜ)) ∩ U = {x | x ∈ U ∧ 0 ≤ h x} := by
  obtain ⟨U, h, hUo, hfU, hUM, -, hh, hsurj, -, hside⟩ :=
    C.slim_free_end_tube hεr D₃ hy hyC
  have hS : C.slimPiece K₃.carrier ∩ U = {x | x ∈ U ∧ h x ≤ 0} := by
    rw [hSD, inter_comm]
    exact hside
  exact ⟨U, h, hUo, hfU, hh, hsurj, sdiff_interior_eq_nonneg_of_submersion hUo hUM hh hsurj hS⟩

theorem isCompact_slim_remainder
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (K₃ D₃ : SmoothCompactOneDomain C.slimBs)
    (hD : D₃.carrier = K₃.carrier ∩ C.slimC3)
    (hKs : C.toChain.slimSlabImage ∪ C.slimFacePoints ⊆
      Subtype.val '' interior (Subtype.val ⁻¹' K₃.carrier : Set C.slimBs))
    (hDreg : D₃.carrier ⊆ closure (Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs))) :
    IsCompact ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
      (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) := by
  have hreg' : K₃.carrier ∩ C.slimC3 ⊆ closure (Subtype.val '' interior
      (Subtype.val ⁻¹' (K₃.carrier ∩ C.slimC3) : Set C.slimBs)) := hD ▸ hDreg
  obtain ⟨-, -, -, -, -, -, hM⟩ :=
    C.slimPiece_spec hεr K₃.isCompact_carrier K₃.subset_base
      (subset_union_right.trans hKs) hreg'
  obtain ⟨hc, -⟩ := hM
  exact hc

theorem exists_slim_remainder_compact_with_boundary_charts
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      IsCompact ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
        (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) ∧
      ∀ x ∈ frontier ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)),
        ∃ (U : Set X) (φ : X → ℝ), IsOpen U ∧ x ∈ U ∧
          ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ φ U ∧
          (∀ z ∈ U, φ z = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) φ z ≠ 0) ∧
          ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
            (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
              Set ↥(interior C.zeroUnion)ᶜ)) ∩ U = {z | z ∈ U ∧ 0 ≤ φ z} := by
  obtain ⟨K₃, D₃, hD, hKs, hKF, hDreg, hdD⟩ := C.exists_compact_slim_base_and_interior_domain hεr
  obtain ⟨hSD, -, hSc, -, -, -, hfz, -, hfp⟩ :=
    C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  have hfr := C.frontier_slim_remainder hεr K₃ D₃ hD hKs hDreg
  obtain ⟨hzero, hzfr⟩ := C.slim_zero_domain hεr
  refine ⟨K₃, D₃, hD, C.isCompact_slim_remainder hεr K₃ D₃ hD hKs hDreg, fun x hx => ?_⟩
  rw [hfr] at hx
  rcases hx with ⟨hx1, hxp⟩ | ⟨hx2, hx3⟩
  · obtain ⟨φ, U₀, hU₀, hxU₀, hφ, hreg, hM1⟩ := hzero x hx1
    have hUo : IsOpen (U₀ ∩ (C.slimPiece K₃.carrier)ᶜ) :=
      hU₀.inter hSc.isClosed.isOpen_compl
    refine ⟨U₀ ∩ (C.slimPiece K₃.carrier)ᶜ, φ, hUo, ⟨hxU₀, hxp⟩, hφ.contMDiffOn,
      fun z _ hz => hreg z hz, ?_⟩
    ext z
    constructor
    · rintro ⟨⟨hzM, -⟩, hzU₀, hzp⟩
      have : z ∈ (interior C.zeroUnion)ᶜ ∩ U₀ := ⟨hzM, hzU₀⟩
      rw [hM1] at this
      exact ⟨⟨hzU₀, hzp⟩, this.2⟩
    · rintro ⟨⟨hzU₀, hzp⟩, hz0⟩
      have hzM : z ∈ (interior C.zeroUnion)ᶜ ∩ U₀ := by
        rw [hM1]
        exact ⟨hzU₀, hz0⟩
      refine ⟨⟨hzM.1, fun hzr => ?_⟩, hzU₀, hzp⟩
      obtain ⟨-, O, -, hzO, hOM⟩ := mem_image_interior_preimage_val_iff.mp hzr
      exact hzp (hOM ⟨hzO, hzM.1⟩)
  · have hx2' := hx2
    rw [hfp] at hx2'
    have hyb : C.slimMap x ∈ D₃.carrier \ Subtype.val '' interior
        (Subtype.val ⁻¹' D₃.carrier : Set C.slimBs) := hx2'
    have hends := hyb
    rw [D₃.relFrontier_eq] at hends
    obtain ⟨k, hk⟩ := mem_iUnion.mp hends
    have hyk : ∃ k : Fin D₃.m, C.slimMap x = D₃.arc k 0 ∨
        C.slimMap x = D₃.arc k 1 := ⟨k, hk⟩
    rw [hdD] at hyb
    rcases hyb with hfree | hzero'
    · obtain ⟨U, h, hUo, hfU, hh, hsurj, hM⟩ := C.slim_free_end hεr K₃ D₃ hSD hyk hfree.2
      refine ⟨U, h, hUo, hfU rfl, hh, fun z hz _ h0 => ?_, hM⟩
      let w : ℝ := 1
      obtain ⟨v, hv⟩ := hsurj z hz w
      rw [h0, zero_apply] at hv
      have h01 : (0 : ℝ) = 1 := hv
      exact zero_ne_one h01
    · exfalso
      apply hx3
      refine hzfr ?_
      have hxp : x ∈ C.slimPiece K₃.carrier ∩ frontier C.zeroUnion := by
        rw [hfz]
        have hyK : C.slimMap x ∈ K₃.carrier := by
          obtain ⟨hyB, O, -, hyO, hOK⟩ := mem_image_interior_preimage_val_iff.mp hzero'.1
          exact hOK ⟨hyO, hyB⟩
        exact ⟨hyK, hzero'.2⟩
      exact hxp.2

end Final

end StageChainWithAdjustmentBound

section Consumer

theorem exists_compact_slim_remainder_with_boundary {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      IsCompact ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
        (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) ∧
      ∀ x ∈ ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)),
        x ∈ interior ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ)) ∨
        ∃ (U : Set X) (φ : X → ℝ), IsOpen U ∧ x ∈ U ∧
          ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ φ U ∧
          (∀ z ∈ U, φ z = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) φ z ≠ 0) ∧
          ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
            (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
              Set ↥(interior C.zeroUnion)ᶜ)) ∩ U = {z | z ∈ U ∧ 0 ≤ φ z} := by
  obtain ⟨K₃, D₃, hD, hcpt, hdom⟩ := C.exists_slim_remainder_compact_with_boundary_charts hεr
  refine ⟨K₃, D₃, hD, hcpt, fun x hx => ?_⟩
  by_cases hint : x ∈ interior ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
      (Subtype.val ⁻¹' C.slimPiece K₃.carrier : Set ↥(interior C.zeroUnion)ᶜ))
  · exact Or.inl hint
  · refine Or.inr (hdom x ⟨?_, hint⟩)
    rw [hcpt.isClosed.closure_eq]
    exact hx

end Consumer

end DifferentialGeometry.Geometry.Collapse
end
end

section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open DifferentialGeometry.Topology.Handle in
attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace SmoothStageBasis

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}
  {C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

theorem edge_contMDiff_of_val (A : SmoothStageBasis C) (F : M → C.finalBase 1)
    (hF : ContMDiff I
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (fun z => (F z : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) :
    let _ := A.edgeChartedSpace1
    ContMDiff I (𝓡 1) ∞ F :=
  contMDiff_of_val _ _ _ _ _ _ _ _ _ _ F hF

end SmoothStageBasis

namespace StageChainWithPlanes

variable {L : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

def edgeBaseOpens (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    TopologicalSpace.Opens (Ĉ.toChain.finalBase 1) :=
  ⟨Subtype.val ⁻¹' edgeRatio L, (isOpen_edgeRatio L).preimage continuous_subtype_val⟩

def edgeSource (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) : TopologicalSpace.Opens X :=
  ⟨gafStageDomain5 L.toLocalChartAtlas 1 ∩
      (fun p => (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E p)) ⁻¹'
        edgeRatio L,
    (isOpen_gafStageDomain5 L.toLocalChartAtlas 1).inter
      ((isOpen_edgeRatio L).preimage
        ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection.continuous.comp
          Ĉ.toChain.stage_smooth.2.2.continuous))⟩

theorem edgeSource_mem (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) {p : X}
    (hp : p ∈ Ĉ.edgeSource) :
    (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E p) ∈
        Ĉ.toChain.finalBase 1 ∧
      (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E p) ∈
        edgeRatio L := by
  obtain ⟨⟨k, hk, hη, ht⟩, hR⟩ := hp
  exact ⟨(Ĉ.toChain.submersion_edge Ĉ.rough k hk hη ht).1.1, hR⟩

def edgeProj (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) :
    Ĉ.edgeSource → Ĉ.edgeBaseOpens := fun x =>
  ⟨⟨(gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x.1),
      (Ĉ.edgeSource_mem x.2).1⟩, (Ĉ.edgeSource_mem x.2).2⟩

def edgeHeight (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) : Ĉ.edgeSource → ℝ := fun x =>
  EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero (Ĉ.toChain.E x.1)) /
    Ĉ.toChain.scale x.1

theorem edgeProj_contMDiff (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) :
    let _ := A.edgeChartedSpace1
    ContMDiff 𝓘(ℝ, E3) (𝓡 1) ∞ Ĉ.edgeProj := by
  intro _
  have hFval : ContMDiff 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) ∞
      (fun z : Ĉ.edgeSource => (((Ĉ.edgeProj z : Ĉ.edgeBaseOpens) :
        Ĉ.toChain.finalBase 1) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))) :=
    (A.proj.contMDiff_stageProjection 1).comp (contMDiff_subtype_val (I := 𝓘(ℝ, E3)))
  have hF : ContMDiff 𝓘(ℝ, E3) (𝓡 1) ∞ (fun z : Ĉ.edgeSource =>
      ((Ĉ.edgeProj z : Ĉ.edgeBaseOpens) : Ĉ.toChain.finalBase 1)) :=
    A.edge_contMDiff_of_val _ hFval
  exact (DifferentialGeometry.Topology.contMDiff_subtypeVal_comp_iff Ĉ.edgeBaseOpens
    Ĉ.edgeProj).mp hF

theorem mem_edgeSource (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ) {x : X}
    (hR : (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x) ∈
      edgeRatio L)
    (hT : EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
      (Ĉ.toChain.E x)) / Ĉ.toChain.scale x ≤ 4 * Δ) : x ∈ Ĉ.edgeSource := by
  obtain ⟨k, hv, hu⟩ := hR
  have hV : x ∈ {p | L.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
      EuclideanSpace.proj (0 : Fin 2) (gafHeightVector L.toLocalChartFamily L.zero
        (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ} :=
    Or.inr ⟨(Ĉ.toChain.scale_pos x).2, hT⟩
  obtain ⟨hball, hη, ht, -⟩ := Ĉ.toChain.stageTwo_ratio_localization hΔ2 k hv hu hV
  have hΔ0 : 0 < Δ := by linarith
  refine ⟨⟨k, hball, by rw [abs_lt] at hη ⊢; constructor <;> linarith [hη.1, hη.2], ?_⟩,
    ⟨k, hv, hu⟩⟩
  change L.edge.smoothing x / ρ x < 5 * Δ
  linarith

theorem edgeProj_disk (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) (hΔ2 : 2 ≤ Δ)
    (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hμ : μ ≤ 1 / 10 ^ 8) (hτ : τ ≤ 1 / 10 ^ 8)
    (hσc : σc ≤ 1 / 1000) (hb : b * (1000 * Δ) ≤ 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (cc : Ĉ.edgeBaseOpens) :
    ∃ φ : ClosedCell 2 → X, IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E3) ∞ φ ∧
      range φ = Subtype.val '' {x : Ĉ.edgeSource |
        Ĉ.edgeProj x = cc ∧ Ĉ.edgeHeight x ≤ 4 * Δ} := by
  have hw : (cc : Ĉ.toChain.finalBase 1).1 ∈ Ĉ.edgeMarkedBase := ⟨cc.1.2, cc.2⟩
  obtain ⟨φ, hφ, hr, -⟩ := Ĉ.edgeBase_fibre_disk hΔ2 hc hϑ hε0 hε hμ hτ hσc hb hγc hγc1
    hβc1 hw
  refine ⟨φ, hφ, hr.trans ?_⟩
  ext x
  constructor
  · rintro ⟨hx1, hx2⟩
    have hxs : x ∈ Ĉ.edgeSource := Ĉ.mem_edgeSource hΔ2 (hx1 ▸ cc.2) hx2
    exact ⟨⟨x, hxs⟩, ⟨Subtype.ext (Subtype.ext hx1), hx2⟩, rfl⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨congrArg (fun v : Ĉ.edgeBaseOpens => ((v : Ĉ.toChain.finalBase 1) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))) hy1, hy2⟩

theorem edge_descent_wrap (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (A : SmoothStageBasis Ĉ.toChain) (M₂ : Set X) (Lv : ℝ) (x : Ĉ.edgeSource)
    {N : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))} (hN : IsOpen N)
    (hxN : (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E x.1) ∈ N)
    {h : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) → ℝ}
    (hh : ContDiffOn ℝ ∞ h N)
    (hdef : ∀ y : X, (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E y) ∈ N →
      (y ∈ M₂ ↔ 0 ≤ h ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
        (Ĉ.toChain.E y))))
    {F : X → ℝ} (hF : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x.1)
    (hFne : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x.1 ≠ 0)
    (hFeq : ∀ z : X, F z = h ((gafStageQ L.toLocalChartFamily L.zero 1).starProjection
      (Ĉ.toChain.E z))) :
    let _ := A.edgeChartedSpace1
    ∃ U : TopologicalSpace.Opens Ĉ.edgeBaseOpens, Ĉ.edgeProj x ∈ U ∧
      ∃ b : Ĉ.edgeBaseOpens → ℝ, ContMDiffOn (𝓡 1) 𝓘(ℝ, ℝ) ∞ b U ∧
        (∀ z : Ĉ.edgeSource, Ĉ.edgeProj z ∈ U → Ĉ.edgeHeight z ≤ Lv →
          ((z : X) ∈ M₂ ↔ 0 ≤ b (Ĉ.edgeProj z))) ∧
        ∃ x' : Ĉ.edgeSource, Ĉ.edgeProj x' = Ĉ.edgeProj x ∧ ∃ F' : X → ℝ,
          MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F' x'.1 ∧ mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F' x'.1 ≠ 0 ∧
          (fun z : Ĉ.edgeSource => F' z) =ᶠ[nhds x'] b ∘ Ĉ.edgeProj := by
  intro _
  let valB : Ĉ.edgeBaseOpens → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²) :=
    fun c => ((c : Ĉ.toChain.finalBase 1) :
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
  have hval : ContMDiff (𝓡 1) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))
      ∞ valB :=
    (A.edge_isManifold1.2.1).comp (contMDiff_subtype_val (I := 𝓡 1))
  have hUo : IsOpen (valB ⁻¹' N) := hN.preimage hval.continuous
  refine ⟨⟨valB ⁻¹' N, hUo⟩, hxN, fun c => h (valB c),
    (hh.contMDiffOn.comp hval.contMDiffOn (fun c hc => hc)).mono (fun c hc => hc), ?_, x, rfl, F,
    hF, hFne, ?_⟩
  · intro z hz _
    exact hdef z.1 hz
  · exact Filter.Eventually.of_forall fun z => hFeq z.1

theorem isClosed_outsideZeroUnionInterior (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw) : IsClosed Ĉ.outsideZeroUnionInterior :=
  isOpen_interior.isClosed_compl

private lemma frontier_compl_interior_subset_EFE {Y : Type*} [TopologicalSpace Y]
    {Z : Set Y} (hZc : IsClosed Z) : frontier (interior Z)ᶜ ⊆ frontier Z := by
  intro y hy
  have hy' : y ∈ frontier (interior Z) := by
    rw [← frontier_compl]
    exact hy
  refine ⟨?_, ?_⟩
  · exact subset_closure ((closure_minimal interior_subset hZc) hy'.1)
  · have h2 := hy'.2
    rw [interior_interior] at h2
    exact h2

theorem frontier_outsideZeroUnionInterior_subset_zeroFaces (Ĉ : StageChainWithPlanes L Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) :
    frontier Ĉ.outsideZeroUnionInterior ⊆ ⋃ k : L.zero.finite_centres.toFinset,
      frontier (zspDomain L.toLocalChartFamily L.zero k Ĉ.E) := by
  have hclk : ∀ k : L.zero.finite_centres.toFinset,
      IsClosed (zspDomain L.toLocalChartFamily L.zero k Ĉ.E) := fun k =>
    (Ĉ.zeroDomain_isCompact_and_defined hεr k).1.isClosed
  obtain ⟨-, hfU⟩ := frontier_iUnion_of_finite_disjoint_isClosed
    (fun k : L.zero.finite_centres.toFinset => zspDomain L.toLocalChartFamily L.zero k Ĉ.E)
    hclk (fun k k' hkk => Ĉ.disjoint hεr hkk)
  have hZc : IsClosed Ĉ.zeroUnion := isClosed_iUnion_of_finite hclk
  have hfaces : frontier Ĉ.zeroUnion ⊆ ⋃ k : L.zero.finite_centres.toFinset,
      frontier (zspDomain L.toLocalChartFamily L.zero k Ĉ.E) := by
    exact hfU.le
  exact (frontier_compl_interior_subset_EFE hZc).trans hfaces

end StageChainWithPlanes

end DifferentialGeometry.Geometry.Collapse
end
end

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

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
          (cc.1.1 : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²)) ∧
        Ĉ.edgeHeightGlobal y ≤ 4 * Δ} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨congrArg (fun v : Ĉ.edgeBaseOpens => (v.1.1 : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex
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
      (∃ y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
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
    exact Ehresmann.isCompact_edgeBase (Ĉ.edgeSource : Set X) hproj Ĉ.edgeHeight
      (4 * Δ) M₂ hcpt
  have hcont2 : Continuous fun y : X =>
      (gafStageQ L.toLocalChartFamily L.zero 1).starProjection (Ĉ.toChain.E y) :=
    (gafStageQ L.toLocalChartFamily L.zero 1).starProjection.continuous.comp
      Ĉ.toChain.stage_smooth.2.2.continuous
  have hι : Topology.IsEmbedding (fun cc : Ĉ.edgeBaseOpens =>
      (cc.1.1 : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L.toLocalChartFamily L.zero => ℝ²))) :=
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
  refine Ehresmann.edgeCompactDomain_of_faces (I := 𝓘(ℝ, E3)) (IB := 𝓡 1)
    C.edgeSource C.edgeProj hproj C.edgeHeight (4 * Δ)
    (C.toStageChainWithPlanes.outsideSlimPieceInterior K₃.carrier) hdisk ?_ hcpt ?_
  · exact fun cc => C.edgeDisk_face_saturated hεr hΔ2 K₃ D₃ hD hKs hKF hDreg hdD cc
  · intro c₀ hc₀
    apply C.edgeBase_descent A hεr K₃ D₃ hD hKs hKF hDreg hdD
    exact C.toStageChainWithPlanes.edgeBase_frontier_facePoint hΔ2 hdisk hproj.continuous hcpt hc₀

end Assembly

end StageChainWithAdjustmentBound

end DifferentialGeometry.Geometry.Collapse
