module

public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroRatio
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimEndFace
public import DifferentialGeometry.Topology.Ehresmann.ZeroDomainLocal
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimBaseDomain
public import DifferentialGeometry.Geometry.Fibration.StageChainSlimFullRow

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
  · obtain ⟨-, hfr⟩ := frontier_disjoint_iUnion _ hcl hdisj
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
    {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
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
  exact ⟨U, h, hUo, hfU, hh, hsurj, free_end hUo hUM hh hsurj hS⟩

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
