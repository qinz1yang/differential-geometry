import DifferentialGeometry.Geometry.Fibration.StageChainSlimFullRow
import DifferentialGeometry.Topology.Ehresmann.ArcEndDefiningFunction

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

section Side

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace HM M]

theorem free_end {M₁ S U : Set M} {h : M → ℝ} (hU : IsOpen U) (hUM : U ⊆ M₁)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) (hs : ∀ x ∈ U, Surjective (mfderiv I 𝓘(ℝ, ℝ) h x))
    (hS : S ∩ U = {x | x ∈ U ∧ h x ≤ 0}) :
    (M₁ \ Subtype.val '' interior (Subtype.val ⁻¹' S : Set M₁)) ∩ U = {x | x ∈ U ∧ 0 ≤ h x} := by
  ext x
  constructor
  · rintro ⟨⟨hxM, hxr⟩, hxU⟩
    refine ⟨hxU, ?_⟩
    by_contra hneg
    have hlt : h x < 0 := lt_of_not_ge hneg
    apply hxr
    have hOo : IsOpen (U ∩ h ⁻¹' Iio 0) :=
      hh.continuousOn.isOpen_inter_preimage hU (isOpen_Iio (a := (0 : ℝ)))
    refine mem_image_interior_preimage_val_iff.mpr ⟨hxM, U ∩ h ⁻¹' Iio 0, hOo, ⟨hxU, hlt⟩, ?_⟩
    rintro y ⟨⟨hyU, hy⟩, -⟩
    have : y ∈ {x | x ∈ U ∧ h x ≤ 0} := ⟨hyU, (le_of_lt hy)⟩
    rw [← hS] at this
    exact this.1
  · rintro ⟨hxU, hx0⟩
    refine ⟨⟨hUM hxU, fun hxr => ?_⟩, hxU⟩
    obtain ⟨-, O, hO, hxO, hOM⟩ := mem_image_interior_preimage_val_iff.mp hxr
    have hOS : ∀ y, y ∈ O → y ∈ U → h y ≤ 0 := by
      intro y hyO hyU
      have : y ∈ S ∩ U := ⟨hOM ⟨hyO, hUM hyU⟩, hyU⟩
      rw [hS] at this
      exact this.2
    rcases hx0.lt_or_eq with hpos | hzero
    · exact absurd (hOS x hxO hxU) (not_le.mpr hpos)
    · have hne : mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0 := by
        intro h0
        let w : ℝ := 1
        obtain ⟨v, hv⟩ := hs x hxU w
        rw [h0, zero_apply] at hv
        have h01 : (0 : ℝ) = 1 := hv
        exact zero_ne_one h01
      have hcl := mem_closure_pos_of_mfderiv_ne_zero (I := I) hne
      rw [mem_closure_iff_nhds] at hcl
      obtain ⟨y, hyN, hyp⟩ := hcl (O ∩ U) (inter_mem (hO.mem_nhds hxO) (hU.mem_nhds hxU))
      have := hOS y hyN.1 hyN.2
      have hyp' : h x < h y := hyp
      linarith

end Side

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

namespace Gaf02ChainEJA

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : ChartPacketsWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_free_end_tube
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (D₃ : SmoothCompactOneDomain C.slimBs)
    {y : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)}
    (hy : ∃ k : Fin D₃.m, y = D₃.arc k 0 ∨ y = D₃.arc k 1)
    (hyC : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) :
    ∃ (U : Set X) (h : X → ℝ), IsOpen U ∧ C.slimMap ⁻¹' {y} ⊆ U ∧
      U ⊆ (interior C.zeroUnion)ᶜ ∧
      Disjoint U (C.slimMap ⁻¹'
        ((⋃ k : Fin D₃.m, ({D₃.arc k 0, D₃.arc k 1} :
          Set (BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)))) \ {y})) ∧
      ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ h U ∧
      (∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) h x)) ∧
      {x | x ∈ U ∧ h x = 0} = C.slimMap ⁻¹' {y} ∧
      U ∩ C.slimMap ⁻¹' D₃.carrier = {x | x ∈ U ∧ h x ≤ 0} := by
  obtain ⟨hsat, -⟩ := C.slim_saturated hεr
  obtain ⟨-, G, hG, hyG, hGC⟩ := mem_image_interior_preimage_val_iff.mp hyC
  obtain ⟨U, h, hUo, hfU, hUB, hUE, hh, hsurj, hlev, hside⟩ :=
    exists_arc_end_tube (P := C.slimSubmersion) D₃ hy hG hyG
  refine ⟨U, h, hUo, hfU, ?_, hUE, hh, hsurj, hlev, hside⟩
  intro x hx
  have hx' := hUB hx
  have hxB : C.slimMap x ∈ C.slimBs := hx'.2
  have hxC : C.slimMap x ∈ C.slimC3 := hGC ⟨hx'.1, hx'.2⟩
  have : x ∈ C.slimMap ⁻¹' C.slimBs ∩ C.slimMap ⁻¹' C.slimC3 :=
    ⟨hxB, hxC⟩
  rw [← hsat] at this
  exact this.1

end Final

end Gaf02ChainEJA

section Consumer

end Consumer

end DifferentialGeometry.Geometry.Collapse
