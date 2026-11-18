module

public import DifferentialGeometry.Topology.Ehresmann.ArcEndDefiningFunction
public import DifferentialGeometry.Topology.LevelSet.HalfSpace
public import DifferentialGeometry.Geometry.Fibration.SlimSubmersion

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

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

namespace StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_free_end_tube
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (D₃ : SmoothCompactOneDomain C.slimBs)
    {y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hy : ∃ k : Fin D₃.m, y = D₃.arc k 0 ∨ y = D₃.arc k 1)
    (hyC : y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs)) :
    ∃ (U : Set X) (h : X → ℝ), IsOpen U ∧ C.slimMap ⁻¹' {y} ⊆ U ∧
      U ⊆ (interior C.zeroUnion)ᶜ ∧
      Disjoint U (C.slimMap ⁻¹'
        ((⋃ k : Fin D₃.m, ({D₃.arc k 0, D₃.arc k 1} :
          Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) \ {y})) ∧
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

end StageChainWithAdjustmentBound

section Consumer

end Consumer

end DifferentialGeometry.Geometry.Collapse
