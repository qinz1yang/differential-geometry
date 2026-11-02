import DifferentialGeometry.Geometry.Fibration.StageChainSlimFullRow
import DifferentialGeometry.Topology.Ehresmann.ArcEndDefiningFunction
import DifferentialGeometry.Geometry.Fibration.StageChainSlimEndFace
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Fibration.SlimBundle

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

namespace StageChainWithAdjustmentBound

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem free_end_faces
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      C.slimPiece K₃.carrier = C.slimMap ⁻¹' D₃.carrier ∧
      ∀ (k : Fin D₃.m) (y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (y = D₃.arc k 0 ∨ y = D₃.arc k 1) →
        y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) →
        (∃ (U : Set X) (h : X → ℝ), IsOpen U ∧ C.slimMap ⁻¹' {y} ⊆ U ∧
          U ⊆ (interior C.zeroUnion)ᶜ ∧
          Disjoint U (C.slimMap ⁻¹'
            ((⋃ k : Fin D₃.m, ({D₃.arc k 0, D₃.arc k 1} :
              Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) \ {y})) ∧
          ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ h U ∧
          (∀ x ∈ U, Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) h x)) ∧
          {x | x ∈ U ∧ h x = 0} = C.slimMap ⁻¹' {y} ∧
          C.slimPiece K₃.carrier ∩ U = {x | x ∈ U ∧ h x ≤ 0} ∧
          ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
            (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
              Set ↥(interior C.zeroUnion)ᶜ)) ∩ U = {x | x ∈ U ∧ 0 ≤ h x}) ∧
        ((∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0} y,
            range F₀.emb = C.slimMap ⁻¹' {y}) ∨
          (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus y,
            range F₀.emb = C.slimMap ⁻¹' {y})) := by
  obtain ⟨K₃, D₃, hD, hKs, hKF, hDreg, -⟩ := C.exists_compact_slim_base_and_interior_domain hεr
  obtain ⟨hSD, -⟩ := C.slim_piece_facts hεr K₃ D₃ hD hKs hKF hDreg
  refine ⟨K₃, D₃, hD, hSD, fun k y hyk hyC => ⟨?_, ?_⟩⟩
  · obtain ⟨U, h, hUo, hfU, hUM, hUE, hh, hsurj, hlev, hside⟩ :=
      C.slim_free_end_tube hεr D₃ ⟨k, hyk⟩ hyC
    have hS : C.slimPiece K₃.carrier ∩ U = {x | x ∈ U ∧ h x ≤ 0} := by
      rw [hSD, inter_comm]
      exact hside
    exact ⟨U, h, hUo, hfU, hUM, hUE, hh, hsurj, hlev, hS,
      free_end hUo hUM hh hsurj hS⟩
  · have hyD : y ∈ D₃.carrier := by
      rw [D₃.carrier_eq]
      rcases hyk with rfl | rfl
      · exact Or.inl (mem_iUnion.mpr ⟨k, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
      · exact Or.inl (mem_iUnion.mpr ⟨k, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
    rcases C.standard_whole_fibre hK (D₃.subset_base hyD) with h | h
    · obtain ⟨F₀⟩ := h
      exact Or.inl ⟨F₀, F₀.range_eq⟩
    · obtain ⟨F₀⟩ := h
      exact Or.inr ⟨F₀, F₀.range_eq⟩

end Final

end StageChainWithAdjustmentBound

section Consumer

theorem free_end_faces {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (C : StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) (hK : 5 ≤ K) :
    ∃ K₃ D₃ : SmoothCompactOneDomain C.slimBs,
      D₃.carrier = K₃.carrier ∩ C.slimC3 ∧
      ∀ (k : Fin D₃.m) (y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (y = D₃.arc k 0 ∨ y = D₃.arc k 1) →
        y ∈ Subtype.val '' interior (Subtype.val ⁻¹' C.slimC3 : Set C.slimBs) →
        (∀ x ∈ C.slimMap ⁻¹' {y}, ∃ (U : Set X) (h : X → ℝ), IsOpen U ∧ x ∈ U ∧
          ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ h U ∧
          (∀ z ∈ U, h z = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) h z ≠ 0) ∧
          ((interior C.zeroUnion)ᶜ \ Subtype.val '' interior
            (Subtype.val ⁻¹' C.slimPiece K₃.carrier :
              Set ↥(interior C.zeroUnion)ᶜ)) ∩ U = {z | z ∈ U ∧ 0 ≤ h z}) ∧
        ((∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion (𝓡 2) ClosureSphere.{0} y,
            range F₀.emb = C.slimMap ⁻¹' {y}) ∨
          (∃ F₀ : StandardWholeSurfaceFibre C.slimSubmersion torusModel Torus y,
            range F₀.emb = C.slimMap ⁻¹' {y})) := by
  obtain ⟨K₃, D₃, hD, -, hall⟩ := C.free_end_faces hεr hK
  refine ⟨K₃, D₃, hD, fun k y hyk hyC => ?_⟩
  obtain ⟨⟨U, h, hUo, hfU, -, -, hh, hsurj, -, -, hM₂⟩, hfib⟩ := hall k y hyk hyC
  refine ⟨fun x hx => ⟨U, h, hUo, hfU hx, hh, fun z hz _ => ?_, hM₂⟩, hfib⟩
  intro h0
  let w : ℝ := 1
  obtain ⟨v, hv⟩ := hsurj z hz w
  rw [h0, zero_apply] at hv
  have h01 : (0 : ℝ) = 1 := hv
  exact zero_ne_one h01

end Consumer

end DifferentialGeometry.Geometry.Collapse
