import DifferentialGeometry.Geometry.Collapse.StaticRegisterV4ChainExports74
import DifferentialGeometry.Geometry.Fibration.ActualStageChainSlimZeroFaces

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

namespace Gaf02ChainEJA

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3} {cadj : ℝ}
  {P : LocalChartPacketsC14Z X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz oM}

theorem slim_zero_end_fibre74
    (C : Gaf02ChainEJA P.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw cadj)
    (hεr : εr < 1 / 2) {y : BlockSpace (fun _ : CGPTag P.toLocalChartFamily P.zero => ℝ²)}
    (hy : y ∈ C.slimFacePoints_ZSP35) :
    ∃ k : P.zero.finite_centres.toFinset, C.slimMap_ZSP35 ⁻¹' {y} =
      frontier (zspDomain_ZSP35 P.toLocalChartFamily P.zero k C.E) := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp hy
  obtain ⟨p, ⟨hpF, hpU⟩, rfl⟩ := hk
  exact ⟨k, C.zsp03_slim_face_fibre_ZSP35 hεr k hpF hpU⟩

end Gaf02ChainEJA

section Kernel

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {Zr : ZeroDomains W}
  {Cu : CuspCores W E}

theorem exists_zeroFace_of_preconnected74 (i : Fin Zr.count) {s : Set W.Carrier}
    (hs : IsPreconnected s) (hne : s.Nonempty) (h : s = pieceBoundary (Zr.piece i)) :
    ∃ F : NeighbourFace Zr Cu, s = neighbourSet F := by
  have hemb : Topology.IsClosedEmbedding (Zr.piece i).map :=
    (Zr.piece i).continuous_map.isClosedEmbedding (Zr.piece i).injective
  have hB : IsPreconnected ((𝓡∂ 3).boundary (Zr.piece i).Piece) :=
    hemb.isInducing.isPreconnected_image.mp (by rw [← pieceBoundary]; rw [← h]; exact hs)
  obtain ⟨x, hx⟩ : ((𝓡∂ 3).boundary (Zr.piece i).Piece).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    rw [h] at hz
    obtain ⟨x, hx, -⟩ := hz
    exact ⟨x, hx⟩
  refine ⟨Sum.inl ⟨i, ActualComponent.of hx⟩, ?_⟩
  change s = (Zr.piece i).map '' connectedComponentIn _ x
  rw [hB.connectedComponentIn hx, h]
  rfl

end Kernel

namespace ClosedChainEZRowsSource_RGC

variable {K : ℕ} {T : ClosedThresholdsV4 (earlyDataSharedV4 K)}
  {R : ClosedRegisterV4 (earlyDataSharedV4 K) T} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier} {M : ClosedModel W g} {δ εr Λz : ℝ}

theorem zero_end_face74 (S : ClosedChainEZRowsSource_RGC K R M δ εr Λz)
    (zero : ZSP02SmoothExit74 S) {n : ℕ} {E : BoundaryTori W n} {Cu : CuspCores W E}
    (hεr : εr < 1 / 2) {y : ClosedBlock74 S} (hy : y ∈ S.chain.slimFacePoints_ZSP35)
    (hs : IsPreconnected (M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹' {y})))
    (hne : (M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹' {y})).Nonempty) :
    ∃ F : NeighbourFace zero.rows Cu,
      M.ψ '' (S.chain.slimMap_ZSP35 ⁻¹' {y}) = neighbourSet F := by
  obtain ⟨k, hk⟩ := S.chain.slim_zero_end_fibre74 hεr hy
  obtain ⟨σ, hσ⟩ := zero.link
  obtain ⟨-, hbd, -⟩ := hσ (σ.symm k)
  rw [σ.apply_symm_apply] at hbd
  refine exists_zeroFace_of_preconnected74 (σ.symm k) hs hne ?_
  rw [hbd, hk]
  rfl

end ClosedChainEZRowsSource_RGC

end DifferentialGeometry.Geometry.Collapse
