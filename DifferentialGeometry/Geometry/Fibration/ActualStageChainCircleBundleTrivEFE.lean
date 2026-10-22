import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf07Row
import DifferentialGeometry.Geometry.Fibration.ActualStageChainGaf07Trivial
import DifferentialGeometry.Topology.Ehresmann.CircleBundleTrivializationEFE

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis DifferentialGeometry.Topology.Ehresmann

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

namespace Gaf02ChainEJA

variable {P : LocalChartPacketsC14 X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}

theorem gaf07_circle_trivial_circle_EFE (C : Gaf02ChainEJA P Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (i : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∃ hmaps : ∀ p ∈ {p | p ∈ gaf07CircleY_GAFC P.toLocalChartPackets i ∧
        ‖C.toChain.gaf07CircleCoord_GAFC i p‖ < 4},
        C.toChain.gaf07CircleCoord_GAFC i p ∈ ball (0 : ℝ²) 4,
      let fW : (⟨_, C.toChain.isOpen_gaf07CircleChartSource_GAFD i⟩ : TopologicalSpace.Opens X) →
          (⟨ball (0 : ℝ²) 4, isOpen_ball⟩ : TopologicalSpace.Opens ℝ²) :=
        fun x => ⟨C.toChain.gaf07CircleCoord_GAFC i x, hmaps x x.2⟩
      ∀ y, ∃ (Q : TopologicalSpace.Opens (⟨ball (0 : ℝ²) 4, isOpen_ball⟩ :
          TopologicalSpace.Opens ℝ²)) (hQ : IsOpen (fW ⁻¹' Q)), y ∈ Q ∧
        ∃ Ψ : Diffeomorph 𝓘(ℝ, E3) ((𝓡 2).prod (𝓡 1))
          (⟨fW ⁻¹' Q, hQ⟩ : TopologicalSpace.Opens (⟨_, C.toChain.isOpen_gaf07CircleChartSource_GAFD i⟩
            : TopologicalSpace.Opens X)) (Q × Circle) ∞,
        ∀ x, (Ψ x).1.1 = fW x.1 := by
  obtain ⟨hmaps, hchart⟩ := C.toChain.gaf07_circle_chart_map_GAFD C.c_two_lt hβ hd i
  have hsm := hchart.1
  have hpr := hchart.2.1
  have hreg := hchart.2.2.2
  refine ⟨hmaps, fun y => ?_⟩
  have h7 := (C.gaf07_circle_row_GAFD hβ hd).2.2.2.2.2.2.1
  have hpiece := C.toGaf02ChainE.gaf07_circle_piece_GAFD C.c_two_lt hβ hd i
  have hconn : ∀ y' : (⟨ball (0 : ℝ²) 4, isOpen_ball⟩ : TopologicalSpace.Opens ℝ²),
      IsConnected {x : (⟨_, C.toChain.isOpen_gaf07CircleChartSource_GAFD i⟩ :
        TopologicalSpace.Opens X) | (⟨C.toChain.gaf07CircleCoord_GAFC i x, hmaps x x.2⟩ :
          (⟨ball (0 : ℝ²) 4, isOpen_ball⟩ : TopologicalSpace.Opens ℝ²)) = y'} := by
    intro y'
    obtain ⟨w, hw, hwy⟩ := hpiece.2.surjOn (mem_ball_zero_iff.mpr (mem_ball_zero_iff.mp y'.2))
    have hw1 : w ∈ C.toChain.finalBase_BAS 0 := hw.1
    have hfibre := h7 w hw1 i hw.2.1 hw.2.2
    have hfib := hfibre.2.1
    have hcon := hfibre.2.2.2.1
    have himg : Subtype.val '' {x : (⟨_, C.toChain.isOpen_gaf07CircleChartSource_GAFD i⟩ :
        TopologicalSpace.Opens X) | (⟨C.toChain.gaf07CircleCoord_GAFC i x, hmaps x x.2⟩ :
          (⟨ball (0 : ℝ²) 4, isOpen_ball⟩ : TopologicalSpace.Opens ℝ²)) = y'} =
        (fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.toChain.E p)) ⁻¹'
          {w} := by
      rw [hfib]
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hgx : C.toChain.gaf07CircleCoord_GAFC i x.1 = y'.1 := congrArg Subtype.val hx
        exact ⟨x.2.1, by rw [hgx, ← hwy]; rfl⟩
      · rintro ⟨hY, hg⟩
        have hg' : C.toChain.gaf07CircleCoord_GAFC i p = y'.1 := by rw [hg, ← hwy]; rfl
        have hn : ‖C.toChain.gaf07CircleCoord_GAFC i p‖ < 4 := by
          rw [hg']
          exact mem_ball_zero_iff.mp y'.2
        exact ⟨⟨p, hY, hn⟩, Subtype.ext hg', rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨p, hp⟩ := hcon.nonempty
      rw [← himg] at hp
      obtain ⟨x, hx, -⟩ := hp
      exact ⟨x, hx⟩
    · exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp (himg ▸ hcon.isPreconnected)
  have : LocallyCompactSpace
      (⟨_, C.toChain.isOpen_gaf07CircleChartSource_GAFD i⟩ : TopologicalSpace.Opens X) :=
    (C.toChain.isOpen_gaf07CircleChartSource_GAFD i).locallyCompactSpace
  have hdim : Module.finrank ℝ E3 = Module.finrank ℝ ℝ² + 1 := by
    simp only [finrank_euclideanSpace_fin]
  obtain ⟨Q, hy, Ψ, hΨ⟩ := exists_circle_trivialization_of_proper_submersion_EFE _ hsm hpr hreg
    hdim hconn y
  exact ⟨Q, Q.isOpen.preimage hsm.continuous, hy, Ψ, hΨ⟩

end Gaf02ChainEJA

namespace Gaf02Chain

variable {P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr
    e T V} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_cbase_isCompact_EFE (C : Gaf02Chain P Kj Ξ Γ S eg c cw) {M₃ : Set X}
    (hM₃ : IsClosed M₃) :
    IsCompact ((fun p => (gafStageQ P.toLocalChartFamily P.zero 0).starProjection (C.E p)) '' M₃) :=
  (hM₃.isCompact).image ((gafStageQ P.toLocalChartFamily P.zero 0).starProjection.continuous.comp
    C.stage_smooth.2.2.continuous)

end Gaf02Chain

namespace Gaf02ChainEJA

theorem gaf07_circle_trivial_circle_C14Z_EFE {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    (PZ : LocalChartPacketsC14Z X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : Gaf02ChainEJA PZ.toLocalChartPacketsC14D.toLocalChartPacketsC14 Kj Ξ Γ S eg c cw cadj)
    (hβ : β 2 ≤ 1 / 10000000) (hd : γ + β 2 < 1 / 10)
    (i : PZ.toLocalChartFamily.circle.finite_centres.toFinset) :
    type_of% (Gaf02ChainEJA.gaf07_circle_trivial_circle_EFE C hβ hd i) :=
  by exact C.gaf07_circle_trivial_circle_EFE hβ hd i

end Gaf02ChainEJA

end DifferentialGeometry.Geometry.Collapse
