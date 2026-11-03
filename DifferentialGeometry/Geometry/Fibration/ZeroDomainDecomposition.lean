module

public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroRatio
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ZeroDomainsOfExits

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition (pieceBoundary)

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

theorem StageChainWithPlanes.exists_zero_domain_definers
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2) :
    ∃ (Ψ : P.zero.finite_centres.toFinset → X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X)
      (F : P.zero.finite_centres.toFinset → X → ℝ) (N : P.zero.finite_centres.toFinset → Set X),
      (∀ k, Ψ k '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      (∀ k k', k ≠ k' → Disjoint (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
        (zspDomain P.toLocalChartFamily P.zero k' Ĉ.E)) ∧
      (∀ k, IsOpen (N k)) ∧ (∀ k, ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (F k)) ∧
      (∀ k x, F k x = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (F k) x ≠ 0) ∧
      (∀ k, {x | F k x ≤ 0} = zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      (∀ k, {x | F k x = 0} = frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)) ∧
      (∀ k, {x | F k x = 0} ⊆ N k) ∧
      (∀ k, {x | F k x = 0} = zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
      (∀ k, zspFace P.toLocalChartFamily P.zero k Ĉ.E ⊆ N k) ∧
      (∀ k, ∀ z ∈ N k, F k z = ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) := by
  have hd : ∀ k : P.zero.finite_centres.toFinset, ∃ Ψ : X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X,
      Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E := fun k => by
    obtain ⟨-, ⟨Ψ, h1, -⟩, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
    exact ⟨Ψ, h1⟩
  have hf : ∀ k : P.zero.finite_centres.toFinset, ∃ (F : X → ℝ) (N : Set X), IsOpen N ∧
      zspFace P.toLocalChartFamily P.zero k Ĉ.E ⊆ N ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ F ∧
      (∀ z ∈ N, F z = ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) ∧
      {z | F z ≤ 0} = zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      {z | F z = 0} = zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
      ∀ x, F x = 0 → mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) F x ≠ 0 := fun k => by
    obtain ⟨F, N, hN, hFN, -, hFs, hFeq, hle, hz, hreg⟩ := Ĉ.global_ratio hεr k
    exact ⟨F, N, hN, hFN, hFs, hFeq, hle, hz, hreg⟩
  choose Ψ hΨ using hd
  choose F N hN hFN hFs hFeq hle hz hreg using hf
  refine ⟨Ψ, F, N, hΨ, fun k k' hkk => Ĉ.disjoint hεr hkk, hN, hFs, hreg, hle,
    fun k => ?_, fun k => ?_, hz, hFN, hFeq⟩
  · rw [hz k]
    exact (Ĉ.zeroDomain_isCompact_and_defined hεr k).2.2.1.symm
  · rw [hz k]
    exact hFN k

universe u

theorem StageChainWithPlanes.zeroDomains_of_zero_exits
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    {W : CompactCarrier.{u}} (φ : X ≃ₘ⟮𝓘(ℝ, E3), W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅)
    (Q : ∀ k : P.zero.finite_centres.toFinset, SelectedSmoothCore.{u, 0}
      {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5}) :
    ∃ (D : ZeroDomains W) (κ : Fin D.count ≃ P.zero.finite_centres.toFinset),
      D.count = Fintype.card P.zero.finite_centres.toFinset ∧ ∀ j : Fin D.count,
        range (D.piece j).map = φ '' zspDomain P.toLocalChartFamily P.zero (κ j) Ĉ.E ∧
        pieceBoundary (D.piece j) = φ '' zspFace P.toLocalChartFamily P.zero (κ j) Ĉ.E ∧
        (∃ N : Set X, IsOpen N ∧ zspFace P.toLocalChartFamily P.zero (κ j) Ĉ.E ⊆ N ∧
          (D.near j : Set W.Carrier) = φ '' N ∧
          ∀ z ∈ N, D.ratio j (φ z) =
            ((Ĉ.E z (.inr (.inr (.inr (.inl (κ j)))))).fst : ℝ²) 0 /
              (Ĉ.E z (.inr (.inr (.inr (.inl (κ j)))))).snd - 2 / 5) ∧
        ((D.model j).isRight = true ↔ (Q (κ j)).IsClosed) := by
  obtain ⟨Ψ, F, N, hΨ, hdisj, hN, hFs, hreg, hle, hfr, hzn, hzf, hFN, hFeq⟩ :=
    Ĉ.exists_zero_domain_definers hεr
  refine ⟨zeroDomainsOfExits (ι := P.zero.finite_centres.toFinset) φ hW Q Ψ
    (fun k => zspDomain P.toLocalChartFamily P.zero k Ĉ.E) N F hΨ hdisj hN hFs hreg hle hfr
    hzn, finEquivOfFintype _, rfl, fun j => ⟨?_, ?_, ⟨N (finEquivOfFintype _ j), hN _, hFN _, rfl, fun z hz => ?_⟩, ?_⟩⟩
  · exact zeroDomainsOfExits_range φ hW Q Ψ _ N F hΨ hdisj hN hFs hreg hle hfr hzn j
  · refine ((zeroDomainsOfExits φ hW Q Ψ _ N F hΨ hdisj hN hFs hreg hle hfr
      hzn).boundary_eq j).trans ?_
    exact (preimage_symm φ (F (finEquivOfFintype _ j)) {0}).trans
      (congrArg (fun A => φ '' A) (hzf (finEquivOfFintype _ j)))
  · change F (finEquivOfFintype _ j) (φ.symm (φ z)) = _
    rw [φ.symm_apply_apply]
    exact hFeq _ z hz
  · exact SelectedSmoothCore.model_isRight_iff (Q := Q (finEquivOfFintype _ j)) _ _

end DifferentialGeometry.Geometry.Collapse
