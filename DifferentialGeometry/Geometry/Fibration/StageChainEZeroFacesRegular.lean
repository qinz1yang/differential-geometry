module

public import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.ParamDiffeomorphism
public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroFacesStandard

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem LocalChartFamilyWithZeroSublevelTypes.zero_face_model_boundary
    (P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM) {c : X} (hc : c ∈ P.zero.centres) {a : ℝ} (ha : a ∈ Icc (1 / 5 : ℝ) 2) :
    {x | (P.zero.zero c hc).radial x ≤ a} = univ ∨
    ∃ Ψ : PartialDiffeomorph I3 I3 X (P.N (P.zero.zero c hc).model) ∞,
      ∃ r : P.N (P.zero.zero c hc).model → ℝ, ∃ T₀ : ℝ, 0 < T₀ ∧ Continuous r ∧
        {x | (P.zero.zero c hc).radial x ≤ a} ⊆ Ψ.source ∧
        Ψ '' {x | (P.zero.zero c hc).radial x ≤ a} = {y | r y ≤ T₀} ∧
        Ψ '' {x | (P.zero.zero c hc).radial x = a} = {y | r y = T₀} := by
  have hfr := (P.zero_sublevel_regular hc ha).1
  have hA := P.isClosed_zero_sublevel hc a
  rcases P.zero_sublevel_types c hc a ha with h | h | h | h | h
  · exact Or.inl h.1
  all_goals right
  · obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hAs, hΨA, hfA, -⟩ :=
      h.frontier_model_boundary hA
    exact ⟨Ψ, _, T₀, hT₀, DifferentialGeometry.Topology.VectorBundle.continuous_discCoreRadius D,
      hAs, hΨA, hfr ▸ hfA⟩
  · obtain ⟨F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀, hT₀, Ψ, hAs, hΨA, hfA, -⟩ :=
      h.frontier_model_boundary hA
    exact ⟨Ψ, _, T₀, hT₀, DifferentialGeometry.Topology.VectorBundle.continuous_discCoreRadius D,
      hAs, hΨA, hfr ▸ hfA⟩
  · obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀,
      hT₀, Ψ, hAs, hΨA, hfA, -⟩ := h.frontier_model_boundary hA
    exact ⟨Ψ, _, T₀, hT₀, DifferentialGeometry.Topology.VectorBundle.continuous_discCoreRadius D,
      hAs, hΨA, hfr ▸ hfA⟩
  · obtain ⟨B, k1, k2, k3, k4, k5, k6, F, i1, i2, i3, V, j1, j2, j3, j4, j5, j6, j7, D, hd, T₀,
      hT₀, Ψ, hAs, hΨA, hfA, -⟩ := h.frontier_model_boundary hA
    exact ⟨Ψ, _, T₀, hT₀, DifferentialGeometry.Topology.VectorBundle.continuous_discCoreRadius D,
      hAs, hΨA, hfr ▸ hfA⟩

theorem StageChainWithPlanes.defining_global
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    (k : P.zero.finite_centres.toFinset) :
    ∃ (hH : ContMDiff I3 𝓘(ℝ,
        ℝ) ∞ (fun z => (zspPsi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp
            k.2)).radial z) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))))
      (hreg : ∀ x, (zspPsi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E x) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x)) = 2 / 5 →
        Surjective (mfderiv I3 𝓘(ℝ,
            ℝ) (fun z => (zspPsi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp
                k.2)).radial z) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) x)),
      {z | (zspPsi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) ≤ 2 / 5} =
                  zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      {z | (zspPsi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) = 2 / 5} =
                  zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
      (∀ f : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) I3 ∞ f →
        range f = zspFace P.toLocalChartFamily P.zero k Ĉ.E →
          letI := regularFiberChartedSpace (fun z => (zspPsi ((P.zero.zero k.1
              ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) (2 / 5) hH hreg
          ∃ Θ : Diffeomorph (𝓡 2) 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)
            DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} {z : X // (zspPsi ((P.zero.zero k.1
                ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) = 2 / 5} ∞,
            ∀ t, (Θ t).val = f t) ∧
      (∀ f : Topology.Torus → X, IsSmoothEmbedding torusModel I3 ∞ f →
        range f = zspFace P.toLocalChartFamily P.zero k Ĉ.E →
          letI := regularFiberChartedSpace (fun z => (zspPsi ((P.zero.zero k.1
              ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) (2 / 5) hH hreg
          ∃ Θ : Diffeomorph torusModel 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ)
            Topology.Torus {z : X // (zspPsi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp
                k.2)).radial z) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) = 2 / 5} ∞,
            ∀ t, (Θ t).val = f t) := by
  obtain ⟨hf, hF, hδ₀, hZE, ⟨Hd, hHd, hder⟩, he⟩ := Ĉ.inputs
  have hH := (contMDiff_zspH0 P.zero k).add
    (contMDiff_zspK P.toLocalChartFamily P.zero k Ĉ.E hf)
  have heq := funext (fun z : X =>
    congrArg
      (fun r : ℝ =>
        zspPsi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) + r)
      (one_mul (zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
        (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E z) + 2 / 5 -
          (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))))
  have hreg := fun (x : X)
      (hx : (zspPsi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) +
          zspChi ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) *
            (zeroBlockRadialFunctional P.toLocalChartFamily P.zero k (Ĉ.E x) + 2 / 5 -
              (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x)) = 2 / 5) => by
    have h1 := zsp_level_transversal P.toLocalChartFamily P.zero k Ĉ.E hf hF hδ₀ (hZE k)
      hHd hder hεr (τ := 1) ⟨zero_le_one, le_rfl⟩ (p := x) (by rw [one_mul]; exact hx)
    exact Eq.mp
      (congrArg (fun F : X → ℝ => Surjective (mfderiv I3 𝓘(ℝ, ℝ) F x)) heq) h1
  obtain ⟨hsub, hlev⟩ := zsp_sublevel_eq P.toLocalChartFamily P.zero k Ĉ.E hδ₀ (hZE k) he
  have hd2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) := by
    simp only [finrank_euclideanSpace_fin, Module.finrank_fin_fun, Module.finrank_self]
  have hdt : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) =
      Module.finrank ℝ (Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) := by
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun,
      Module.finrank_self]
  exact ⟨hH, hreg, hsub, hlev,
    fun f hfe hr =>
      DifferentialGeometry.Manifold.RegularLevel.regular_level_diffeomorph_of_embedding
        (I := I3) _ (2 / 5) hH hreg hfe (hr.trans hlev.symm)
        (hd2.trans (by simp only [Module.finrank_fin_fun])),
    fun f hfe hr =>
      DifferentialGeometry.Manifold.RegularLevel.regular_level_diffeomorph_of_embedding
        (I := I3) _ (2 / 5) hH hreg hfe (hr.trans hlev.symm)
        (hdt.trans (by simp only [Module.finrank_fin_fun]))⟩

theorem face_defining
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) :
    ((zspFace P.toLocalChartFamily P.zero k Ĉ.E = ∅ ∧
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E = univ) ∨
      (∃ f : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) I3 ∞ f ∧
        range f = zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∨
      (∃ f : Topology.Torus → X, IsSmoothEmbedding torusModel I3 ∞ f ∧
        range f = zspFace P.toLocalChartFamily P.zero k Ĉ.E)) ∧
    ∃ H : X → ℝ, ContMDiff I3 𝓘(ℝ, ℝ) ∞ H ∧
      {z | H z ≤ 2 / 5} = zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      {z | H z = 2 / 5} = zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
      ∀ x, H x = 2 / 5 → mfderiv I3 𝓘(ℝ, ℝ) H x ≠ 0 := by
  obtain ⟨hH, hreg, hsub, hlev, -, -⟩ := Ĉ.defining_global hεr k
  refine ⟨Ĉ.face_standard_param hεr k, _, hH, hsub, hlev, fun x hx h0 => ?_⟩
  obtain ⟨v, hv⟩ := hreg x hx 1
  rw [h0] at hv
  exact absurd (show (0 : ℝ) = 1 from hv) zero_ne_one

end DifferentialGeometry.Geometry.Collapse
