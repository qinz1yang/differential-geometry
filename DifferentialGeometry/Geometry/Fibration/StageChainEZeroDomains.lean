module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyZeroSublevelFace
public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroBlock
public import DifferentialGeometry.Geometry.Fibration.ZeroDomainIsotopy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis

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

theorem StageChainWithPlanes.inputs
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞ Ĉ.E ∧
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∞
      (cgpGlobalMap P.toLocalChartFamily P.zero) ∧
    200 * c 2 / T < 1 / 1000 ∧
    (∀ (k : P.zero.finite_centres.toFinset) p, ‖Ĉ.E p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap P.toLocalChartFamily P.zero p (.inr (.inr (.inr (.inl k))))‖ <
      200 * c 2 / T * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
    (∃ Hd : ℝ, Hd < 1 / 100 ∧ ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) Ĉ.E p W -
        mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W)) ∧
    e < 1 / 40 := by
  rcases Ĉ.toChain with ⟨hstd, hnum, -, -, -, -, -, -, -⟩
  obtain ⟨-, hΔ, -, -, -, -, he, hT, -⟩ := hstd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc2, -⟩ := hnum
  obtain ⟨Hd, hHd, hder⟩ := Ĉ.toChain.stage_derivative_lt.2.2
  have hT0 : 0 < T := by nlinarith
  refine ⟨Ĉ.toChain.stage_smooth.2.2, Ĉ.toChain.globalMap_smooth, ?_,
    fun k p => (Ĉ.zeroBlock_stageOutput_close_of_chain k p).2.2.1, ⟨Hd, by linarith, hder⟩, he⟩
  rw [div_lt_iff₀ hT0]
  nlinarith

theorem StageChainWithPlanes.zeroDomain_isCompact_and_defined
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    (k : P.zero.finite_centres.toFinset) :
    IsCompact (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    (∃ Ψ : X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X,
      Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
      Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
    frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) =
      zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
    closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        ((381 / 1000 - e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
      interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
      ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        ((402 / 1000 + e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
    (∀ z ∈ zspFace P.toLocalChartFamily P.zero k Ĉ.E,
      |(P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z - 2 / 5| < 1 / 500) ∧
    ∃ O : Set X, IsOpen O ∧ zspFace P.toLocalChartFamily P.zero k Ĉ.E ⊆ O ∧
      (∀ z ∈ O, 99 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
          (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd ∧
        ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
          (fun y => ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ∧
        (z ∈ zspDomain P.toLocalChartFamily P.zero k Ĉ.E ↔
          ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
            (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 ≤ 0)) ∧
      ∀ z ∈ zspFace P.toLocalChartFamily P.zero k Ĉ.E, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
        (fun y => ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ≠ 0 := by
  obtain ⟨hf, hF, hδ₀, hZE, ⟨Hd, hHd, hder⟩, he⟩ := Ĉ.inputs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := exists_zero_domain_diffeomorphism P.toLocalChartFamily P.zero k Ĉ.E hf hF
    hδ₀ (hZE k) hHd hder hεr he
  exact ⟨h1, h2, h3, h4, h5, h6, zsp_defining P.toLocalChartFamily P.zero k Ĉ.E hf hF hδ₀
    (hZE k) hHd hder hεr he⟩

theorem StageChainWithPlanes.zeroDomain_radius_bounds
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000)
    (k : P.zero.finite_centres.toFinset) :
    closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        (38 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
      interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
      ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        (42 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) := by
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨-, -, -, h4, h5, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
  exact ⟨(_root_.Metric.closedBall_subset_closedBall (by nlinarith)).trans h4,
    h5.trans (_root_.Metric.ball_subset_ball (by nlinarith))⟩

theorem StageChainWithPlanes.disjoint
    {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz} (Ĉ : StageChainWithPlanes P Kj Ξ Γ S eg c cw) (hεr : εr < 1 / 2)
    {k k' : P.zero.finite_centres.toFinset} (hkk : k ≠ k') :
    Disjoint (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
      (zspDomain P.toLocalChartFamily P.zero k' Ĉ.E) := by
  rcases Ĉ.toChain with ⟨hstd, -, -, -, -, -, -, -, -⟩
  obtain ⟨-, -, -, -, -, -, he, -⟩ := hstd
  have hsub : ∀ j : P.zero.finite_centres.toFinset,
      zspDomain P.toLocalChartFamily P.zero j Ĉ.E ⊆
        ball j.1 (P.zero.zero j.1 ((Set.Finite.mem_toFinset _).mp j.2)).radius := fun j => by
    have hR := (P.zero.zero j.1 ((Set.Finite.mem_toFinset _).mp j.2)).radius_pos
    obtain ⟨-, -, -, -, h5, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr j
    intro z hz
    have h6 := h5 hz
    rw [mem_ball] at h6 ⊢
    rw [P.zero.zero_center j.1 ((Set.Finite.mem_toFinset _).mp j.2)] at h6
    nlinarith
  have hne : k.1 ≠ k'.1 := fun h => hkk (Subtype.ext h)
  exact (P.zero.disjoint k.1 _ k'.1 _ hne).mono (hsub k) (hsub k')

section Final

variable {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem StageChainWithPlanes.zeroDomain_types
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) (k : P.zero.finite_centres.toFinset) :
    (CompactModelSublevel oM (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
      PointSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
      CircleSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
      ProjectiveSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
      KleinSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5}) ∧
    Nonempty (zspDomain P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ
      {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5}) ∧
    ((zspFace P.toLocalChartFamily P.zero k Ĉ.E = ∅ ∧
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E = univ) ∨
      Nonempty (zspFace P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ Metric.sphere (0 : E3) 1) ∨
      Nonempty (zspFace P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ
        (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) ∧
    ((zspFace P.toLocalChartFamily P.zero k Ĉ.E).Nonempty →
      IsCompact (zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
      IsConnected (zspFace P.toLocalChartFamily P.zero k Ĉ.E)) := by
  have hk := (Set.Finite.mem_toFinset _).mp k.2
  have ha : (2 / 5 : ℝ) ∈ Icc (1 / 5 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨-, ⟨Ψ, hΨ1, hΨ2⟩, -⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
  have hface : ∀ s : Set X, Nonempty (s ≃ₜ Ψ '' s) := fun s => ⟨Ψ.toHomeomorph.image s⟩
  refine ⟨P.zero_sublevel_types k.1 hk (2 / 5) ha, ?_, ?_, fun hne => ?_⟩
  · obtain ⟨h⟩ := hface {x | (P.zero.zero k.1 hk).radial x ≤ 2 / 5}
    exact ⟨((Homeomorph.setCongr hΨ1).symm.trans h.symm)⟩
  · obtain ⟨h⟩ := hface {x | (P.zero.zero k.1 hk).radial x = 2 / 5}
    have h' := (Homeomorph.setCongr hΨ2).symm.trans h.symm
    rcases P.zero_face_type hk ha with ⟨hu, he⟩ | ⟨⟨e1⟩⟩ | ⟨⟨e1⟩⟩
    · refine Or.inl ⟨?_, ?_⟩
      · rw [← hΨ2, he, image_empty]
      · rw [← hΨ1, hu]
        exact image_univ_of_surjective (f := (Ψ : X → X)) Ψ.surjective
    · exact Or.inr (Or.inl ⟨h'.trans e1⟩)
    · exact Or.inr (Or.inr ⟨h'.trans e1⟩)
  · have hne' : {x | (P.zero.zero k.1 hk).radial x = 2 / 5}.Nonempty := by
      rw [← hΨ2] at hne
      exact hne.of_image
    obtain ⟨hc, hcon, -⟩ := P.zero_face_connected hk ha hne'
    rw [← hΨ2]
    exact ⟨hc.image Ψ.continuous, hcon.image _ Ψ.continuous.continuousOn⟩

theorem StageChainWithPlanes.zeroDomain_row
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) :
    (∀ k : P.zero.finite_centres.toFinset,
      IsCompact (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      (∃ Ψ : X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X,
        Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
        Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
          zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
      frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) =
        zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
      closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          ((381 / 1000 - e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
        interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
        ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          ((402 / 1000 + e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
      (∃ O : Set X, IsOpen O ∧ zspFace P.toLocalChartFamily P.zero k Ĉ.E ⊆ O ∧
        (∀ z ∈ O, 99 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
            (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd ∧
          ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
            (fun y => ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
              (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ∧
          (z ∈ zspDomain P.toLocalChartFamily P.zero k Ĉ.E ↔
            ((Ĉ.E z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
              (Ĉ.E z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 ≤ 0)) ∧
        ∀ z ∈ zspFace P.toLocalChartFamily P.zero k Ĉ.E, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
          (fun y => ((Ĉ.E y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
            (Ĉ.E y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ≠ 0) ∧
      (CompactModelSublevel oM (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
        PointSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
        CircleSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
        ProjectiveSoulCoreSublevel
          (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5} ∨
        KleinSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5}) ∧
      Nonempty (zspDomain P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ
        {x | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ≤ 2 / 5}) ∧
      ((zspFace P.toLocalChartFamily P.zero k Ĉ.E = ∅ ∧
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E = univ) ∨
        Nonempty (zspFace P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ Metric.sphere (0 : E3) 1) ∨
        Nonempty (zspFace P.toLocalChartFamily P.zero k Ĉ.E ≃ₜ
          (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))) ∧
      ((zspFace P.toLocalChartFamily P.zero k Ĉ.E).Nonempty →
        IsCompact (zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
        IsConnected (zspFace P.toLocalChartFamily P.zero k Ĉ.E))) ∧
    (∀ k k' : P.zero.finite_centres.toFinset, k ≠ k' →
      Disjoint (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
        (zspDomain P.toLocalChartFamily P.zero k' Ĉ.E)) ∧
    (e ≤ 1 / 1000 → ∀ k : P.zero.finite_centres.toFinset,
      closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          (38 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
        interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
        ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          (42 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)) := by
  refine ⟨fun k => ?_, fun k k' hkk => Ĉ.disjoint hεr hkk,
    fun he k => Ĉ.zeroDomain_radius_bounds hεr he k⟩
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := Ĉ.zeroDomain_isCompact_and_defined hεr k
  exact ⟨h1, h2, h3, h4, h5, h7, Ĉ.zeroDomain_types hεr k⟩

theorem removed_region
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) :
    IsCompact (⋃ k : P.zero.finite_centres.toFinset,
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
    IsCompact ((⋃ k : P.zero.finite_centres.toFinset,
      interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ) ∧
    (∀ k : P.zero.finite_centres.toFinset,
      closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          ((381 / 1000 - e) * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
        interior (⋃ k : P.zero.finite_centres.toFinset,
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E)) ∧
    ∀ k k' : P.zero.finite_centres.toFinset, k ≠ k' →
      Disjoint (zspFace P.toLocalChartFamily P.zero k Ĉ.E)
        (zspFace P.toLocalChartFamily P.zero k' Ĉ.E) := by
  obtain ⟨hrow, hdisj, -⟩ := Ĉ.zeroDomain_row hεr
  refine ⟨isCompact_iUnion fun k => (hrow k).1,
    (isOpen_iUnion fun k => isOpen_interior).isClosed_compl.isCompact, fun k => ?_,
    fun k k' hkk => ?_⟩
  · exact (hrow k).2.2.2.1.trans (interior_mono (subset_iUnion (fun k =>
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E) k))
  · rw [← (hrow k).2.2.1, ← (hrow k').2.2.1]
    exact (hdisj k k' hkk).mono ((hrow k).1.isClosed.frontier_subset)
      ((hrow k').1.isClosed.frontier_subset)

end Final

end DifferentialGeometry.Geometry.Collapse
