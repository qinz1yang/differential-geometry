module

public import DifferentialGeometry.Geometry.Fibration.StageChainEZeroFacesStandard
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

section Transport

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E3 M] [TopologicalSpace N]
  [ChartedSpace E3 N]

theorem partialDiffeomorph_image_diffeomorph (Ψ : M ≃ₘ⟮I3, I3⟯ M)
    (Ψ' : PartialDiffeomorph I3 I3 M N ∞) {A : Set M} (hA : A ⊆ Ψ'.source) :
    Ψ '' A ⊆ (Ψ.symm.toPartialDiffeomorph.trans Ψ').source ∧
      (Ψ.symm.toPartialDiffeomorph.trans Ψ') '' (Ψ '' A) = Ψ' '' A := by
  have hap : ∀ a, (Ψ.symm.toPartialDiffeomorph.trans Ψ') (Ψ a) = Ψ' a := fun a => by
    change Ψ' (Ψ.symm (Ψ a)) = Ψ' a
    rw [Ψ.symm_apply_apply]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    change Ψ.symm (Ψ a) ∈ Ψ'.source
    rw [Ψ.symm_apply_apply]
    exact hA ha
  · rw [image_image]
    exact image_congr fun a _ => hap a

theorem pointSoulCoreSublevel_image (Ψ : M ≃ₘ⟮I3, I3⟯ M) {A : Set M}
    (h : PointSoulCoreSublevel N A) : PointSoulCoreSublevel N (Ψ '' A) := by
  obtain ⟨F, i1, i2, i3, V, i4, i5, i6, i7, i8, i9, i10, D, hd, T₀, hT₀, Ψ', hs, hi, hr⟩ := h
  obtain ⟨hs', hi'⟩ := partialDiffeomorph_image_diffeomorph Ψ Ψ' hs
  exact ⟨F, i1, i2, i3, V, i4, i5, i6, i7, i8, i9, i10, D, hd, T₀, hT₀,
    Ψ.symm.toPartialDiffeomorph.trans Ψ', hs', hi'.trans hi, hr⟩

theorem circleSoulCoreSublevel_image (Ψ : M ≃ₘ⟮I3, I3⟯ M) {A : Set M}
    (h : CircleSoulCoreSublevel N A) : CircleSoulCoreSublevel N (Ψ '' A) := by
  obtain ⟨F, i1, i2, i3, V, i4, i5, i6, i7, i8, i9, i10, D, hd, T₀, hT₀, Ψ', hs, hi, hr⟩ := h
  obtain ⟨hs', hi'⟩ := partialDiffeomorph_image_diffeomorph Ψ Ψ' hs
  exact ⟨F, i1, i2, i3, V, i4, i5, i6, i7, i8, i9, i10, D, hd, T₀, hT₀,
    Ψ.symm.toPartialDiffeomorph.trans Ψ', hs', hi'.trans hi, hr⟩

theorem projectiveSoulCoreSublevel_image (Ψ : M ≃ₘ⟮I3, I3⟯ M) {A : Set M}
    (h : ProjectiveSoulCoreSublevel N A) : ProjectiveSoulCoreSublevel N (Ψ '' A) := by
  obtain ⟨B, j1, j2, j3, j4, j5, j6, F, i1, i2, i3, V, i4, i5, i6, i7, i8, i9, i10, D, hd, T₀,
    hT₀, Ψ', hs, hi, hr⟩ := h
  obtain ⟨hs', hi'⟩ := partialDiffeomorph_image_diffeomorph Ψ Ψ' hs
  exact ⟨B, j1, j2, j3, j4, j5, j6, F, i1, i2, i3, V, i4, i5, i6, i7, i8, i9, i10, D, hd, T₀,
    hT₀, Ψ.symm.toPartialDiffeomorph.trans Ψ', hs', hi'.trans hi, hr⟩

theorem kleinSoulCoreSublevel_image (Ψ : M ≃ₘ⟮I3, I3⟯ M) {A : Set M}
    (h : KleinSoulCoreSublevel N A) : KleinSoulCoreSublevel N (Ψ '' A) := by
  obtain ⟨B, j1, j2, j3, j4, j5, j6, F, i1, i2, i3, V, i4, i5, i6, i7, i8, i9, i10, D, hd, T₀,
    hT₀, Ψ', hs, hi, hr⟩ := h
  obtain ⟨hs', hi'⟩ := partialDiffeomorph_image_diffeomorph Ψ Ψ' hs
  exact ⟨B, j1, j2, j3, j4, j5, j6, F, i1, i2, i3, V, i4, i5, i6, i7, i8, i9, i10, D, hd, T₀,
    hT₀, Ψ.symm.toPartialDiffeomorph.trans Ψ', hs', hi'.trans hi, hr⟩

theorem compactModelSublevel_image [IsManifold I3 ∞ M] {oM : ManifoldOrientation I3 M 3}
    (Ψ : M ≃ₘ⟮I3, I3⟯ M) {A : Set M} (h : CompactModelSublevel oM N A) :
    CompactModelSublevel oM N (Ψ '' A) := by
  obtain ⟨hA, hrest⟩ := h
  refine ⟨?_, hrest⟩
  rw [hA]
  exact image_univ_of_surjective Ψ.surjective

theorem zeroSublevelType_image [IsManifold I3 ∞ M] {oM : ManifoldOrientation I3 M 3}
    (Ψ : M ≃ₘ⟮I3, I3⟯ M) {A : Set M}
    (h : CompactModelSublevel oM N A ∨ PointSoulCoreSublevel N A ∨ CircleSoulCoreSublevel N A ∨
      ProjectiveSoulCoreSublevel N A ∨ KleinSoulCoreSublevel N A) :
    CompactModelSublevel oM N (Ψ '' A) ∨ PointSoulCoreSublevel N (Ψ '' A) ∨
      CircleSoulCoreSublevel N (Ψ '' A) ∨ ProjectiveSoulCoreSublevel N (Ψ '' A) ∨
      KleinSoulCoreSublevel N (Ψ '' A) := by
  rcases h with h | h | h | h | h
  · exact Or.inl (compactModelSublevel_image Ψ h)
  · exact Or.inr (Or.inl (pointSoulCoreSublevel_image Ψ h))
  · exact Or.inr (Or.inr (Or.inl (circleSoulCoreSublevel_image Ψ h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (projectiveSoulCoreSublevel_image Ψ h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (kleinSoulCoreSublevel_image Ψ h))))

end Transport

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
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem StageChainWithPlanes.zeroDomain_extraction
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 2) (he : e ≤ 1 / 1000) (k : P.zero.finite_centres.toFinset) :
    zspDomain P.toLocalChartFamily P.zero k Ĉ.E =
        ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
            (35 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∪
          {p | 9 / 10 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
              (Ĉ.E p (.inr (.inr (.inr (.inl k))))).snd ∧
            ((Ĉ.E p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
              (Ĉ.E p (.inr (.inr (.inr (.inl k))))).snd ≤ 2 / 5} ∧
      IsCompact (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      (∀ k' : P.zero.finite_centres.toFinset, k ≠ k' →
        Disjoint (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)
          (zspDomain P.toLocalChartFamily P.zero k' Ĉ.E)) ∧
      frontier (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) =
        zspFace P.toLocalChartFamily P.zero k Ĉ.E ∧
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
      ((zspFace P.toLocalChartFamily P.zero k Ĉ.E = ∅ ∧
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E = univ) ∨
        (∃ e : DifferentialGeometry.Topology.ThreeManifold.GraphManifold.ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) I3 ∞ e ∧
          range e = zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∨
        (∃ e : Topology.Torus → X, IsSmoothEmbedding torusModel I3 ∞ e ∧
          range e = zspFace P.toLocalChartFamily P.zero k Ĉ.E)) ∧
      (∃ Ψ : X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X,
        Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
          zspDomain P.toLocalChartFamily P.zero k Ĉ.E ∧
        Ψ '' {z | (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
          zspFace P.toLocalChartFamily P.zero k Ĉ.E) ∧
      (CompactModelSublevel oM (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∨
        PointSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∨
        CircleSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∨
        ProjectiveSoulCoreSublevel
          (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∨
        KleinSoulCoreSublevel (P.N (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).model)
          (zspDomain P.toLocalChartFamily P.zero k Ĉ.E)) ∧
      closedBall (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          (38 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
        interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      zspDomain P.toLocalChartFamily P.zero k Ĉ.E ⊆
        ball (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
          (42 / 100 * (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) := by
  obtain ⟨⟨hrow, hdisj, hZB⟩, hstd⟩ := Ĉ.row_strong hεr
  obtain ⟨hcpt, ⟨Ψ, hΨ1, hΨ2⟩, hfr, -, -, hdef, htype, -⟩ := hrow k
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  refine ⟨?_, hcpt, fun k' hkk => hdisj k k' hkk, hfr, hdef, hstd k, ⟨Ψ, hΨ1, hΨ2⟩, ?_,
    (hZB he k).1, (hZB he k).2⟩
  · unfold zspDomain
    congr 1
    ext p
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hv : 0 < (Ĉ.E p (.inr (.inr (.inr (.inl k))))).snd := by nlinarith
      exact ⟨h1, (div_le_iff₀ hv).mpr h2⟩
    · rintro ⟨h1, h2⟩
      have hv : 0 < (Ĉ.E p (.inr (.inr (.inr (.inl k))))).snd := by nlinarith
      exact ⟨h1, (div_le_iff₀ hv).mp h2⟩
  · rw [← hΨ1]
    exact zeroSublevelType_image Ψ htype

theorem StageChainWithPlanes.centre_mem_interior
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hεr : εr < 1 / 4) (he : e ≤ 1 / 1000) (k : P.zero.finite_centres.toFinset) :
    (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center ∈
        interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) ∧
      ∀ k' : P.zero.finite_centres.toFinset, k ≠ k' →
        (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center ∉
          zspDomain P.toLocalChartFamily P.zero k' Ĉ.E := by
  obtain ⟨-, -, hdisj, -, -, -, -, -, h38, -⟩ := Ĉ.zeroDomain_extraction (by linarith) he k
  have hR := (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  have hc : (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center ∈
      interior (zspDomain P.toLocalChartFamily P.zero k Ĉ.E) :=
    h38 (mem_closedBall_self (by positivity))
  exact ⟨hc, fun k' hkk hk' =>
    Set.disjoint_left.mp (hdisj k' hkk) (interior_subset hc) hk'⟩

end DifferentialGeometry.Geometry.Collapse
