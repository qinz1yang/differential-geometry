module

public import DifferentialGeometry.Geometry.Collapse.Fibration.DihedralZeroExclusion
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeInterior
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdgeMarkerConvention
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainIsotopy

public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}

theorem interior_edgeBase_eq
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) :
    interior ({x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) =
    {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
        P.toLocalChartAtlas.zero (Ĉ.toChain.E x)) / Ĉ.toChain.scale x < 4 * Δ} ∩
      {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
            P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
          4 * Δ * ρ k.1} :=
  Ĉ.interior_edgeBase_eq hΔ hc hϑ hε0 hε hγc hγc1 hβc1

theorem edgeBase_ge_eq
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (hΔ : 2 ≤ Δ) :
    {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 ≤ blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) =
    {x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ}) :=
  Ĉ.edgeBase_ge_eq hΔ

theorem smaller_set_interior
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    (Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw)
    (k : P.toLocalChartAtlas.edge.finite_centres.toFinset) {x : X}
    (hball : x ∈ ball k.1 (100 * Δ * ρ k.1)) (hη : |P.edge.coord k.1 x| ≤ 35 / 10 * Δ)
    (ht : P.edge.smoothing x / ρ x ≤ 35 / 10 * Δ) :
    x ∈ interior ({x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})) :=
  Ĉ.smallerSet_subset_interior_edgeBase k hball hη ht

omit [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] in
private theorem mem_relInterior_iff_of_interior_eq_fdc03
    {A B C : Set X} {x : X} (hx : x ∈ interior A) (hBC : interior B = C) :
    (x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (A ∩ B) : Set A) ↔ x ∈ C) := by
  exact (DifferentialGeometry.Topology.mem_image_interior_inter_iff_of_mem_interior hx).trans
    (Iff.of_eq (congrArg (fun U : Set X => x ∈ U) hBC))

theorem relative_removal
    {P : LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM}
    {Ĉ : StageChainWithPlanes P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw}
    (hΔ : 2 ≤ Δ) (hc : c 2 < 1 / 100000)
    (hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * Λ * Δ <
      1 / 1000000) (hε0 : 0 ≤ ε) (hε : ε < 1) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100)
    (hβc1 : βc ≤ 1 / 100000) (Sl : Set X) {x : X}
    (hx : x ∈ interior ((interior (⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' Sl : Set ((interior (⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ : Set X)))) :
    (x ∈ Subtype.val '' interior (Subtype.val ⁻¹' (((interior (⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' Sl : Set ((interior (⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ : Set X))) ∩
        ({x | (gafStageQ P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x) ∈
            Ĉ.toChain.finalBase 1 ∧
        ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * ρ k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))‖ <
          4 * Δ * blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero 1).starProjection (Ĉ.toChain.E x))} ∩
      ({p | P.edge.smoothing p / ρ p ≤ 7 / 20 * Δ} ∪ {p | 0 < Ĉ.toChain.scale p ∧
        EuclideanSpace.proj (0 : Fin 2) (gafHeightVector P.toLocalChartAtlas.toLocalChartFamily
          P.toLocalChartAtlas.zero (Ĉ.toChain.E p)) / Ĉ.toChain.scale p ≤ 4 * Δ})))
        : Set ((interior (⋃ k : P.zero.finite_centres.toFinset,
        zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ \ Subtype.val '' interior
          (Subtype.val ⁻¹' Sl : Set ((interior (⋃ k : P.zero.finite_centres.toFinset,
            zspDomain P.toLocalChartFamily P.zero k Ĉ.E))ᶜ : Set X)) : Set X)) ↔
      x ∈ {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
          P.toLocalChartAtlas.toLocalChartFamily P.toLocalChartAtlas.zero (Ĉ.toChain.E x)) /
          Ĉ.toChain.scale x < 4 * Δ} ∩
        {x | ∃ k : P.toLocalChartAtlas.edge.finite_centres.toFinset,
          blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x) = ρ k.1 ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartAtlas.toLocalChartFamily
              P.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (Ĉ.toChain.E x)‖ <
            4 * Δ * ρ k.1}) := by
  exact mem_relInterior_iff_of_interior_eq_fdc03 hx
    (interior_edgeBase_eq (P := P) Ĉ hΔ hc hϑ hε0 hε hγc hγc1 hβc1)

end

attribute [local instance] dihedralTinyMetricSpace

theorem exists_dihedralTiny_chain_with_gamma_bounds (Kj : ℕ) (L' : ℝ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZe β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      0 < β₂ ∧ β₂ < 1 / 1000000 ∧ L' ≤ Lmax ∧ 0 < γc ∧ γc ≤ 1 / 100 ∧
      C.x₀ = dihedralTinyBase := by
  obtain ⟨θ, Ξ, c, Γ, S, eg, cw, hj, -, -, -, σ, η₂, γ₀, ηc, θt, hσ, -, hη₂, hγ₀, -, hηc, hθt,
    -, hrow⟩ := exists_chain_parameters_of_nu Kj (ν := 1 / 20) (cadj := 1 / 100000) (by norm_num)
      (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, heg0, -⟩ := hj 0
  obtain ⟨-, -, -, -, -, -, -, heg1, -⟩ := hj 1
  set γ' : ℝ := min γ₀ (1 / 100) with hγ'def
  set β₂ : ℝ := min (min (σ / 3) η₂) (1 / 2000000) with hβ₂def
  have hβ₂ : 0 < β₂ := by positivity
  have hβ₂s : β₂ ≤ 1 / 2000000 := min_le_right _ _
  have hβ₂σ : β₂ ≤ σ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hβ₂η : β₂ ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hβ₂1 : β₂ < 1 / 1000000 := by linarith
  obtain ⟨η₁, Lc₁, η₀₁, θs, Lc₂, η₀₂, hη₁, -, hη₀₁, hθs, -, -, hη₀₂, hrow'⟩ :=
    hrow β₂ hβ₂ hβ₂1 1200 le_rfl
  set A : ℝ := eg 1 / (20 * egpGraphConst) with hAdef
  have hA : 0 < A := div_pos heg1 (mul_pos (by norm_num) edgeGraphBound_pos)
  set mσ : ℝ := min (min (θt ^ 2 / 1000) (A ^ 2 / 10 ^ 8)) (θs ^ 2 / 10 ^ 6) with hmσdef
  have hmσ : 0 < mσ := by positivity
  set σs : ℝ := mσ / 2 with hσsdef
  have hσs : 0 < σs := by positivity
  have hσsm : σs < mσ := half_lt_self hmσ
  have hσs1 : σs ≤ θt ^ 2 / 1000 := hσsm.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hσs2 : σs ≤ A ^ 2 / 10 ^ 8 := hσsm.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hσs3 : σs < θs ^ 2 / 10 ^ 6 := hσsm.trans_le (min_le_right _ _)
  set mζ : ℝ := min (min (min (θt ^ 2 / 1000) (A ^ 2 / 10 ^ 8))
    (min (1 / (1000 * (1000000 * 1200))) (θs ^ 2 / 10 ^ 6))) (1 / (100 * (1000000 * 1200)))
    with hmζdef
  have hmζ : 0 < mζ := by positivity
  set ζ : ℝ := mζ / 2 with hζdef
  have hζ : 0 < ζ := by positivity
  have hζm : ζ < mζ := half_lt_self hmζ
  have hζ1 : ζ ≤ θt ^ 2 / 1000 :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hζ2 : ζ ≤ A ^ 2 / 10 ^ 8 :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hζ3 : ζ ≤ 1 / (1000 * (1000000 * 1200)) :=
    hζm.le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hζ4 : ζ < θs ^ 2 / 10 ^ 6 :=
    hζm.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hζ5 : ζ < 1 / (100 * (1000000 * 1200)) := hζm.trans_le (min_le_right _ _)
  set Lmax : ℝ := max (4 * (10 + 2 * (2000000 * 1200) + 1200 / 3))
    (max σ⁻¹ (max Lc₁ (max Lc₂ L'))) with hLdef
  have hL0 : 4 * (10 + 2 * (2000000 * (1200 : ℝ)) + 1200 / 3) ≤ Lmax := le_max_left _ _
  have hL1 : σ⁻¹ ≤ Lmax := (le_max_left _ _).trans (le_max_right _ _)
  have hL2 : Lc₁ ≤ Lmax := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hL3 : Lc₂ ≤ Lmax := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)
  have hLF : L' ≤ Lmax := (((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)
  have hq : β₂ ≤ 1 / 4 := by linarith
  have hθt2 : (0 : ℝ) ≤ θt ^ 2 / 1000 := by positivity
  obtain ⟨C, hC⟩ := hrow'
    (dihedralRowZe β₂ γ' Lmax σs ζ hq).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
    le_rfl (by norm_num) (by norm_num) (by norm_num) hL0 (by norm_num) le_rfl le_rfl (by norm_num)
    le_rfl hθt2
    (by rw [zero_mul]; positivity) (by rw [dihedralTinyRowBeta_three]; norm_num)
    (by rw [dihedralTinyRowBeta_three]; norm_num)
    (by rw [dihedralTinyRowBeta_two]; linarith)
    (by rw [dihedralTinyRowBeta_two]; exact hβ₂η)
    hγ₀.le (lt_min hγ₀ (by norm_num)) (min_le_left _ _) hηc.le hη₁.le
    (by rw [dihedralTinyRowBeta_one]; exact hη₁.le) hσs
    hσs1
    (by positivity) hζ hζ1 (by positivity) (by norm_num) hL1 (by rw [mul_zero]; exact heg0)
    hη₀₁.le (by norm_num) (by rw [dihedralTinyRowBeta_one]; exact hη₀₁.le) hL2
    (by positivity) (by rw [zero_mul]; positivity) hσs2 (by positivity) hζ2 hζ3 (by positivity)
    (dihedralTinyRowBeta_two β₂) (by rw [dihedralTinyRowBeta_one]; exact hη₀₂.le) hL3
    hσs3 (by positivity) hζ4 hζ5 (by positivity) le_rfl dihedralTinyBase
  exact ⟨fun j => Ξ j (Γ j), Γ, S, eg, c, cw, β₂, γ', Lmax, σs, ζ, hq, C, hβ₂, hβ₂1,
    hLF, lt_min hγ₀ (by norm_num), min_le_right _ _, hC⟩

section Generic

variable {β₂ γc Lmax σs ζ : ℝ}
  (PZ : LocalChartFamilyWithZeroSublevelTypes dihedralZeroSource dihedralTinyMetric dihedralTiny_hmetric
    dihedralTinyRho dihedralTinyRho_pos 0 (dihedralTinyRowBeta β₂) 1200 σs 0 0 0 0 0 0 0
    0 γc 0 Lmax 0 0 (1 / 2) 0 (1 / 1000) (1600 * (1000000 * 1200)) (1600 * (1000000 * 1200)) 0 ζ 0
    dihedralTinyOrientation)

theorem edge_interior_dihedralTiny {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}
    (C : StageChainWithAdjustmentBound PZ.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw
      (1 / 100000)) (hγc : 0 < γc) (hγc1 : γc ≤ 1 / 100) :
    interior ({x | (gafStageQ PZ.toLocalChartAtlas.toLocalChartFamily
          PZ.toLocalChartAtlas.zero 1).starProjection (C.toChain.E x) ∈
            C.toChain.finalBase 1 ∧
        ∃ k : PZ.toLocalChartAtlas.edge.finite_centres.toFinset,
          9 / 10 * dihedralTinyRho k.1 < blockMarkerCLM (V := fun _ : GlobalBlockIndex
              PZ.toLocalChartAtlas.toLocalChartFamily PZ.toLocalChartAtlas.zero => ℝ²)
            (.inr (.inr (.inl k))) ((gafStageQ PZ.toLocalChartAtlas.toLocalChartFamily
              PZ.toLocalChartAtlas.zero 1).starProjection (C.toChain.E x)) ∧
          ‖blockVectorCLM (V := fun _ : GlobalBlockIndex PZ.toLocalChartAtlas.toLocalChartFamily
              PZ.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ PZ.toLocalChartAtlas.toLocalChartFamily
              PZ.toLocalChartAtlas.zero 1).starProjection (C.toChain.E x))‖ <
          4 * 1200 * blockMarkerCLM (V := fun _ : GlobalBlockIndex PZ.toLocalChartAtlas.toLocalChartFamily
              PZ.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k)))
            ((gafStageQ PZ.toLocalChartAtlas.toLocalChartFamily
              PZ.toLocalChartAtlas.zero 1).starProjection (C.toChain.E x))} ∩
      ({p | PZ.edge.smoothing p / dihedralTinyRho p ≤ 7 / 20 * 1200} ∪
        {p | 0 < C.toChain.scale p ∧ EuclideanSpace.proj (0 : Fin 2) (gafHeightVector
          PZ.toLocalChartAtlas.toLocalChartFamily PZ.toLocalChartAtlas.zero (C.toChain.E p)) /
            C.toChain.scale p ≤ 4 * 1200})) =
    {x | EuclideanSpace.proj (0 : Fin 2) (gafHeightVector PZ.toLocalChartAtlas.toLocalChartFamily
        PZ.toLocalChartAtlas.zero (C.toChain.E x)) / C.toChain.scale x < 4 * 1200} ∩
      {x | ∃ k : PZ.toLocalChartAtlas.edge.finite_centres.toFinset,
        blockMarkerCLM (V := fun _ : GlobalBlockIndex PZ.toLocalChartAtlas.toLocalChartFamily
            PZ.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.toChain.E x) =
          dihedralTinyRho k.1 ∧
        ‖blockVectorCLM (V := fun _ : GlobalBlockIndex PZ.toLocalChartAtlas.toLocalChartFamily
            PZ.toLocalChartAtlas.zero => ℝ²) (.inr (.inr (.inl k))) (C.toChain.E x)‖ <
          4 * 1200 * dihedralTinyRho k.1} := by
  have hΔ : (2 : ℝ) ≤ 1200 := by norm_num
  have hϑ : 100 * (gafDerivativeBound + 1) * (1 + gafCutoffConstant + 1 * cw 0 / S 0) * 0 * 1200 <
      (1 : ℝ) / 1000000 := by rw [mul_zero, zero_mul]; norm_num
  have hε : (0 : ℝ) < 1 := by norm_num
  have hβ : (0 : ℝ) ≤ 1 / 100000 := by norm_num
  exact interior_edgeBase_eq (P := PZ) C.toStageChainWithPlanes hΔ C.c_lt_adj hϑ le_rfl hε hγc hγc1
    hβ

end Generic

theorem exists_edge_interior_dihedralTiny (Kj : ℕ) (L' : ℝ) :
    ∃ (Ξ Γ S eg c cw : Fin 3 → ℝ) (β₂ γc Lmax σs ζ : ℝ) (h : β₂ ≤ 1 / 4)
      (C : StageChainWithAdjustmentBound
        (dihedralRowZe β₂ γc Lmax σs ζ h).toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections
        Kj Ξ Γ S eg c cw (1 / 100000)),
      0 < β₂ ∧ β₂ < 1 / 1000000 ∧ L' ≤ Lmax ∧ 0 < γc ∧ γc ≤ 1 / 100 ∧
      (dihedralRowZe β₂ γc Lmax σs ζ h).edge.centres = ∅ ∧ C.x₀ = dihedralTinyBase := by
  obtain ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, hβ₂, hβ₂1, hL, hγc, hγc1, hC⟩ :=
    exists_dihedralTiny_chain_with_gamma_bounds Kj L'
  refine ⟨Ξ, Γ, S, eg, c, cw, β₂, γc, Lmax, σs, ζ, h, C, hβ₂, hβ₂1, hL, hγc, hγc1, ?_, hC⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact dihedralTiny_not_isEdgePoint (b := 0) (by norm_num) p
    ((dihedralRowZe β₂ γc Lmax σs ζ h).edge.strong p hp)

end DifferentialGeometry.Geometry.Collapse
