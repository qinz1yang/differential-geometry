module

public import DifferentialGeometry.Analysis.Calculus.FDeriv.Bounds
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankOne
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeApplications
public import DifferentialGeometry.Geometry.Fibration.CloudPlaneCoherence
public import DifferentialGeometry.Geometry.Fibration.EdgeCloudApplications
public import DifferentialGeometry.Geometry.Fibration.EdgeCloudCoverage
public import DifferentialGeometry.Geometry.Fibration.SlimGraphModel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

local instance instMetricNC14_KC5c {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_KC5c {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_KC5c {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

open Classical in
theorem edge_cloud_coverage {Δ β₂ Γ Sg eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hΓ : Γ ∈ Ioo (0 : ℝ) 1) (hS : 0 < Sg)
    (hSmin : Sg < min (Γ / 200) (Γ ^ 3 / (100 * egpGraphConst)))
    (heg : 0 < eg) (hemin : eg < min (1 / 100) (min (Γ * Sg / 100) (Sg / 1000))) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∀ i ∈ P.edge.centres,
          ∃ sgn c : GlobalBlockIndex P.toLocalChartFamily P.zero → ℝ, (∀ t, |sgn t| ≤ 1) ∧
            ContDiff ℝ ∞ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) ∧
            (∀ a, ‖fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) a‖ ≤
                egpGraphConst ∧
              ‖fderiv ℝ (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)) a‖ ≤
                egpGraphConst) ∧
            (∀ a v : ℝ, ‖v‖ ≤ ‖fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c) a v‖) ∧
            (∀ a, blockRestrict (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
              (egpModelGraph P.toLocalChartFamily P.zero i sgn c a) =
                egpModelGraph P.toLocalChartFamily P.zero i sgn c a) ∧
            (∀ x ∈ ball i (100 * Δ * ρ i), |P.edge.coord i x| ≤ 8 * Δ →
              cgpHeight P.toLocalChartFamily x ≤ 8 * Δ →
              ‖(ρ i)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) x -
                egpModelGraph P.toLocalChartFamily P.zero i sgn c (P.edge.coord i x)‖ < eg ∧
              ∀ w : TangentSpace 𝓘(ℝ, E3) x, (ρ i)⁻¹ ^ 2 * g.inner x w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) x w -
                  fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i x) (mvfderiv 𝓘(ℝ, E3) (P.edge.coord i) x w)‖ < eg) ∧
            (∀ p ∈ ball i (100 * Δ * ρ i), |P.edge.coord i p| ≤ 8 * Δ →
              cgpHeight P.toLocalChartFamily p ≤ 8 * Δ → ∀ q : X,
              cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q =
                cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p →
              P.edge.coord i q = P.edge.coord i p ∧
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
                  (LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i p) : ℝ →ₗ[ℝ]
                      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg) ∧
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i p) : ℝ →ₗ[ℝ]
                      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
              (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
                1 / 2 ≤ ‖(LinearMap.range (fderiv ℝ
                    (egpModelGraph P.toLocalChartFamily P.zero i sgn c) (P.edge.coord i p) :
                    ℝ →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
                    ).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                      (cgpProjMap P.toLocalChartFamily P.zero
                        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
              (∀ k ∈ LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                  (P.edge.coord i p) : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
                ∃ w : TangentSpace 𝓘(ℝ, E3) q,
                  (LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                    (P.edge.coord i p) : ℝ →ₗ[ℝ]
                      BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k)) ∧
            ∀ p ∈ ball i (100 * Δ * ρ i), |P.edge.coord i p| ≤ 7 * Δ →
              cgpHeight P.toLocalChartFamily p ≤ 7 * Δ → ∀ p' : X,
              cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p' =
                cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p →
              hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 8 ∩
                  ball (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p) (Sg * ρ p' / Γ))
                ((AffineSubspace.mk' (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p)
                    (LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero i sgn c)
                      (P.edge.coord i p) : ℝ →ₗ[ℝ]
                        BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) :
                    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                  ball (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) p) (Sg * ρ p' / Γ)) ≤
                ENNReal.ofReal (Γ * (Sg * ρ p')) := by
  have hΓ0 := hΓ.1
  have hSΓ : Sg < Γ / 200 := (lt_min_iff.mp hSmin).1
  have hC := edgeGraphBound_pos
  have hSC : egpGraphConst * Sg < Γ ^ 3 / 100 := by
    have h := (lt_min_iff.mp hSmin).2
    rw [lt_div_iff₀ (by positivity)] at h
    rw [lt_div_iff₀ (by norm_num)]
    linarith only [h]
  have heg1 : eg < 1 / 100 := (lt_min_iff.mp hemin).1
  have hegΓ : eg < Γ * Sg / 100 := (lt_min_iff.mp (lt_min_iff.mp hemin).2).1
  have hsm : ∀ Λ : ℝ, 1000000 * Δ * Λ < 1 / 100000 → Λ * (1000000 * Δ) ≤ 1 / 4 :=
    fun Λ h => by linarith only [h]
  obtain ⟨Lc, η₀, hLc, hη₀, hrk⟩ := edge_cloud_rank hΔ hβ₂ hβ₂1 heg heg1
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr i hi
  have hrkP := hrk X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  have hrki := hrkP i hi
  obtain ⟨sgn, c, hsgn, hcd, hbd, hlow, hQ, hEG, hrank⟩ := hrki
  refine ⟨sgn, c, hsgn, hcd, hbd, hlow, hQ, hEG, hrank, ?_⟩
  intro p hp hηp htp p' hp'
  have hsec := P.exists_edge_section hi
  obtain ⟨sec, -, hsec'⟩ := hsec
  let j : P.edge.finite_centres.toFinset := ⟨i, (Set.Finite.mem_toFinset _).mpr hi⟩
  exact coverage_point P.toLocalChartFamily P.zero hΔ hΛ (hsm Λ hLΛ) hΓ0 hS hSΓ hC hSC
    heg.le hegΓ j _ (hcd.of_le (by simp))
    (fun a => egpModelGraph_own P.toLocalChartFamily P.zero i sgn c j rfl a)
    (fun a => (norm_iteratedFDeriv_two_eq_fderiv _ a).trans_le (hbd a).2)
    (fun x hx hη ht => (hEG x hx hη ht).1)
    (fun u hu => by
      obtain ⟨h1, -, h3, h4⟩ := hsec' ⟨u, abs_lt.mp hu⟩
      exact ⟨sec ⟨u, abs_lt.mp hu⟩, h1, h3, h4⟩)
    hp hηp htp hp'

open Classical in
private theorem egp07_row_C14_aux {Δ β₂ Γ Sg eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hΓ : Γ ∈ Ioo (0 : ℝ) 1) (hS : 0 < Sg)
    (hSmin : Sg < min (Γ / 200) (Γ ^ 3 / (100 * egpGraphConst)))
    (heg : 0 < eg) (hemin : eg < min (1 / 100) (min (Γ * Sg / 100) (Sg / 1000))) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∃ plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
            Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
          (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
              edgeCloudSet P.toLocalChartFamily 7, Module.finrank ℝ (plane x) = 1) ∧
          (∀ select : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
            (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
                edgeCloudSet P.toLocalChartFamily 8,
              cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
                (select x) = x) →
            ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
              edgeCloudSet P.toLocalChartFamily 7,
              hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 8 ∩
                  ball x (Sg * ρ (select x) / Γ))
                ((AffineSubspace.mk' x (plane x) :
                    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                  ball x (Sg * ρ (select x) / Γ)) ≤ ENNReal.ofReal (Γ * (Sg * ρ (select x)))) ∧
          ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
              edgeCloudSet P.toLocalChartFamily 7,
            ∃ (i : P.toLocalChartFamily.edge.finite_centres.toFinset)
              (Tx : ℝ →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
              plane x = LinearMap.range
                (Tx : ℝ →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∧
              ∀ q : X,
              cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i.1)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
                  (LinearMap.range (Tx : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg) ∧
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i.1)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(LinearMap.range (Tx : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
              (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i.1)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
                1 / 2 ≤ ‖(LinearMap.range (Tx : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
              ∀ k ∈ LinearMap.range (Tx : ℝ →ₗ[ℝ]
                  BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
                ∃ w : TangentSpace 𝓘(ℝ, E3) q,
                  (LinearMap.range (Tx : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k := by
  have h78 : (7 : ℝ) * Δ ≤ 8 * Δ :=
    mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) ≤ 8)
      ((by norm_num : (0 : ℝ) ≤ 1).trans hΔ)
  obtain ⟨Lc, η₀, hLc, hη₀, hcov⟩ := edge_cloud_coverage hΔ hβ₂ hβ₂1 hΓ hS hSmin heg hemin
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  have hcovP := hcov X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  choose sgn c hmod using hcovP
  have hW : ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
      edgeCloudSet P.toLocalChartFamily 7, ∃ (j : P.toLocalChartFamily.edge.finite_centres.toFinset)
        (q : X), q ∈ ball j.1 (100 * Δ * ρ j.1) ∧ |P.edge.coord j.1 q| ≤ 7 * Δ ∧
        cgpHeight P.toLocalChartFamily q ≤ 7 * Δ ∧
        cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x := by
    rintro x ⟨q, ⟨j, hq, hη, ht⟩, rfl⟩
    exact ⟨j, q, hq, hη, ht, rfl⟩
  choose jx qx hjq using hW
  have hmem : ∀ j : P.toLocalChartFamily.edge.finite_centres.toFinset, j.1 ∈ P.edge.centres :=
    fun j => (Set.Finite.mem_toFinset _).mp j.2
  let Tx : (x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) →
      x ∈ cgpProjMap P.toLocalChartFamily P.zero
        (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 7 →
      (ℝ →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
    fun x hx => fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero (jx x hx).1
      (sgn (jx x hx).1 (hmem (jx x hx))) (c (jx x hx).1 (hmem (jx x hx))))
      (P.edge.coord (jx x hx).1 (qx x hx))
  have hTx : ∀ x (hx : x ∈ cgpProjMap P.toLocalChartFamily P.zero
      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 7),
      LinearMap.range (fderiv ℝ (egpModelGraph P.toLocalChartFamily P.zero (jx x hx).1
        (sgn (jx x hx).1 (hmem (jx x hx))) (c (jx x hx).1 (hmem (jx x hx))))
        (P.edge.coord (jx x hx).1 (qx x hx)) :
          ℝ →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) =
        LinearMap.range (Tx x hx : ℝ →ₗ[ℝ]
          BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
    fun x hx => rfl
  let plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) :=
    fun x => if h : x ∈ cgpProjMap P.toLocalChartFamily P.zero
      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 7 then
      LinearMap.range (Tx x h : ℝ →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) else ⊥
  have hplane : ∀ x (hx : x ∈ cgpProjMap P.toLocalChartFamily P.zero
      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 7),
      plane x = LinearMap.range (Tx x hx : ℝ →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) := by
    intro x hx
    dsimp only [plane]
    exact dite_eq_left hx
  refine ⟨plane, ?_, ?_, ?_⟩
  · intro x hx
    rw [hplane x hx, ← hTx x hx]
    have hlow := (hmod (jx x hx).1 (hmem (jx x hx))).2.2.2.1
    refine DifferentialGeometry.Analysis.LinearMap.finrank_range_eq_one_of_norm_ge _ fun z => ?_
    have h := hlow (P.edge.coord (jx x hx).1 (qx x hx)) z
    rwa [Real.norm_eq_abs] at h
  · intro select hselect x hx
    have hx8 : x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
        edgeCloudSet P.toLocalChartFamily 8 :=
      image_mono (edgeCloudSet_mono P.toLocalChartFamily (by linarith only [hΔ]) (by norm_num)) hx
    have hp' := hselect x hx8
    obtain ⟨hq100, hη7, ht7, hqx⟩ := hjq x hx
    have hcovc := (hmod (jx x hx).1 (hmem (jx x hx))).2.2.2.2.2.2.2
    have h := hcovc (qx x hx) hq100 hη7 ht7 (select x) (hp'.trans hqx.symm)
    rw [hqx] at h
    rw [hplane x hx]
    rw [hTx x hx] at h
    exact h
  · intro x hx
    have hq := hjq x hx
    have hq100 := hq.1
    have hη7 := hq.2.1
    have ht7 := hq.2.2.1
    have hqx := hq.2.2.2
    refine ⟨jx x hx, Tx x hx, hplane x hx, fun q hq => ?_⟩
    have hrank := (hmod (jx x hx).1 (hmem (jx x hx))).2.2.2.2.2.2.1
    obtain ⟨hrk1, hrk2, hrk3, hrk4⟩ :=
      (hrank (qx x hx) hq100 (hη7.trans h78) (ht7.trans h78) q
        (hq.trans hqx.symm)).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hTx x hx] using hrk1
    · simpa only [hTx x hx] using hrk2
    · simpa only [hTx x hx] using hrk3
    · intro k hk
      simpa only [hTx x hx] using hrk4 k (by rwa [← hTx x hx] at hk)

theorem exists_edge_cloud_plane_rank_one {Δ β₂ Γ Sg eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1 / 1000000)
    (hΓ : Γ ∈ Ioo (0 : ℝ) 1) (hS : 0 < Sg)
    (hSmin : Sg < min (Γ / 200) (Γ ^ 3 / (100 * egpGraphConst)))
    (heg : 0 < eg) (hemin : eg < min (1 / 100) (min (Γ * Sg / 100) (Sg / 1000))) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∃ plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
            Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
          (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
              edgeCloudSet P.toLocalChartFamily 7, Module.finrank ℝ (plane x) = 1) ∧
          (∀ select : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
            (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
                edgeCloudSet P.toLocalChartFamily 8,
              cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
                (select x) = x) →
            ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
              edgeCloudSet P.toLocalChartFamily 7,
              hausdorffEDist (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) '' edgeCloudSet P.toLocalChartFamily 8 ∩
                  ball x (Sg * ρ (select x) / Γ))
                ((AffineSubspace.mk' x (plane x) :
                    Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                  ball x (Sg * ρ (select x) / Γ)) ≤ ENNReal.ofReal (Γ * (Sg * ρ (select x)))) ∧
          ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
              edgeCloudSet P.toLocalChartFamily 7,
            ∃ (i : P.toLocalChartFamily.edge.finite_centres.toFinset)
              (Tx : ℝ →L[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
              plane x = LinearMap.range
                (Tx : ℝ →ₗ[ℝ] BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∧
              ∀ q : X,
              cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i.1)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                    (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
                  (LinearMap.range (Tx : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg) ∧
              (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i.1)⁻¹ ^ 2 * g.inner q w w = 1 →
                ‖(LinearMap.range (Tx : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
              (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i.1)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
                1 / 2 ≤ ‖(LinearMap.range (Tx : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
              ∀ k ∈ LinearMap.range (Tx : ℝ →ₗ[ℝ]
                  BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
                ∃ w : TangentSpace 𝓘(ℝ, E3) q,
                  (LinearMap.range (Tx : ℝ →ₗ[ℝ]
                    BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))).starProjection
                    ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                      (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k := egp07_row_C14_aux (Δ := Δ) (β₂ := β₂) (Γ := Γ) (Sg := Sg) (eg := eg) (hΔ := hΔ) (hβ₂ := hβ₂) (hβ₂1 := hβ₂1) (hΓ := hΓ) (hS := hS) (hSmin := hSmin) (heg := heg) (hemin := hemin)

theorem edge_coherence {Δ β₂ Γ Sg eg : ℝ} (hΔ : 1 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000)
    (hΓ : Γ ∈ Ioo (0 : ℝ) 1) (hS : 0 < Sg)
    (hSmin : Sg < min (Γ / 200) (Γ ^ 3 / (100 * egpGraphConst)))
    (heg : 0 < eg) (hemin : eg < min (1 / 100) (min (Γ * Sg / 100) (Sg / 1000))) :
    ∃ Lc η₀ : ℝ, 0 < Lc ∧ 0 < η₀ ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        b ≤ η₀ → s < 1 / 1000000 → β 1 ≤ η₀ → Lc ≤ Lmax → 0 ≤ Λ →
        1000000 * Δ * Λ < 1 / 100000 → μ ≤ 1 / 100 → τ ≤ 1 / 100 →
        σc ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg / (20 * egpGraphConst) / 100 → 0 < σs →
        σs ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg / (20 * egpGraphConst) / 100 → e < 1 / 40 →
        1600 * (1000000 * Δ) ≤ T → 20 * Λz ≤ T → 0 < ζ →
        ζ ≤ (eg / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∃ plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
            Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
          ∀ select : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
            (∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
                edgeCloudSet P.toLocalChartFamily 8,
              cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)
                (select x) = x) →
            ∀ L' : ℝ, 1 ≤ L' → L' * Sg ≤ 1 / 5 →
            Γ < min (1 / (4 * (5 / 3)))
              (min (1 / (2 * (L' * (5 / 3) + 3))) (1 / (4 * (5 / 3 + 1)))) →
            ∀ x ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
              edgeCloudSet P.toLocalChartFamily 7,
            ∀ y ∈ cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) ''
              edgeCloudSet P.toLocalChartFamily 7,
              dist y x ≤ L' * max (Sg * ρ (select x)) (Sg * ρ (select y)) →
              ‖(plane x)ᗮ.starProjection (y - x)‖ ≤ Γ * (Sg * ρ (select x)) ∧
                ‖(plane x)ᗮ.starProjection - (plane y)ᗮ.starProjection‖ ≤ 6 * (5 / 3 + 1) * Γ := by
  have hsm : ∀ Λ : ℝ, 1000000 * Δ * Λ < 1 / 100000 → Λ * (1000000 * Δ) ≤ 1 / 4 :=
    fun Λ h => by linarith only [h]
  obtain ⟨Lc, η₀, hLc, hη₀, hrow⟩ := exists_edge_cloud_plane_rank_one hΔ hβ₂ hβ₂1 hΓ hS hSmin heg hemin
  refine ⟨Lc, η₀, hLc, hη₀, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P hb
    hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  have hP := hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hb hs hβ1 hLmax hΛ hLΛ hμ hτ hσc hμΔ hσs0 hσs hvs he hT hTz hζ0 hζθ hζL hεr
  obtain ⟨plane, hdim, hcloud, -⟩ := hP
  refine ⟨plane, fun select hselect L' hL' hLsg hδsmall => ?_⟩
  exact edge_cloud P.toLocalChartFamily P.zero hΔ hΛ (hsm Λ hLΛ) select hselect hL' hS hLsg
    plane hdim hΓ.1 hδsmall (hcloud select hselect)

end DifferentialGeometry.Geometry.Collapse
