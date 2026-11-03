module

public import DifferentialGeometry.Geometry.Fibration.SelectionMeanBounds
import all Mathlib.Geometry.Manifold.Submersion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.MetricGeometry.CloudManifold

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {k K : ℕ} {ε cw : ℝ} {S T : Set H} {r : H → ℝ} {P : H → Submodule ℝ H}

theorem smoothing_properties (O : CloudManifold k K ε cw S T r P) :
    ((∀ x ∈ S,
      hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ closedBall 0 ε⁻¹)
          (((fun y => (r x)⁻¹ • (y - x)) '' O.zeroSet) ∩ closedBall 0 ε⁻¹) ≤ ENNReal.ofReal ε ∧
        hausdorffEDist (((fun y => (r x)⁻¹ • (y - x)) '' T) ∩ ball 0 ε⁻¹)
          (((fun y => (r x)⁻¹ • (y - x)) '' O.zeroSet) ∩ ball 0 ε⁻¹) ≤ ENNReal.ofReal ε) ∧
      O.zeroSet ⊆ ⋃ q ∈ T, ball q (ε * r q)) ∧
    (IsProperMap (Subtype.val :
        {z : (⋃ x ∈ S, ball x (r x) : Set H) | (z : H) ∈ O.zeroSet} → (⋃ x ∈ S, ball x (r x) : Set H)) ∧
      (let _ := O.cs
       ∀ x : S, ∀ z : O.zeroSet, (z : H) ∈ ball (x : H) (r x) →
        ‖actualZeroSetNormalProjector k O.zeroSet z - (P x)ᗮ.starProjection‖ ≤ ε)) ∧
    (let _ := O.cs
     _root_.Manifold.IsSubmersion 𝓘(ℝ, H) 𝓘(ℝ, Fin k → ℝ) ∞ O.p ∧
      (∀ z : cloudDomain S r,
        IsMinOn (fun y => dist (z : H) y) O.zeroSet (O.p z : H) ∧
          (∀ y ∈ O.zeroSet, IsMinOn (fun w => dist (z : H) w) O.zeroSet y → y = (O.p z : H))) ∧
      (∀ z : cloudDomain S r, O.ambient z = O.p z) ∧
      ∀ x ∈ S, ∀ z ∈ ball x (r x),
        ‖O.ambient z - (x + (P x).starProjection (z - x))‖ ≤ ε * r x ∧
        ∀ q, 1 ≤ q → q ≤ K →
          ‖iteratedFDeriv ℝ q (fun y => O.ambient y - (x + (P x).starProjection (y - x))) z‖ ≤
            ε * r x * (r x)⁻¹ ^ q) := by
  have hε := O.eps_pos
  have h716 : ENNReal.ofReal (7 * ε / 16) ≤ ENNReal.ofReal ε :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨⟨fun x hx => ⟨(O.hausdorff x hx).1.trans h716, (O.hausdorff x hx).2.trans h716⟩,
    O.near_cloud⟩, ⟨O.proper_over, O.normal_proj⟩, O.submersion, O.nearest,
    fun z => O.ambient_eq z z.2, fun x hx z hz => ⟨(O.ambient_value_deriv hx hz).1, ?_⟩⟩
  intro q _ hqK
  have hrx := O.radius_pos x hx
  have hj := O.ambient_jets ⟨x, hx⟩ z hz q hqK
  have hnn : 0 ≤ r x * (r x)⁻¹ ^ q := by positivity
  calc ‖iteratedFDeriv ℝ q (fun y => O.ambient y - (x + (P x).starProjection (y - x))) z‖
      ≤ ε / 3 * r x * (r x)⁻¹ ^ q := hj
    _ = ε / 3 * (r x * (r x)⁻¹ ^ q) := by ring
    _ ≤ ε * (r x * (r x)⁻¹ ^ q) := mul_le_mul_of_nonneg_right (by linarith) hnn
    _ = ε * r x * (r x)⁻¹ ^ q := by ring

end DifferentialGeometry.MetricGeometry.CloudManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

local instance instMetricNC14_CFSA {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNC14_CFSA {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCC14_CFSA {X : Type} [MetricSpace X] [ChartedSpace E3 X]
    [IsManifold 𝓘(ℝ, E3) ∞ X] [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
    {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
    {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
    {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
      V vs ζ Λz) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem exists_smoothing_on_cloud (st : Fin 3) (Kj : ℕ) (εa : ℝ) (hεa : 0 < εa) (hεa10 : εa ≤ 1 / 10) :
    ∃ dstar : ℝ, 0 < dstar ∧ ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
        1000000 * Δ * Λ < 1 / 100000 →
        ∀ sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
        (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
            (sel x) = x) →
        ∀ sg : ℝ, 0 < sg → 128 * εa⁻¹ * sg ≤ 1 / 5 →
        ∀ plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
          Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
          Module.finrank ℝ (plane x) = gafStageDim st) →
        ∀ δc : ℝ, 0 < δc → δc ≤ dstar →
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
          hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
              ball x (sg * ρ (sel x) / δc))
            ((AffineSubspace.mk' x (plane x) :
                Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
              ball x (sg * ρ (sel x) / δc)) ≤ ENNReal.ofReal (δc * (sg * ρ (sel x)))) →
        ∃ O : CloudManifold (gafStageDim st) Kj εa cw (gafCloud P.toLocalChartFamily P.zero st)
            (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => sg * ρ (sel x)) plane,
          ((∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
            hausdorffEDist (((fun y => (sg * ρ (sel x))⁻¹ • (y - x)) ''
                gafCloudEnlarged P.toLocalChartFamily P.zero st) ∩ closedBall 0 εa⁻¹)
              (((fun y => (sg * ρ (sel x))⁻¹ • (y - x)) '' O.zeroSet) ∩ closedBall 0 εa⁻¹) ≤
              ENNReal.ofReal εa ∧
            hausdorffEDist (((fun y => (sg * ρ (sel x))⁻¹ • (y - x)) ''
                gafCloudEnlarged P.toLocalChartFamily P.zero st) ∩ ball 0 εa⁻¹)
              (((fun y => (sg * ρ (sel x))⁻¹ • (y - x)) '' O.zeroSet) ∩ ball 0 εa⁻¹) ≤
              ENNReal.ofReal εa) ∧
            O.zeroSet ⊆ ⋃ q ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
              ball q (εa * (sg * ρ (sel q)))) ∧
          (IsProperMap (Subtype.val :
              {z : (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (sg * ρ (sel x)) :
                  Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) |
                (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∈ O.zeroSet} →
              (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (sg * ρ (sel x)) :
                Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) ∧
            (let _ := O.cs
             ∀ x : gafCloud P.toLocalChartFamily P.zero st, ∀ z : O.zeroSet,
              (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∈
                ball (x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
                  (sg * ρ (sel x)) →
              ‖actualZeroSetNormalProjector (gafStageDim st) O.zeroSet z -
                (plane x)ᗮ.starProjection‖ ≤ εa)) ∧
          (let _ := O.cs
           _root_.Manifold.IsSubmersion
              𝓘(ℝ, BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
              𝓘(ℝ, Fin (gafStageDim st) → ℝ) ∞ O.p ∧
            (∀ z : cloudDomain (gafCloud P.toLocalChartFamily P.zero st)
                (fun x => sg * ρ (sel x)),
              IsMinOn (fun y => dist (z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero =>
                ℝ²)) y) O.zeroSet (O.p z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) ∧
                (∀ y ∈ O.zeroSet, IsMinOn (fun w => dist (z : BlockSpace (fun _ : GlobalBlockIndex
                  P.toLocalChartFamily P.zero => ℝ²)) w) O.zeroSet y →
                  y = (O.p z : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))) ∧
            (∀ z : cloudDomain (gafCloud P.toLocalChartFamily P.zero st)
                (fun x => sg * ρ (sel x)),
              O.ambient z = O.p z) ∧
            ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
              ‖O.ambient z - (x + (plane x).starProjection (z - x))‖ ≤ εa * (sg * ρ (sel x)) ∧
              ∀ q, 1 ≤ q → q ≤ Kj →
                ‖iteratedFDeriv ℝ q (fun y => O.ambient y - (x + (plane x).starProjection (y - x)))
                    z‖ ≤ εa * (sg * ρ (sel x)) * (sg * ρ (sel x))⁻¹ ^ q) := by
  have hmain :=
    exists_cloudManifold.{0} (gafStageDim st) Kj (5 / 3) εa (by norm_num) hεa hεa10
  let cw : ℝ := hmain.choose
  have hcw : 0 ≤ cw := hmain.choose_spec.1
  let δ₀ : ℝ := hmain.choose_spec.2.choose
  have hδ₀ : 0 < δ₀ := hmain.choose_spec.2.choose_spec.1
  have hker := hmain.choose_spec.2.choose_spec.2
  refine ⟨δ₀, hδ₀, cw, hcw, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hmo plane hdim δc hδc hδcd hcloud
  have hin := stage_inputs P.toLocalChartAtlas hΛ hΔ hμ hτ he hLΛ st sel hsel hεa hsg
    hmo
  have h3 := hin.2.2.1
  have hO : Nonempty (CloudManifold (gafStageDim st) Kj εa cw
      (gafCloud P.toLocalChartFamily P.zero st)
      (gafCloudEnlarged P.toLocalChartFamily P.zero st)
      (fun x => sg * ρ (sel x)) plane) :=
    hker _ _ _ hin.1 hin.2.1 _ _ hdim
      h3.choose h3.choose_spec.choose δc
      h3.choose_spec.choose_spec.1 h3.choose_spec.choose_spec.2.1
      h3.choose_spec.choose_spec.2.2 hδc hδcd hin.2.2.2 hcloud
  let O := Classical.choice hO
  refine ⟨O, ?_⟩
  with_reducible exact O.smoothing_properties

theorem modulus_buffer_bound {Ξ sg : ℝ} (hΞ : 0 < Ξ) (hsg : sg ≤ Ξ / 640) :
    128 * Ξ⁻¹ * sg ≤ 1 / 5 := by
  have h1 : 128 * Ξ⁻¹ * sg ≤ 128 * Ξ⁻¹ * (Ξ / 640) :=
    mul_le_mul_of_nonneg_left hsg (by positivity)
  have h2 : 128 * Ξ⁻¹ * (Ξ / 640) = 1 / 5 := by
    field_simp
    norm_num
  linarith

theorem exists_smoothing_modulus (st : Fin 3) (Kj : ℕ) :
    ∃ θ₁ : ℝ, 0 < θ₁ ∧ ∃ Ξ : ℝ → ℝ, Tendsto Ξ (𝓝[>] 0) (𝓝 0) ∧
      ∀ Γ, 0 < Γ → Γ < θ₁ → 0 < Ξ Γ ∧ Ξ Γ ≤ 1 / 10 ∧ ∃ cw : ℝ, 0 ≤ cw ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
        1000000 * Δ * Λ < 1 / 100000 →
        ∀ sel : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
        (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
            (sel x) = x) →
        ∀ sg : ℝ, 0 < sg → sg ≤ Ξ Γ / 640 →
        ∀ plane : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
          Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
          Module.finrank ℝ (plane x) = gafStageDim st) →
        (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
          hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
              ball x (sg * ρ (sel x) / Γ))
            ((AffineSubspace.mk' x (plane x) :
                Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
              ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) →
        Nonempty (CloudManifold (gafStageDim st) Kj (Ξ Γ) cw
          (gafCloud P.toLocalChartFamily P.zero st)
          (gafCloudEnlarged P.toLocalChartFamily P.zero st) (fun x => sg * ρ (sel x)) plane) := by
  have hθ := exists_stage_output_with_mean (gafStageDim st) Kj
  have hΞex := hθ.choose_spec.2
  have hΞspec := hΞex.choose_spec
  have h := hΞspec.2
  refine ⟨hθ.choose, hθ.choose_spec.1, hΞex.choose, hΞspec.1, ?_⟩
  intro Γ hΓ hΓθ
  have hh := h Γ hΓ hΓθ
  have hmex := hh.1
  have hm := hmex.choose_spec
  have hat := hh.2.1
  have hint := hh.2.2.1
  have hΞpos : 0 < hΞex.choose Γ := by
    rw [hm]
    exact pow_pos (by norm_num) _
  have hΞ10 : hΞex.choose Γ ≤ 1 / 10 := by
    rw [hm]
    calc (1 / 2 : ℝ) ^ (hmex.choose + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left 4 hmex.choose)
      _ ≤ 1 / 10 := by norm_num
  have hcwex := exists_stage_output_of_modulus hΓ hat hint
  have hcwspec := hcwex.choose_spec
  refine ⟨hΞpos, hΞ10, hcwex.choose, hcwspec.1, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hsgΞ plane hdim hcloud
  have hin := stage_inputs P.toLocalChartAtlas hΛ hΔ hμ hτ he hLΛ st sel hsel hΞpos
    hsg (modulus_buffer_bound hΞpos hsgΞ)
  have hrm := hin.2.2.1
  have hrmspec := hrm.choose_spec
  exact hcwspec.2 _ _ _ hin.1 hin.2.1 (fun x => sg * ρ (sel x)) plane hdim
    hrm.choose hrmspec.choose hrmspec.choose_spec.1 hrmspec.choose_spec.2.1
    hrmspec.choose_spec.2.2 hin.2.2.2 hcloud

end DifferentialGeometry.Geometry.Collapse
