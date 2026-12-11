module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageCloudBudgetInterior
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageMeanShared

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

section SharedAdjustmentModulus
set_option autoImplicit false

noncomputable section

theorem row_nearest_shared_abstract (K : ℕ) :
    ∃ (θ : Fin 3 → ℝ) (Ξ : Fin 3 → ℝ → ℝ),
      (∀ st : Fin 3, 0 < θ st ∧ Tendsto (Ξ st) (𝓝[>] 0) (𝓝 0) ∧
        ∀ Γ, 0 < Γ → Γ < θ st → 0 < Ξ st Γ ∧ Ξ st Γ ≤ 1 ∧
          smoothingModulusAt (gafStageDim st) K (5 / 3) (Ξ st) Γ ∧
          Γ * ((80 * (5 / 3) + 31) * (Ξ st Γ)⁻¹ + 2) < 1 ∧ ∃ cw : ℝ, 0 ≤ cw ∧
          ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
            (S T : Set H), S ⊆ T → TotallyBounded S →
            ∀ (r : H → ℝ) (P : H → Submodule ℝ H),
            (∀ x ∈ S, Module.finrank ℝ (P x) = gafStageDim st) →
            ∀ rmin R : ℝ, 0 < rmin → (∀ x ∈ S, rmin ≤ r x) → (∀ x ∈ S, r x ≤ R) →
            (∀ x ∈ T, ∀ y ∈ T, dist y x ≤ 128 * (Ξ st Γ)⁻¹ * max (r y) (r x) →
              r x / (5 / 3) ≤ r y ∧ r y ≤ (5 / 3) * r x) →
            (∀ x ∈ S, hausdorffEDist (T ∩ ball x (r x / Γ))
              ((AffineSubspace.mk' x (P x) : Set H) ∩ ball x (r x / Γ)) ≤
                ENNReal.ofReal (Γ * r x)) →
            ∃ a : H → H, ContDiffOn ℝ ∞ a (⋃ x ∈ S, ball x (r x)) ∧
              ∀ x ∈ S, ∀ z ∈ ball x (r x),
                ‖a z - (x + (P x).starProjection (z - x))‖ ≤ Ξ st Γ * r x ∧
                DifferentiableAt ℝ a z ∧
                ‖fderiv ℝ a z - (P x).starProjection‖ ≤ Ξ st Γ ∧
                (∀ (Kk : Submodule ℝ H) (c : H),
                  (∀ i ∈ S, (closedBall i (80 * (Ξ st Γ)⁻¹ * r i) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * r x)).Nonempty →
                    Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                  Kk.starProjection (a z) = c) ∧
                ∀ ℓ : H →L[ℝ] ℝ,
                  (∀ i ∈ S, (closedBall i (80 * (Ξ st Γ)⁻¹ * r i) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * r x)).Nonempty →
                    P i ≤ LinearMap.ker (ℓ : H →ₗ[ℝ] ℝ)) →
                  ∀ R₀ β : ℝ,
                  (∀ i ∈ S, (closedBall i (80 * (Ξ st Γ)⁻¹ * r i) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * r x)).Nonempty → |ℓ i - R₀| ≤ β) →
                  |ℓ (a z) - R₀| ≤ β ∧ ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / r x) ∧
      ∀ (C : Fin 3 → ℝ), (∀ j, 0 < C j) → ∀ cadj : ℝ, 0 < cadj →
      ∃ c Γ S e : Fin 3 → ℝ,
        let Ω : ℝ := max 1 (max (C 0) (max (C 1) (C 2)))
        let α : Fin 3 → ℝ := fun j =>
          min (c j / (16 * (1 + gafCutoffConstant) * (1 + gafDerivativeBound)))
            ((1 / 2) / (8 * (1 + gafDerivativeBound)))
        let t : Fin 3 → ℝ := fun j => min (3 * S j / 10) (min (α j) 1)
        (c 2 < cadj ∧ c 2 < 1 / 1000 ∧ c 2 < 1 / 512) ∧
        (c 1 ≤ c 2 ∧ c 1 ≤ t 2 ∧ c 1 ≤ 4 * gafKappa / 5 ∧ c 1 ≤ 1 / 1000 ∧ c 1 ≤ 1 / 512) ∧
        (c 0 ≤ c 1 ∧ c 0 ≤ t 1 ∧ c 0 ≤ 4 * gafKappa / 5 ∧ c 0 ≤ 1 / 1000 ∧ c 0 ≤ 1 / 512) ∧
        ∀ j, (Γ j < θ j ∧ 0 < c j ∧ c j ≤ 1 ∧ 0 < Γ j ∧ Γ j ≤ c j / 16 ∧ Ξ j (Γ j) < 1 / 10 ∧
            Ξ j (Γ j) < α j ∧ Ξ j (Γ j) < 1 / (1000 * (Ω + 1)) ∧
            0 < S j ∧ S j < 1 / 2 ∧ S j < Ξ j (Γ j) / 10000 ∧ S j < Γ j / 200 ∧
            S j < Γ j ^ 3 / (100 * C j) ∧
            0 < e j ∧ e j < 1 / 100 ∧ e j < Γ j * S j / 100 ∧ e j < S j / 1000 ∧
            2 * e j < 1 / (48 * Ω)) ∧
          (∀ E H ν σ : ℝ, 0 ≤ E → E ≤ t j → 0 ≤ H → H ≤ t j → ν ≤ Γ j → σ ≤ 1 / 2 →
            let a := (5 / 3 : ℝ) * Ξ j (Γ j) * σ + (1 + Ξ j (Γ j)) * E
            E + a < c j ∧ a * gafCutoffConstant * (gafDerivativeBound + H) +
                Ξ j (Γ j) * (gafDerivativeBound + H) + ν + 2 * H < c j ∧
              Ξ j (Γ j) * (gafDerivativeBound + H) + H < 1 / 2) ∧
          (∀ ν : ℝ, ν ≤ e j → ν + e j ≤ 1 / (48 * Ω)) ∧
          (∀ R rx : ℝ, 0 < R → 9 / 20 * S j * R ≤ rx →
            (2 * e j + 25 / 12 * (1 + Ω) * Ξ j (Γ j) * S j) * R < S j * R / 100 ∧
              S j * R / 100 < rx / 4 ∧ Ξ j (Γ j) < 1 / (2 * Ω)) := by
  choose θ hθ Ξ hΞ using fun st : Fin 3 => shared_modulus (gafStageDim st) K
  have hpos : ∀ st Γ, 0 < Γ → Γ < θ st → 0 < Ξ st Γ := fun st Γ hΓ hθΓ => by
    obtain ⟨m, hm⟩ := ((hΞ st).2 Γ hΓ hθΓ).1
    rw [hm]
    positivity
  have hle : ∀ st Γ, 0 < Γ → Γ < θ st → Ξ st Γ ≤ 1 := fun st Γ hΓ hθΓ => by
    obtain ⟨m, hm⟩ := ((hΞ st).2 Γ hΓ hθΓ).1
    rw [hm]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨θ, Ξ, fun st => ⟨hθ st, (hΞ st).1, fun Γ hΓ hθΓ =>
    ⟨hpos st Γ hΓ hθΓ, hle st Γ hΓ hθΓ, ((hΞ st).2 Γ hΓ hθΓ).2⟩⟩, fun C hC cadj hcadj => ?_⟩
  have hΩ : (1 : ℝ) ≤ max 1 (max (C 0) (max (C 1) (C 2))) := le_max_left _ _
  obtain ⟨c, Γ, S, e, h⟩ := exists_three_stage_adjustment_choice_below Ξ θ hθ hpos
    (fun st => (hΞ st).1) C hcadj gafCutoffConstant_nonneg gafKappa_pos
    (zero_le_one.trans one_le_gafDerivativeBound) hΩ hC
  obtain ⟨h2, h1, h0, hstage⟩ := h
  refine ⟨c, Γ, S, e, h2, h1, h0, fun j => ?_⟩
  obtain ⟨hfacts, hbud⟩ := hstage j
  obtain ⟨hθj, -, -, hΓ, -, -, -, hΞΩ, hS, -, -, -, -, -, -, -, he, h2e⟩ := id hfacts
  refine ⟨hfacts, hbud, fun ν hν => by linarith, fun R rx hR hrx => ?_⟩
  exact one_sheet_proximity_budget hΩ hS hR he.le (hpos j (Γ j) hΓ hθj).le hΞΩ.le hrx

end
end SharedAdjustmentModulus

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN LocalChartAtlas.instMetricC

private theorem shared_budget_radius_bound_GAFS4 {ξ sg : ℝ} (hξ : 0 < ξ)
    (hsg : sg ≤ ξ / 640) : 128 * ξ⁻¹ * sg ≤ 1 / 5 := by
  calc
    128 * ξ⁻¹ * sg ≤ 128 * ξ⁻¹ * (ξ / 640) :=
      mul_le_mul_of_nonneg_left hsg
        (mul_nonneg (by norm_num) (inv_nonneg.mpr (le_of_lt hξ)))
    _ = 1 / 5 := by
      rw [← mul_div_assoc, mul_assoc, inv_mul_cancel₀ (ne_of_gt hξ), mul_one]
      norm_num

theorem row_nearest_shared (K : ℕ) :
    ∃ (θ : Fin 3 → ℝ) (Ξ : Fin 3 → ℝ → ℝ),
      (∀ st : Fin 3, 0 < θ st ∧ Tendsto (Ξ st) (𝓝[>] 0) (𝓝 0) ∧
        ∀ Γ, 0 < Γ → Γ < θ st → 0 < Ξ st Γ ∧ Ξ st Γ ≤ 1 ∧
          smoothingModulusAt (gafStageDim st) K (5 / 3) (Ξ st) Γ ∧
          Γ * ((80 * (5 / 3) + 31) * (Ξ st Γ)⁻¹ + 2) < 1 ∧ ∃ cw : ℝ, 0 ≤ cw ∧
          ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
            [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
            (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
            (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
            (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
            (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
              εr e T V vs ζ Λz),
            0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
            1000000 * Δ * Λ < 1 / 100000 →
            ∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
            (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
              cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
                (sel x) = x) →
            ∀ sg : ℝ, 0 < sg → sg ≤ Ξ st Γ / 640 →
            ∀ plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
              Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
            (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
              Module.finrank ℝ (plane x) = gafStageDim st) →
            (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
              hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
                  ball x (sg * ρ (sel x) / Γ))
                ((AffineSubspace.mk' x (plane x) :
                    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                  ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) →
            ∃ a : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
                DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
              ContDiffOn ℝ ∞ a (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st,
                ball x (sg * ρ (sel x))) ∧
              ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
                ‖a z - (x + (plane x).starProjection (z - x))‖ ≤ Ξ st Γ * (sg * ρ (sel x)) ∧
                DifferentiableAt ℝ a z ∧
                ‖fderiv ℝ a z - (plane x).starProjection‖ ≤ Ξ st Γ ∧
                (∀ (Kk : Submodule ℝ
                    (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
                  (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
                  (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
                    (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty →
                    Kk.starProjection i = c ∧ plane i ≤ Kkᗮ) →
                  Kk.starProjection (a z) = c) ∧
                ∀ ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ,
                  (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
                    (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty →
                    plane i ≤ LinearMap.ker (ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace
                      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) →
                  ∀ R₀ β : ℝ,
                  (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
                    (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty →
                    |ℓ i - R₀| ≤ β) →
                  |ℓ (a z) - R₀| ≤ β ∧
                    ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / (sg * ρ (sel x))) ∧
      ∀ (C : Fin 3 → ℝ), (∀ j, 0 < C j) → ∀ cadj : ℝ, 0 < cadj →
      ∃ c Γ S e : Fin 3 → ℝ,
        let Ω : ℝ := max 1 (max (C 0) (max (C 1) (C 2)))
        let α : Fin 3 → ℝ := fun j =>
          min (c j / (16 * (1 + gafCutoffConstant) * (1 + gafDerivativeBound)))
            ((1 / 2) / (8 * (1 + gafDerivativeBound)))
        let t : Fin 3 → ℝ := fun j => min (3 * S j / 10) (min (α j) 1)
        (c 2 < cadj ∧ c 2 < 1 / 1000 ∧ c 2 < 1 / 512) ∧
        (c 1 ≤ c 2 ∧ c 1 ≤ t 2 ∧ c 1 ≤ 4 * gafKappa / 5 ∧ c 1 ≤ 1 / 1000 ∧ c 1 ≤ 1 / 512) ∧
        (c 0 ≤ c 1 ∧ c 0 ≤ t 1 ∧ c 0 ≤ 4 * gafKappa / 5 ∧ c 0 ≤ 1 / 1000 ∧ c 0 ≤ 1 / 512) ∧
        ∀ j, (Γ j < θ j ∧ 0 < c j ∧ c j ≤ 1 ∧ 0 < Γ j ∧ Γ j ≤ c j / 16 ∧ Ξ j (Γ j) < 1 / 10 ∧
            Ξ j (Γ j) < α j ∧ Ξ j (Γ j) < 1 / (1000 * (Ω + 1)) ∧
            0 < S j ∧ S j < 1 / 2 ∧ S j < Ξ j (Γ j) / 10000 ∧ S j < Γ j / 200 ∧
            S j < Γ j ^ 3 / (100 * C j) ∧
            0 < e j ∧ e j < 1 / 100 ∧ e j < Γ j * S j / 100 ∧ e j < S j / 1000 ∧
            2 * e j < 1 / (48 * Ω)) ∧
          (∀ E H ν σ : ℝ, 0 ≤ E → E ≤ t j → 0 ≤ H → H ≤ t j → ν ≤ Γ j → σ ≤ 1 / 2 →
            let a := (5 / 3 : ℝ) * Ξ j (Γ j) * σ + (1 + Ξ j (Γ j)) * E
            E + a < c j ∧ a * gafCutoffConstant * (gafDerivativeBound + H) +
                Ξ j (Γ j) * (gafDerivativeBound + H) + ν + 2 * H < c j ∧
              Ξ j (Γ j) * (gafDerivativeBound + H) + H < 1 / 2) ∧
          (∀ ν : ℝ, ν ≤ e j → ν + e j ≤ 1 / (48 * Ω)) ∧
          (∀ R rx : ℝ, 0 < R → 9 / 20 * S j * R ≤ rx →
            (2 * e j + 25 / 12 * (1 + Ω) * Ξ j (Γ j) * S j) * R < S j * R / 100 ∧
              S j * R / 100 < rx / 4 ∧ Ξ j (Γ j) < 1 / (2 * Ω)) := by
  let shared := row_nearest_shared_abstract K
  let θ := Classical.choose shared
  let Ξ := Classical.choose (Classical.choose_spec shared)
  have hshared := Classical.choose_spec (Classical.choose_spec shared)
  have hnear := hshared.1
  have hchoice := hshared.2
  refine ⟨θ, Ξ, fun st => ⟨(hnear st).1, (hnear st).2.1, fun Γ hΓ hθΓ => ?_⟩, hchoice⟩
  have hst := (hnear st).2.2 Γ hΓ hθΓ
  have hΞ := hst.1
  have hΞ1 := hst.2.1
  have hat := hst.2.2.1
  have hint := hst.2.2.2.1
  let cw := Classical.choose hst.2.2.2.2
  have hcw := (Classical.choose_spec hst.2.2.2.2).1
  have habs := (Classical.choose_spec hst.2.2.2.2).2
  refine ⟨hΞ, hΞ1, hat, hint, cw, hcw, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hsgΞ plane hdim hcloud
  have hmo : 128 * (Ξ st Γ)⁻¹ * sg ≤ 1 / 5 :=
    shared_budget_radius_bound_GAFS4 hΞ hsgΞ
  have hin := stage_inputs P.toLocalChartAtlas hΛ hΔ hμ hτ he hLΛ st sel hsel hΞ hsg
    hmo
  have hR := Classical.choose_spec (Classical.choose_spec hin.2.2.1)
  apply habs
  · exact hin.1
  · exact hin.2.1
  · exact hdim
  · exact hR.1
  · exact hR.2.1
  · exact hR.2.2
  · exact hin.2.2.2
  · exact hcloud

theorem row_nearest_shared_budget (K : ℕ) :
    ∃ (θ : Fin 3 → ℝ) (Ξ : Fin 3 → ℝ → ℝ) (cwb : Fin 3 → ℝ → ℝ),
      (∀ st : Fin 3, 0 < θ st ∧ Tendsto (Ξ st) (𝓝[>] 0) (𝓝 0) ∧
        ∀ Γ, 0 < Γ → Γ < θ st → 0 < Ξ st Γ ∧ Ξ st Γ ≤ 1 ∧
          smoothingModulusAt (gafStageDim st) K (5 / 3) (Ξ st) Γ ∧
          Γ * ((80 * (5 / 3) + 31) * (Ξ st Γ)⁻¹ + 2) < 1 ∧ 0 ≤ cwb st (Ξ st Γ)⁻¹ ∧
          ∃ cw : ℝ, 0 ≤ cw ∧
          ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
            [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
            (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
            (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (Δ σs : ℝ) (K : ℕ)
            (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
            (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
              εr e T V vs ζ Λz),
            0 ≤ Λ → 1 ≤ Δ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → e ≤ 1 / 8 →
            1000000 * Δ * Λ < 1 / 100000 →
            ∀ sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
            (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
              cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
                (sel x) = x) →
            ∀ sg : ℝ, 0 < sg → sg ≤ Ξ st Γ / 640 →
            ∀ plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
              Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
            (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
              Module.finrank ℝ (plane x) = gafStageDim st) →
            (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
              hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
                  ball x (sg * ρ (sel x) / Γ))
                ((AffineSubspace.mk' x (plane x) :
                    Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                  ball x (sg * ρ (sel x) / Γ)) ≤ ENNReal.ofReal (Γ * (sg * ρ (sel x)))) →
            (∃ a : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
                DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
              ContDiffOn ℝ ∞ a (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st,
                ball x (sg * ρ (sel x))) ∧
              ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
                ‖a z - (x + (plane x).starProjection (z - x))‖ ≤ Ξ st Γ * (sg * ρ (sel x)) ∧
                DifferentiableAt ℝ a z ∧
                ‖fderiv ℝ a z - (plane x).starProjection‖ ≤ Ξ st Γ ∧
                (∀ (Kk : Submodule ℝ
                    (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
                  (c : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
                  (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
                    (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty →
                    Kk.starProjection i = c ∧ plane i ≤ Kkᗮ) →
                  Kk.starProjection (a z) = c) ∧
                ∀ ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ,
                  (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
                    (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty →
                    plane i ≤ LinearMap.ker (ℓ : DifferentialGeometry.Geometry.Metric.BlockSpace
                      (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) →
                  ∀ R₀ β : ℝ,
                  (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
                    (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty →
                    |ℓ i - R₀| ≤ β) →
                  |ℓ (a z) - R₀| ≤ β ∧
                    ‖ℓ.comp (fderiv ℝ a z)‖ ≤ 2 * cw * β / (sg * ρ (sel x))) ∧
            ∀ (I : Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
              (hI : I.Finite), I ⊆ gafCloud P.toLocalChartFamily P.zero st →
              I.PairwiseDisjoint (fun i => ball i (sg * ρ (sel i))) →
              (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
                ((I ∩ {i | (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                    ball x (30 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty}).ncard : ℝ) ≤
                  (⌈(1 + 2 * (5 / 3) * 165 * (Ξ st Γ)⁻¹) ^ gafStageDim st⌉₊ : ℝ) ∧
                ∀ i ∈ I, (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                    ball x (30 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty →
                  sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel i) ∧
                  sg * ρ (sel i) ≤ (5 / 3) * (sg * ρ (sel x)) ∧
                  dist i x < 165 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x))) ∧
              ((⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st,
                  ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))) ⊆
                ⋃ i ∈ I, ball i (20 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) →
                ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
                ∀ y ∈ ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x))),
                  (∑ i ∈ hI.toFinset, ‖fderiv ℝ (fun y' =>
                      ballCutoff i (40 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i)))
                        (2 * (40 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i)))) y' /
                      (∑ a ∈ hI.toFinset, ballCutoff a (40 * (Ξ st Γ)⁻¹ * (sg * ρ (sel a)))
                        (2 * (40 * (Ξ st Γ)⁻¹ * (sg * ρ (sel a)))) y')) y‖) ≤
                    cwb st (Ξ st Γ)⁻¹ / (sg * ρ (sel x)))) ∧
      ∀ (C : Fin 3 → ℝ), (∀ j, 0 < C j) → ∀ cadj : ℝ, 0 < cadj →
      ∃ c Γ S e : Fin 3 → ℝ,
        let Ω : ℝ := max 1 (max (C 0) (max (C 1) (C 2)))
        let α : Fin 3 → ℝ := fun j =>
          min (c j / (16 * (1 + gafCutoffConstant) * (1 + gafDerivativeBound)))
            ((1 / 2) / (8 * (1 + gafDerivativeBound)))
        let t : Fin 3 → ℝ := fun j => min (3 * S j / 10) (min (α j) 1)
        (c 2 < cadj ∧ c 2 < 1 / 1000 ∧ c 2 < 1 / 512) ∧
        (c 1 ≤ c 2 ∧ c 1 ≤ t 2 ∧ c 1 ≤ 4 * gafKappa / 5 ∧ c 1 ≤ 1 / 1000 ∧ c 1 ≤ 1 / 512) ∧
        (c 0 ≤ c 1 ∧ c 0 ≤ t 1 ∧ c 0 ≤ 4 * gafKappa / 5 ∧ c 0 ≤ 1 / 1000 ∧ c 0 ≤ 1 / 512) ∧
        ∀ j, (Γ j < θ j ∧ 0 < c j ∧ c j ≤ 1 ∧ 0 < Γ j ∧ Γ j ≤ c j / 16 ∧ Ξ j (Γ j) < 1 / 10 ∧
            Ξ j (Γ j) < α j ∧ Ξ j (Γ j) < 1 / (1000 * (Ω + 1)) ∧
            0 < S j ∧ S j < 1 / 2 ∧ S j < Ξ j (Γ j) / 10000 ∧ S j < Γ j / 200 ∧
            S j < Γ j ^ 3 / (100 * C j) ∧
            0 < e j ∧ e j < 1 / 100 ∧ e j < Γ j * S j / 100 ∧ e j < S j / 1000 ∧
            2 * e j < 1 / (48 * Ω)) ∧
          (∀ E H ν σ : ℝ, 0 ≤ E → E ≤ t j → 0 ≤ H → H ≤ t j → ν ≤ Γ j → σ ≤ 1 / 2 →
            let a := (5 / 3 : ℝ) * Ξ j (Γ j) * σ + (1 + Ξ j (Γ j)) * E
            E + a < c j ∧ a * gafCutoffConstant * (gafDerivativeBound + H) +
                Ξ j (Γ j) * (gafDerivativeBound + H) + ν + 2 * H < c j ∧
              Ξ j (Γ j) * (gafDerivativeBound + H) + H < 1 / 2) ∧
          (∀ ν : ℝ, ν ≤ e j → ν + e j ≤ 1 / (48 * Ω)) ∧
          (∀ R rx : ℝ, 0 < R → 9 / 20 * S j * R ≤ rx →
            (2 * e j + 25 / 12 * (1 + Ω) * Ξ j (Γ j) * S j) * R < S j * R / 100 ∧
              S j * R / 100 < rx / 4 ∧ Ξ j (Γ j) < 1 / (2 * Ω)) := by
  let shared := row_nearest_shared K
  let θ := Classical.choose shared
  let Ξ := Classical.choose (Classical.choose_spec shared)
  have hshared := Classical.choose_spec (Classical.choose_spec shared)
  have hnear := hshared.1
  have hchoice := hshared.2
  let budgets := nb_cw_stage_selection
  let cwb := Classical.choose budgets
  have hcwb := Classical.choose_spec budgets
  refine ⟨θ, Ξ, cwb, fun st => ⟨(hnear st).1, (hnear st).2.1, fun Γ hΓ hθΓ => ?_⟩, hchoice⟩
  have hst := (hnear st).2.2 Γ hΓ hθΓ
  have hΞ := hst.1
  have hΞ1 := hst.2.1
  have hat := hst.2.2.1
  have hint := hst.2.2.2.1
  let cw := Classical.choose hst.2.2.2.2
  have hcw := (Classical.choose_spec hst.2.2.2.2).1
  have hrow := (Classical.choose_spec hst.2.2.2.2).2
  have hbb : 1 ≤ (Ξ st Γ)⁻¹ := (one_le_inv₀ hΞ).mpr hΞ1
  have hbudget := hcwb st (Ξ st Γ)⁻¹ hbb
  have hcwb0 := hbudget.1
  have hbud := hbudget.2
  refine ⟨hΞ, hΞ1, hat, hint, hcwb0, cw, hcw, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hsgΞ plane hdim hcloud
  have hmo : 128 * (Ξ st Γ)⁻¹ * sg ≤ 1 / 5 :=
    shared_budget_radius_bound_GAFS4 hΞ hsgΞ
  exact ⟨hrow X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
      hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hsgΞ plane hdim hcloud,
    hbud X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
      hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hmo Γ hΓ hint plane hdim hcloud⟩

end DifferentialGeometry.Geometry.Collapse
