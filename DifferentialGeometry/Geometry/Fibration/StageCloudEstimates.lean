module

public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyCurvatureEdgeSections
public import DifferentialGeometry.Geometry.Fibration.StageClouds
public import DifferentialGeometry.Geometry.Metric.LargeCloudStageMean
public import DifferentialGeometry.Geometry.Metric.CloudManifold
public import DifferentialGeometry.Geometry.Fibration.StageCloudBudgetInterior
public import DifferentialGeometry.Geometry.Collapse.Centres
public import DifferentialGeometry.Geometry.Fibration.StageEdgeTest
public import DifferentialGeometry.Geometry.Fibration.StageFirstTest
public import DifferentialGeometry.Geometry.Fibration.StageSlimTestApplications
public import DifferentialGeometry.Geometry.Metric.LargeCloudAffineMarkerLocality
public import DifferentialGeometry.Analysis.InnerProductSpace.Projection
import all Mathlib.Geometry.Manifold.Submersion
public import DifferentialGeometry.Topology.Manifold.SmoothExtension

@[expose] public section

section StageCloudBudgetSource

set_option autoImplicit false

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem nb_cw_stage_cloud :
    ∃ cw : Fin 3 → ℝ → ℝ, ∀ st : Fin 3, ∀ bb : ℝ, 1 ≤ bb → 0 ≤ cw st bb ∧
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
        ∀ sg : ℝ, 0 < sg → 128 * bb * sg ≤ 1 / 5 →
        ∀ Γ : ℝ, 0 < Γ → Γ ≤ min (1 / (8 * (5 / 3)))
          (min (1 / (4 * (128 * bb * (5 / 3) + 3))) (1 / (8 * (5 / 3 + 1)))) →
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
        (∃ T' : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
          T' ⊆ gafCloud P.toLocalChartFamily P.zero st ∧ T'.Finite ∧
          T'.PairwiseDisjoint (fun i => ball i (sg * ρ (sel i))) ∧
          (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∃ i ∈ T',
            dist x i < 3 * (sg * ρ (sel i)) ∧ sg * ρ (sel x) ≤ 2 * (sg * ρ (sel i))) ∧
          (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st, ball x (8 * bb * (sg * ρ (sel x)))) ⊆
            ⋃ i ∈ T', ball i (20 * bb * (sg * ρ (sel i))) ∧
          (⋃ i ∈ T', ball i (20 * bb * (sg * ρ (sel i)))) ⊆
            ⋃ i ∈ T', ball i (30 * bb * (sg * ρ (sel i)))) ∧
        ∀ (I : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
          (hI : I.Finite), I ⊆ gafCloud P.toLocalChartFamily P.zero st →
          I.PairwiseDisjoint (fun i => ball i (sg * ρ (sel i))) →
          (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
            ((I ∩ {i | (closedBall i (80 * bb * (sg * ρ (sel i))) ∩
                ball x (30 * bb * (sg * ρ (sel x)))).Nonempty}).ncard : ℝ) ≤
              (⌈(1 + 2 * (5 / 3) * 165 * bb) ^ gafStageDim st⌉₊ : ℝ) ∧
            ∀ i ∈ I, (closedBall i (80 * bb * (sg * ρ (sel i))) ∩
                ball x (30 * bb * (sg * ρ (sel x)))).Nonempty →
              sg * ρ (sel x) / (5 / 3) ≤ sg * ρ (sel i) ∧
              sg * ρ (sel i) ≤ (5 / 3) * (sg * ρ (sel x)) ∧
              dist i x < 165 * bb * (sg * ρ (sel x))) ∧
          ((⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st,
              ball x (8 * bb * (sg * ρ (sel x)))) ⊆
            ⋃ i ∈ I, ball i (20 * bb * (sg * ρ (sel i))) →
            ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
            ∀ y ∈ ball x (8 * bb * (sg * ρ (sel x))),
              (∑ i ∈ hI.toFinset, ‖fderiv ℝ (fun y' => ballCutoff i (40 * bb * (sg * ρ (sel i)))
                  (2 * (40 * bb * (sg * ρ (sel i)))) y' / (∑ a ∈ hI.toFinset,
                    ballCutoff a (40 * bb * (sg * ρ (sel a))) (2 * (40 * bb * (sg * ρ (sel a))))
                      y')) y‖) ≤ cw st bb / (sg * ρ (sel x))) := by
  have hex := fun (st : Fin 3) (bb : ℝ) => DifferentialGeometry.MetricGeometry.CloudManifold.stage_cloud_budget_kernel (gafStageDim st) bb
  choose cw hcw using hex
  refine ⟨cw, fun st bb hbb => ⟨(hcw st bb).1, ?_⟩⟩
  have hK := (hcw st bb).2 hbb
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hbsg Γ hΓ hds plane hdim hcloud
  have hbinv : 0 < bb⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hbb)
  have hmo : 128 * bb⁻¹⁻¹ * sg ≤ 1 / 5 := by rwa [inv_inv]
  have hin := stage_inputs P.toLocalChartAtlas hΛ hΔ hμ hτ he hLΛ st sel hsel hbinv
    hsg hmo
  have hR := Classical.choose_spec (Classical.choose_spec hin.2.2.1)
  exact hK (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (gafCloud P.toLocalChartFamily P.zero st) (gafCloudEnlarged P.toLocalChartFamily P.zero st)
    hin.1 hin.2.1 (fun x => sg * ρ (sel x)) _ _ hR.1 hR.2.1 hR.2.2 plane hdim
    (fun x hx y hy hd => hin.2.2.2 x (hin.1 hx) y (hin.1 hy) (by rwa [inv_inv])) Γ hΓ hds hcloud

end DifferentialGeometry.Geometry.Collapse
end
end StageCloudBudgetSource

section StageCloudBudgetInteriorApplicationsSource

set_option autoImplicit false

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

theorem stage_buffer_radius_interior {bb Γ sg : ℝ} (hbb : 1 ≤ bb) (hΓ : 0 < Γ)
    (hsgΓ : sg < Γ / 200) (hint : Γ * ((80 * (5 / 3) + 31) * bb + 2) < 1) :
    128 * bb * sg ≤ 1 / 5 := by
  have h2 : bb * sg ≤ bb * (Γ / 200) := mul_le_mul_of_nonneg_left hsgΓ.le (by linarith)
  nlinarith

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN
  LocalChartAtlas.instMetricC

theorem row_nb_cw_interior {Δ β₂ ν : ℝ} (hΔ : 1200 ≤ Δ) (hβ₂ : 0 < β₂)
    (hβ₂1 : β₂ < 1 / 1000000) (hν : 0 < ν) (hν1 : ν < 1) (Γ sg eg : Fin 3 → ℝ)
    (hΓ : ∀ st, 0 < Γ st ∧ Γ st < 1)
    (hsg : ∀ st, 0 < sg st ∧ sg st < min (Γ st / 200) (Γ st ^ 3 / (100 * gafGraphConst st)))
    (heg : ∀ st, 0 < eg st ∧
      eg st < min (1 / 100) (min (Γ st * sg st / 100) (sg st / 1000)))
    (bb : Fin 3 → ℝ) (hbb : ∀ st, 1 ≤ bb st)
    (hΓb : ∀ st, Γ st * ((80 * (5 / 3) + 31) * bb st + 2) < 1) :
    ∃ cw : Fin 3 → ℝ, (∀ st, 0 ≤ cw st) ∧
    ∃ σ η₂ γ₀ ηc θ η₁ θs Lc η₀ Lc' η₀' : ℝ,
      (0 < σ ∧ σ ≤ 1 / 1000 ∧ 0 < η₂ ∧ 0 < γ₀ ∧ 0 < ηc ∧ 0 < θ ∧ θ < 1 ∧ 0 < η₁ ∧
        0 < θs ∧ θs < 1 ∧ 0 < Lc ∧ 0 < η₀ ∧ 0 < Lc' ∧ 0 < η₀') ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θ ^ 2 / 1000 → μ * Δ ≤ θ / 100 →
        3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ →
        βc ≤ ηc → b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θ ^ 2 / 1000 → vs ≤ θ / 100 → 0 < ζ →
        ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
        1000 * tcpGraphConst * Δ * Λ < eg 0 →
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
        ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θs / (100 * (1000000 * Δ)) →
        b ≤ η₀' → s < 1 / 1000000 → β 1 ≤ η₀' → Lc' ≤ Lmax →
        σc ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg 1 / (20 * egpGraphConst) / 100 →
        σs ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg 1 / (20 * egpGraphConst) / 100 →
        ζ ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg 1 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∀ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
        (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
            (sel st x) = x) →
        ∃ plane : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
            Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
          ∀ st,
          (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
            Module.finrank ℝ (plane st x) = gafStageDim st ∧
            plane st x ≤ gafStageQ P.toLocalChartFamily P.zero st ∧
            hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
                ball x (sg st * ρ (sel st x) / Γ st))
              ((AffineSubspace.mk' x (plane st x) :
                  Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                ball x (sg st * ρ (sel st x) / Γ st)) ≤
              ENNReal.ofReal (Γ st * (sg st * ρ (sel st x)))) ∧
          ∀ (I : Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
            (hI : I.Finite), I ⊆ gafCloud P.toLocalChartFamily P.zero st →
            I.PairwiseDisjoint (fun i => ball i (sg st * ρ (sel st i))) →
            (∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
              ((I ∩ {i | (closedBall i (80 * bb st * (sg st * ρ (sel st i))) ∩
                  ball x (30 * bb st * (sg st * ρ (sel st x)))).Nonempty}).ncard : ℝ) ≤
                (⌈(1 + 2 * (5 / 3) * 165 * bb st) ^ gafStageDim st⌉₊ : ℝ) ∧
              ∀ i ∈ I, (closedBall i (80 * bb st * (sg st * ρ (sel st i))) ∩
                  ball x (30 * bb st * (sg st * ρ (sel st x)))).Nonempty →
                sg st * ρ (sel st x) / (5 / 3) ≤ sg st * ρ (sel st i) ∧
                sg st * ρ (sel st i) ≤ (5 / 3) * (sg st * ρ (sel st x)) ∧
                dist i x < 165 * bb st * (sg st * ρ (sel st x))) ∧
            ((⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st,
                ball x (8 * bb st * (sg st * ρ (sel st x)))) ⊆
              ⋃ i ∈ I, ball i (20 * bb st * (sg st * ρ (sel st i))) →
              ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
              ∀ y ∈ ball x (8 * bb st * (sg st * ρ (sel st x))),
                (∑ i ∈ hI.toFinset, ‖fderiv ℝ (fun y' =>
                    ballCutoff i (40 * bb st * (sg st * ρ (sel st i)))
                      (2 * (40 * bb st * (sg st * ρ (sel st i)))) y' / (∑ a ∈ hI.toFinset,
                      ballCutoff a (40 * bb st * (sg st * ρ (sel st a)))
                        (2 * (40 * bb st * (sg st * ρ (sel st a)))) y')) y‖) ≤
                  cw st / (sg st * ρ (sel st x))) := by
  obtain ⟨σ, η₂, γ₀, ηc, θ, η₁, θs, Lc, η₀, Lc', η₀', hpos, hrow⟩ :=
    exists_cloud_plane_approximation hΔ hβ₂ hβ₂1 hν hν1 Γ sg eg hΓ hsg heg
  refine ⟨fun st => nb_cw_stage_selection.choose st (bb st),
    fun st => (nb_cw_stage_selection.choose_spec st (bb st) (hbb st)).1,
    σ, η₂, γ₀, ηc, θ, η₁, θs, Lc, η₀, Lc', η₀', hpos, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25
    t26 t27 t28 t29 t30 t31 s1 s2 s3 s4 s5 s6 s7 s8 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 sel hsel
  have hres := hrow X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz P t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22
    t23 t24 t25 t26 t27 t28 t29 t30 t31 s1 s2 s3 s4 s5 s6 s7 s8 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    sel hsel
  refine ⟨hres.choose, ?_⟩
  intro st
  have hA := hres.choose_spec st
  refine ⟨hA, ?_⟩
  intro I hI hIS hdisj
  have hsgb : 128 * bb st * sg st ≤ 1 / 5 :=
    stage_buffer_radius_interior (hbb st) (hΓ st).1
      (lt_of_lt_of_le (hsg st).2 (min_le_left _ _))
      (hΓb st)
  have hpart := (nb_cw_stage_selection.choose_spec st (bb st) (hbb st)).2
    X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
  have hpart2 := hpart t1 (le_trans (by norm_num : (1 : ℝ) ≤ 1200) hΔ) t2 t3
    (le_of_lt (lt_trans t6 (by norm_num : (1 / 40 : ℝ) < 1 / 8))) t4 (sel st) (hsel st) (sg st)
    (hsg st).1 hsgb (Γ st) (hΓ st).1 (hΓb st)
  exact hpart2 (hres.choose st) (fun x hx => (hA x hx).1) (fun x hx => (hA x hx).2.2)
    I hI hIS hdisj

end DifferentialGeometry.Geometry.Collapse
end
end StageCloudBudgetInteriorApplicationsSource

section StageCloudOrderParametersSource

set_option autoImplicit false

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN LocalChartAtlas.instMetricC

theorem row_order_vacuous :
    ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 → ∃ σ η₂ : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ 0 < η₂ ∧
      ∀ β : ℕ → ℝ, 3 * β 2 ≤ σ → β 2 ≤ η₂ → β 2 = β₂ → False := by
  intro β₂ hβ₂ hβ₂1
  refine ⟨β₂ / 4, 1, by positivity, by linarith, one_pos, fun β h1 _ h3 => ?_⟩
  rw [h3] at h1
  linarith

theorem row_order_satisfiable {σ η₂ : ℝ} (hσ : 0 < σ) (hη₂ : 0 < η₂) :
    ∃ β₂ : ℝ, 0 < β₂ ∧ β₂ < 1 / 1000000 ∧ 3 * β₂ ≤ σ ∧ β₂ ≤ η₂ := by
  refine ⟨min (min (σ / 3) η₂) (1 / 2000000), by positivity, ?_, ?_, ?_⟩
  · linarith [min_le_right (min (σ / 3) η₂) (1 / 2000000)]
  · linarith [min_le_left (min (σ / 3) η₂) (1 / 2000000), min_le_left (σ / 3) η₂]
  · exact (min_le_left _ _).trans (min_le_right _ _)

theorem exists_stageOrderParameters {Δ ν : ℝ} (hΔ : 1200 ≤ Δ) (hν : 0 < ν) (hν1 : ν < 1)
    (Γ sg eg : Fin 3 → ℝ) (hΓ : ∀ st, 0 < Γ st ∧ Γ st < 1)
    (hsg : ∀ st, 0 < sg st ∧ sg st < min (Γ st / 200) (Γ st ^ 3 / (100 * gafGraphConst st)))
    (heg : ∀ st, 0 < eg st ∧
      eg st < min (1 / 100) (min (Γ st * sg st / 100) (sg st / 1000))) :
    ∃ σ η₂ γ₀ ηc θ η₁ : ℝ,
      (0 < σ ∧ σ ≤ 1 / 1000 ∧ 0 < η₂ ∧ 0 < γ₀ ∧ 0 < ηc ∧ 0 < θ ∧ θ < 1 ∧ 0 < η₁) ∧
      ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 →
      ∃ θs Lc η₀ Lc' η₀' : ℝ, (0 < θs ∧ θs < 1 ∧ 0 < Lc ∧ 0 < η₀ ∧ 0 < Lc' ∧ 0 < η₀') ∧
      ∀ (X : Type) [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] (g : SmoothRiemannianMetric 𝓘(ℝ, E3) X)
        (hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b))
        (ρ : X → ℝ) (hρ : ∀ p, 0 < ρ p) (Λ : ℝ) (β : ℕ → ℝ) (σs : ℝ) (K : ℕ)
        (σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ)
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θ ^ 2 / 1000 → μ * Δ ≤ θ / 100 →
        3 * ν ≤ β 3 → β 3 < 1 → 3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ →
        βc ≤ ηc → b ≤ η₁ → β 1 ≤ η₁ → 0 < σs → σs ≤ θ ^ 2 / 1000 → vs ≤ θ / 100 → 0 < ζ →
        ζ ≤ θ ^ 2 / 1000 → εr ≤ θ / 100 → 20 * Λz ≤ T → σ⁻¹ ≤ Lmax →
        1000 * tcpGraphConst * Δ * Λ < eg 0 →
        β 2 = β₂ → β 1 ≤ η₀ → Lc ≤ Lmax → σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 →
        ζ < θs ^ 2 / 10 ^ 6 → ζ < 1 / (100 * (1000000 * Δ)) →
        εr < θs / (100 * (1000000 * Δ)) →
        b ≤ η₀' → s < 1 / 1000000 → β 1 ≤ η₀' → Lc' ≤ Lmax →
        σc ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg 1 / (20 * egpGraphConst) / 100 →
        σs ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        vs < eg 1 / (20 * egpGraphConst) / 100 →
        ζ ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg 1 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) →
        ∀ sel : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
        (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st)
            (sel st x) = x) →
        ∃ plane : Fin 3 → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
            Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
          ∀ st, ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
            Module.finrank ℝ (plane st x) = gafStageDim st ∧
            plane st x ≤ gafStageQ P.toLocalChartFamily P.zero st ∧
            hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
                ball x (sg st * ρ (sel st x) / Γ st))
              ((AffineSubspace.mk' x (plane st x) :
                  Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
                ball x (sg st * ρ (sel st x) / Γ st)) ≤
              ENNReal.ofReal (Γ st * (sg st * ρ (sel st x))) := by
  have hΔ1 : (1 : ℝ) ≤ Δ := by linarith
  have hm0 := (hsg 0).2
  have he0 := (heg 0).2
  have hsg0Γ : sg 0 < Γ 0 / 200 := lt_of_lt_of_le hm0 (min_le_left _ _)
  have hsg0C : sg 0 < Γ 0 ^ 3 / (100 * tcpGraphConst) := lt_of_lt_of_le hm0 (min_le_right _ _)
  have he01 : eg 0 < 1 / 100 := lt_of_lt_of_le he0 (min_le_left _ _)
  have he0Γ : eg 0 < Γ 0 * sg 0 / 100 :=
    lt_of_lt_of_le he0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θ, hη₂, hγ₀, hηc, hθ, hθ1, hrow0⟩ :=
    first_test (hΓ 0).1 (hΓ 0).2 (hsg 0).1 hsg0Γ hsg0C (heg 0).1 he01 he0Γ hν hν1
  obtain ⟨η₁, hη₁, h0⟩ := hrow0 Δ hΔ
  refine ⟨σ, η₂, γ₀, ηc, θ, η₁, ⟨hσ, hσ1, hη₂, hγ₀, hηc, hθ, hθ1, hη₁⟩,
    fun β₂ hβ₂ hβ₂1 => ?_⟩
  have hm2 := (hsg 2).2
  have he2 := (heg 2).2
  have hsg2Γ : sg 2 < Γ 2 / 200 := lt_of_lt_of_le hm2 (min_le_left _ _)
  have hsg2C : sg 2 < Γ 2 ^ 3 / (100 * sgpGraphBound) := lt_of_lt_of_le hm2 (min_le_right _ _)
  have he21 : eg 2 < 1 / 100 := lt_of_lt_of_le he2 (min_le_left _ _)
  have he2Γ : eg 2 < Γ 2 * sg 2 / 100 :=
    lt_of_lt_of_le he2 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨θs, hθs, hθs1, Lc, η₀, hLc, hη₀, h2⟩ :=
    slim_test hΔ1 hβ₂ (by linarith) (hΓ 2).1 (hΓ 2).2 (hsg 2).1 hsg2Γ hsg2C
      (heg 2).1 he21 he2Γ
  obtain ⟨Lc', η₀', hLc', hη₀', h1⟩ :=
    edge_test hΔ1 hβ₂ hβ₂1 ⟨(hΓ 1).1, (hΓ 1).2⟩ (hsg 1).1 (hsg 1).2 (heg 1).1 (heg 1).2
  refine ⟨θs, Lc, η₀, Lc', η₀', ⟨hθs, hθs1, hLc, hη₀, hLc', hη₀'⟩, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21 t22 t23 t24 t25
    t26 t27 t28 t29 t30 t31 s1 s2 s3 s4 s5 s6 s7 s8 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 sel hsel
  have T0 := h0 P t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18 t19 t20 t21
    t22 t23 t24 t25 t26 t27 t28 t29 t30 t31
  have T1 := h1 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    e1 e2 e3 e4 t1 t4 t2 t3 e5 e6 t23 e7 e8 t6 t7 t29 t26 e9 e10 e11
  have T2 := h2 X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    s1 s2 s3 t1 t4 t6 t7 t29 t23 s4 s5 t26 s6 s7 s8
  have hall : ∀ st : Fin 3, ∃ W : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st,
        Module.finrank ℝ (W x) = gafStageDim st ∧
        W x ≤ gafStageQ P.toLocalChartFamily P.zero st ∧
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero st ∩
            ball x (sg st * ρ (sel st x) / Γ st))
          ((AffineSubspace.mk' x (W x) :
              Set (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (sg st * ρ (sel st x) / Γ st)) ≤
          ENNReal.ofReal (Γ st * (sg st * ρ (sel st x))) := by
    intro st
    fin_cases st
    · exact T0.elim fun W hW => ⟨W, fun x hx =>
        ⟨(hW.1 x hx).1, (hW.1 x hx).2, hW.2.1 (sel 0) (hsel 0) x hx⟩⟩
    · exact T1.elim fun W hW => ⟨W, fun x hx =>
        ⟨(hW.1 x hx).1, (hW.1 x hx).2, hW.2.1 (sel 1) (hsel 1) x hx⟩⟩
    · exact T2.elim fun W hW => ⟨W, fun x hx =>
        ⟨(hW.1 x hx).1, (hW.1 x hx).2, hW.2.1 (sel 2) (hsel 2) x hx⟩⟩
  choose plane hplane using hall
  exact ⟨plane, hplane⟩

end DifferentialGeometry.Geometry.Collapse
end
end StageCloudOrderParametersSource

section StageNearestSource

set_option autoImplicit false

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

attribute [local instance] LocalChartAtlas.instMetricN LocalChartAtlas.instChartedN LocalChartAtlas.instMetricC

theorem row_nearest_abstract (Kj : ℕ) :
    ∃ (θ : Fin 3 → ℝ) (Ξ : Fin 3 → ℝ → ℝ),
      (∀ st : Fin 3, 0 < θ st ∧ Tendsto (Ξ st) (𝓝[>] 0) (𝓝 0) ∧
        ∀ Γ, 0 < Γ → Γ < θ st → 0 < Ξ st Γ ∧ Ξ st Γ ≤ 1 ∧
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
                ∀ (Kk : Submodule ℝ H) (c : H),
                  (∀ i ∈ S, (closedBall i (80 * (Ξ st Γ)⁻¹ * r i) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * r x)).Nonempty →
                    Kk.starProjection i = c ∧ P i ≤ Kkᗮ) →
                  Kk.starProjection (a z) = c) ∧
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
  obtain ⟨θ, Ξ, hcfs, hchoice⟩ := exists_three_stage_adjustment_choice Kj
  refine ⟨θ, Ξ, fun st => ⟨(hcfs st).1, (hcfs st).2.1, fun Γ hΓ hθΓ => ?_⟩, hchoice⟩
  have hst := (hcfs st).2.2 Γ hΓ hθΓ
  obtain ⟨⟨m, hm⟩, hmain⟩ := hst
  have hΞ : 0 < Ξ st Γ := by
    rw [hm]
    positivity
  have hΞ1 : Ξ st Γ ≤ 1 := by
    rw [hm]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨hΞ, hΞ1, ?_⟩
  obtain ⟨F, -, Cc, -, δ₀, -, -, hΓδ, hmain'⟩ := hmain
  intro H _ _ _ S T hST htb r plane hdim rmin R hrmin hlo hhi hmcb hcloud
  have happ := hmain' H S T hST htb r plane hdim rmin R Γ hrmin hlo hhi hΓ hΓδ hmcb hcloud
  obtain ⟨I, hI, hIS, -, -, htube, hrest⟩ := happ
  obtain ⟨⟨-, cs, hcs⟩, -⟩ := hrest
  obtain ⟨-, hemb, p, -, -, hval, -⟩ := hcs
  obtain ⟨a, hext, hcd, hfd⟩ := _root_.Manifold.exists_contDiffAt_extension_of_smoothEmbedding hemb _ p
  have hΩ : ∀ x ∈ S, ∀ z ∈ ball x (r x), z ∈ ⋃ x : ↥S, ball (x : H) (r x) :=
    fun x hx z hz => mem_iUnion.mpr ⟨⟨x, hx⟩, hz⟩
  refine ⟨a, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
    exact (hcd y (hΩ x hx y hyx)).contDiffWithinAt
  · intro x hx z hz
    have hzΩ := hΩ x hx z hz
    have hvx := hval ⟨x, hx⟩ ⟨z, hz⟩
    have haz := hext z hzΩ
    refine ⟨haz ▸ hvx.1, (hcd z hzΩ).differentiableAt (by simp), (hfd z hzΩ) ▸ hvx.2, ?_⟩
    intro Kk c hcontrib
    have hr : ∀ i ∈ I, 0 < r i := fun i hi => lt_of_lt_of_le hrmin (hlo i (hIS hi))
    have htubex : ball x (8 * (Ξ st Γ)⁻¹ * r x) ⊆ ⋃ i ∈ I, ball i (20 * (Ξ st Γ)⁻¹ * r i) :=
      fun y hy => htube (mem_iUnion₂.mpr ⟨x, hx, hy⟩)
    have hloc := large_cloud_affine_marker_locality I hI r plane hΞ hΞ1 hr x htubex Kk c
      (fun i hi hne => hcontrib i (hIS hi) hne)
    have hη := (p ⟨z, hzΩ⟩).2.2
    exact haz ▸ hloc.2.2 z hz _ hη hvx.1

private theorem stage_nearest_buffer_le_GAF3 {ξ sg : ℝ} (hξ : 0 < ξ)
    (hsg : sg ≤ ξ / 640) : 128 * ξ⁻¹ * sg ≤ 1 / 5 := by
  calc
    128 * ξ⁻¹ * sg ≤ 128 * ξ⁻¹ * (ξ / 640) :=
      mul_le_mul_of_nonneg_left hsg (mul_nonneg (by norm_num) (inv_nonneg.mpr hξ.le))
    _ = (128 / 640 : ℝ) * (ξ⁻¹ * ξ) := by ring
    _ = 1 / 5 := by
      rw [inv_mul_cancel₀ (ne_of_gt hξ)]
      norm_num

theorem row_nearest (Kj : ℕ) :
    ∃ (θ : Fin 3 → ℝ) (Ξ : Fin 3 → ℝ → ℝ),
      (∀ st : Fin 3, 0 < θ st ∧ Tendsto (Ξ st) (𝓝[>] 0) (𝓝 0) ∧
        ∀ Γ, 0 < Γ → Γ < θ st → 0 < Ξ st Γ ∧ Ξ st Γ ≤ 1 ∧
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
            ∀ sg : ℝ, 0 < sg → sg ≤ Ξ st Γ / 640 →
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
            ∃ a : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
                BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
              ContDiffOn ℝ ∞ a (⋃ x ∈ gafCloud P.toLocalChartFamily P.zero st,
                ball x (sg * ρ (sel x))) ∧
              ∀ x ∈ gafCloud P.toLocalChartFamily P.zero st, ∀ z ∈ ball x (sg * ρ (sel x)),
                ‖a z - (x + (plane x).starProjection (z - x))‖ ≤ Ξ st Γ * (sg * ρ (sel x)) ∧
                DifferentiableAt ℝ a z ∧
                ‖fderiv ℝ a z - (plane x).starProjection‖ ≤ Ξ st Γ ∧
                ∀ (Kk : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
                  (c : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)),
                  (∀ i ∈ gafCloud P.toLocalChartFamily P.zero st,
                    (closedBall i (80 * (Ξ st Γ)⁻¹ * (sg * ρ (sel i))) ∩
                      ball x (8 * (Ξ st Γ)⁻¹ * (sg * ρ (sel x)))).Nonempty →
                    Kk.starProjection i = c ∧ plane i ≤ Kkᗮ) →
                  Kk.starProjection (a z) = c) ∧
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
  obtain ⟨θ, Ξ, hrow⟩ := row_nearest_abstract Kj
  have hnear := hrow.1
  have hchoice := hrow.2
  clear hrow
  refine ⟨θ, Ξ, fun st => ⟨(hnear st).1, (hnear st).2.1, fun Γ hΓ hθΓ => ?_⟩, hchoice⟩
  have hst := (hnear st).2.2 Γ hΓ hθΓ
  clear hnear
  refine ⟨hst.1, hst.2.1, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    hΛ hΔ hμ hτ he hLΛ sel hsel sg hsg hsgΞ
  have hmo := stage_nearest_buffer_le_GAF3 hst.1 hsgΞ
  have hinputs :=
    stage_inputs P.toLocalChartAtlas hΛ hΔ hμ hτ he hLΛ st sel hsel hst.1 hsg hmo
  intro plane hdim hcloud
  have hmain := hst.2.2 _
    (gafCloud P.toLocalChartFamily P.zero st) (gafCloudEnlarged P.toLocalChartFamily P.zero st)
    hinputs.1 hinputs.2.1 (fun x => sg * ρ (sel x)) plane hdim
    hinputs.2.2.1.choose hinputs.2.2.1.choose_spec.choose
    hinputs.2.2.1.choose_spec.choose_spec.1
    hinputs.2.2.1.choose_spec.choose_spec.2.1
    hinputs.2.2.1.choose_spec.choose_spec.2.2
    hinputs.2.2.2 hcloud
  exact hmain

end DifferentialGeometry.Geometry.Collapse
end
end StageNearestSource
