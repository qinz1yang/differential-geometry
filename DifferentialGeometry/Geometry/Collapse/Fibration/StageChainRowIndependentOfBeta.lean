module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainRow

public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem exists_stageChain_independent_of_beta (Kj : ℕ) {ν cadj : ℝ} (hν : 0 < ν) (hν1 : ν < 1)
    (hcadj : 0 < cadj) :
    ∃ (θ : Fin 3 → ℝ) (Ξ : Fin 3 → ℝ → ℝ) (c Γ S eg cw : Fin 3 → ℝ),
      (∀ j, 0 < θ j ∧ 0 < Γ j ∧ Γ j < θ j ∧ 0 < Ξ j (Γ j) ∧
        smoothingModulusAt (gafStageDim j) Kj (5 / 3) (Ξ j) (Γ j) ∧ 0 < S j ∧
        S j < Ξ j (Γ j) / 10000 ∧ 0 < eg j ∧ eg j < Γ j * S j / 100 ∧ 0 < c j ∧ 0 ≤ cw j) ∧
      c 0 ≤ c 1 ∧ c 1 ≤ c 2 ∧ c 2 < cadj ∧
      ∃ σ η₂ γ₀ ηc θt : ℝ, 0 < σ ∧ σ ≤ 1 / 1000 ∧ 0 < η₂ ∧ 0 < γ₀ ∧ γ₀ ≤ 1 ∧ 0 < ηc ∧
        0 < θt ∧ θt < 1 ∧
      ∀ β₂ : ℝ, 0 < β₂ → β₂ < 1 / 1000000 →
      ∀ Δ : ℝ, 1200 ≤ Δ → ∃ η₁ Lc₁ η₀₁ θs Lc₂ η₀₂ : ℝ, 0 < η₁ ∧ 0 < Lc₁ ∧ 0 < η₀₁ ∧
        0 < θs ∧ θs < 1 ∧ 0 < Lc₂ ∧ 0 < η₀₂ ∧
      ∀ {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
        [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
        {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
        {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {σs : ℝ} {K : ℕ}
        {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}
        (P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
          εr e T V vs ζ Λz),
        0 ≤ Λ → μ ≤ 1 / 100 → τ ≤ 1 / 100 → 1000000 * Δ * Λ < 1 / 100000 →
        4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax → e < 1 / 40 → 1600 * (1000000 * Δ) ≤ T →
        0 ≤ ε → ε ≤ 1 → 0 ≤ σc → σc ≤ θt ^ 2 / 1000 → μ * Δ ≤ θt / 100 → 3 * ν ≤ β 3 → β 3 < 1 →
        3 * β 2 ≤ σ → β 2 ≤ η₂ → γ ≤ γ₀ → 0 < γc → γc ≤ γ₀ → βc ≤ ηc → b ≤ η₁ → β 1 ≤ η₁ → 0 < σs →
        σs ≤ θt ^ 2 / 1000 → vs ≤ θt / 100 → 0 < ζ → ζ ≤ θt ^ 2 / 1000 → εr ≤ θt / 100 →
        20 * Λz ≤ T → σ⁻¹ ≤ Lmax → 1000 * tcpGraphConst * Δ * Λ < eg 0 → b ≤ η₀₁ →
        s < 1 / 1000000 → β 1 ≤ η₀₁ → Lc₁ ≤ Lmax →
        σc ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 →
        μ * Δ < eg 1 / (20 * egpGraphConst) / 100 →
        σs ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → vs < eg 1 / (20 * egpGraphConst) / 100 →
        ζ ≤ (eg 1 / (20 * egpGraphConst)) ^ 2 / 10 ^ 8 → ζ ≤ 1 / (1000 * (1000000 * Δ)) →
        εr < eg 1 / (20 * egpGraphConst) / (100 * (1000000 * Δ)) → β 2 = β₂ → β 1 ≤ η₀₂ →
        Lc₂ ≤ Lmax → σs < θs ^ 2 / 10 ^ 6 → vs < θs / 100 → ζ < θs ^ 2 / 10 ^ 6 →
        ζ < 1 / (100 * (1000000 * Δ)) → εr < θs / (100 * (1000000 * Δ)) → 0 ≤ εr →
        ∀ sel : Fin 3 → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
        (∀ st, ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero st,
          cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero st) (sel
              st x) = x) →
        ∃ C : StageChain P.toLocalChartAtlas Kj (fun j => Ξ j (Γ j)) Γ S eg c cw,
          C.sel = sel := by
  classical
  obtain ⟨θ, Ξ, c, Γ, S, eg, hj, hSC₀, hSC₁, hSC₂, hc01, hc12, hc2, hnum⟩ :=
    chain_choice Kj hcadj
  obtain ⟨-, hΓ₀, -, hΓ1₀, -, hat₀, hint₀, hS₀, -, hSΓ₀, he₀, he1₀, heΓ₀, -, -⟩ := hj 0
  obtain ⟨-, hΓ₁, -, hΓ1₁, -, hat₁, hint₁, hS₁, -, hSΓ₁, he₁, he1₁, heΓ₁, heS₁, -⟩ := hj 1
  obtain ⟨-, hΓ₂, -, hΓ1₂, -, hat₂, hint₂, hS₂, -, hSΓ₂, he₂, he1₂, heΓ₂, -, -⟩ := hj 2
  obtain ⟨cw₀, hcw₀, hout₀⟩ := gafStage_output 0 hΓ₀ hat₀ hint₀
  obtain ⟨cw₁, hcw₁, hout₁⟩ := gafStage_output 1 hΓ₁ hat₁ hint₁
  obtain ⟨cw₂, hcw₂, hout₂⟩ := gafStage_output 2 hΓ₂ hat₂ hint₂
  have hmo : ∀ j, 128 * (Ξ j (Γ j))⁻¹ * S j ≤ 1 / 5 := fun j => (hnum.1 j).2.2.1
  obtain ⟨σ, hσ, hσ1, η₂, γ₀, ηc, θt, hη₂, hγ₀, hηc, hθt, hθt1, hrow1⟩ :=
    first_test_pps hΓ₀ hΓ1₀ hS₀ hSΓ₀ hSC₀ he₀ he1₀ heΓ₀ hν hν1
  refine ⟨θ, Ξ, c, Γ, S, eg, ![cw₀, cw₁, cw₂], fun j => ?_, hc01, hc12, hc2, σ, η₂, min γ₀ 1, ηc,
    θt, hσ, hσ1, hη₂, lt_min hγ₀ one_pos, min_le_right _ _, hηc, hθt, hθt1, fun β₂ hβ₂ hβ₂1 Δ hΔ => ?_⟩
  · obtain ⟨hθ, hΓ, hθΓ, -, hΞ, hat, -, hS, hSΞ, -, he, -, heΓ, -, hcj⟩ := hj j
    refine ⟨hθ, hΓ, hθΓ, hΞ, hat, hS, hSΞ, he, heΓ, hcj, ?_⟩
    exact Fin.cases hcw₀ (fun i =>
      Fin.cases hcw₁ (fun k => Fin.cases hcw₂ (fun l => Fin.elim0 l) k) i) j
  obtain ⟨η₁, hη₁, hrow1'⟩ := hrow1 Δ hΔ
  have hΔ1 : 1 ≤ Δ := by linarith only [hΔ]
  obtain ⟨Lc₁, η₀₁, hLc₁, hη₀₁, hrowE⟩ := edge_test_pp (Γ := Γ 1) (Sg := S 1) (eg := eg 1)
    hΔ1 hβ₂ hβ₂1 ⟨hΓ₁, hΓ1₁⟩ hS₁ (lt_min hSΓ₁ hSC₁) he₁ (lt_min he1₁ (lt_min heΓ₁ heS₁))
  obtain ⟨θs, hθs, hθs1, Lc₂, η₀₂, hLc₂, hη₀₂, hrowS⟩ :=
    slim_test_pp hΔ1 hβ₂ (by linarith only [hβ₂1]) hΓ₂ hΓ1₂ hS₂ hSΓ₂ hSC₂ he₂ he1₂
        heΓ₂
  refine ⟨η₁, Lc₁, η₀₁, θs, Lc₂, η₀₂, hη₁, hLc₁, hη₀₁, hθs, hθs1, hLc₂, hη₀₂, ?_⟩
  intro X _ _ _ _ g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz P
    f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26
        f27 f28 f29 f30 f31
    d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
    m1 m2 m3 m4 m5 m6 m7 m8 hεr0 sel hsel
  let Plane := (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
  let T0 : Plane → Prop := fun q0 =>
    ((∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      Module.finrank ℝ (q0 x) = gafStageDim 0 ∧
        q0 x ≤ gafStageQ P.toLocalChartFamily P.zero 0) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 0,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 0) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 0 ∩
            ball x (S 0 * ρ (sel' x) / Γ 0))
          ((AffineSubspace.mk' x (q0 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (S 0 * ρ (sel' x) / Γ 0)) ≤ ENNReal.ofReal (Γ 0 * (S 0 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      ∃ i : P.toLocalChartFamily.circle.finite_centres.toFinset,
      ∀ q, cgpGlobalMap P.toLocalChartFamily P.zero q = x →
      let Pq := (q0 x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpGlobalMap P.toLocalChartFamily P.zero) q)
      Function.Surjective Pq ∧
      (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q v -
          (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤ eg 0 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * tcpGraphConst * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0,
      q0 x ≤ LinearMap.ker ((blockMarkerCLM
        (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpScaleTag P.toLocalChartFamily P.zero) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
        DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 0, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 0) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        q0 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)))
  let T1 : Plane → Prop := fun q1 =>
    ((∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
      Module.finrank ℝ (q1 x) = gafStageDim 1 ∧
        q1 x ≤ gafStageQ P.toLocalChartFamily P.zero 1) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 1) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 1 ∩
            ball x (S 1 * ρ (sel' x) / Γ 1))
          ((AffineSubspace.mk' x (q1 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (S 1 * ρ (sel' x) / Γ 1)) ≤ ENNReal.ofReal (Γ 1 * (S 1 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (q1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg 1) ∧
        (∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(q1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ ≤ 3 * egpGraphConst) ∧
        (∃ w₀ : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w₀ w₀ = 1 ∧
          1 / 2 ≤ ‖(q1 x).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
                (cgpProjMap P.toLocalChartFamily P.zero
                  (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w₀)‖) ∧
        (∀ k ∈ q1 x, ∃ w : TangentSpace 𝓘(ℝ, E3) q,
            (q1 x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w) = k)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        q1 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)))
  let T2 : Plane → Prop := fun q2 =>
    ((∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      Module.finrank ℝ (q2 x) = gafStageDim 2 ∧
        q2 x ≤ gafStageQ P.toLocalChartFamily P.zero 2) ∧
    (∀ sel' : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X,
      (∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
        cgpProjMap P.toLocalChartFamily P.zero
          (gafStageTags P.toLocalChartFamily P.zero 2) (sel' x) = x) →
      ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
        hausdorffEDist (gafCloudEnlarged P.toLocalChartFamily P.zero 2 ∩
            ball x (S 2 * ρ (sel' x) / Γ 2))
          ((AffineSubspace.mk' x (q2 x) :
              Set (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))) ∩
            ball x (S 2 * ρ (sel' x) / Γ 2)) ≤ ENNReal.ofReal (Γ 2 * (S 2 * ρ (sel' x)))) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q =
        x →
      let Pq := (q2 x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
        (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
      Function.Surjective Pq ∧
      (∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v - (Pq v : DifferentialGeometry.Geometry.Metric.BlockSpace _)‖ ≤
        eg 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
      (∀ v, (∀ k, Pq k = 0 → g.inner q v k = 0) →
        1 / 2 * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v) ≤ ‖Pq v‖) ∧
      ∀ v, ‖Pq v‖ ≤ 3 * sgpGraphBound * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) ∧
    (∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ q,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2) q =
        x →
      ∀ a : RetainedMarkerIndex P.toLocalChartFamily,
        ρ (cgpMarkerCentre P.toLocalChartFamily a) < ρ q / 5 →
        q2 x ≤ LinearMap.ker ((blockMarkerCLM
          (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
          (cgpMarkerTag P.toLocalChartFamily P.zero a) :
            DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ) :
          DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →ₗ[ℝ] ℝ)))
  obtain ⟨plane₀, hp₀⟩ := hrow1' P f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16
    (f17.trans (min_le_left _ _)) f18 (f19.trans (min_le_left _ _)) f20 f21 f22 f23 f24 f25 f26
    f27 f28 f29 f30 f31
  obtain ⟨plane₁, hp₁⟩ := hrowE X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz P d1 d2 d3 d4 f1 f4 f2 f3 d5 d6 f23 d7 d8 f6 f7 f29 f26 d9 d10 d11
  obtain ⟨plane₂, hp₂⟩ := hrowS X g hmetric ρ hρ Λ β σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V vs ζ Λz P m1 m2 m3 f1 f4 f6 f7 f29 f23 m4 m5 f26 m6 m7 m8
  have he8 : e ≤ 1 / 8 := by linarith only [f6]
  have O₀ := (hout₀ P f1 hΔ1 f2 f3 he8 f4 (sel 0) (hsel 0) (S 0) hS₀ (hmo 0)
    plane₀ (fun x hx => (hp₀.1 x hx).1) (hp₀.2.1 (sel 0) (hsel 0))).some
  have O₁ := (hout₁ P f1 hΔ1 f2 f3 he8 f4 (sel 1) (hsel 1) (S 1) hS₁ (hmo 1)
    plane₁ (fun x hx => (hp₁.1 x hx).1) (hp₁.2.1 (sel 1) (hsel 1))).some
  have O₂ := (hout₂ P f1 hΔ1 f2 f3 he8 f4 (sel 2) (hsel 2) (S 2) hS₂ (hmo 2)
    plane₂ (fun x hx => (hp₂.1 x hx).1) (hp₂.2.1 (sel 2) (hsel 2))).some
  let planeF : Fin 3 → Plane := ![plane₀, plane₁, plane₂]
  have hθt2 : θt ^ 2 < 1 := by nlinarith only [mul_lt_mul_of_pos_left hθt1 hθt, hθt1]
  refine ⟨({
    sel := by
      exact sel
    plane := by
      exact planeF
    conditions := {
      std := by
        exact ⟨f1, hΔ1, f2, f3, f4, f5, f6, f7, f23.le, (f24.trans (div_le_div_of_nonneg_right hθt2.le (by norm_num : (0 : ℝ) ≤ 1000))).trans
          (by norm_num : (1 : ℝ) / 1000 ≤ 1 / 100),
          ⟨f10, (f11.trans (div_le_div_of_nonneg_right hθt2.le (by norm_num : (0 : ℝ) ≤ 1000))).trans
          (by norm_num : (1 : ℝ) / 1000 ≤ 1)⟩, ⟨f18.le, f19.trans (min_le_right _ _)⟩,
          ⟨hεr0, (f28.trans (div_le_div_of_nonneg_right hθt1.le (by norm_num : (0 : ℝ) ≤ 100))).trans
          (by norm_num : (1 : ℝ) / 100 ≤ 1)⟩⟩
      numbers := by
        exact hnum
      hsel := by
        exact hsel
      test0 := Eq.ndrec (motive := T0) hp₀ (show plane₀ = planeF 0 from rfl)
      test1 := Eq.ndrec (motive := T1) hp₁ (show plane₁ = planeF 1 from rfl)
      test2 := Eq.ndrec (motive := T2) hp₂ (show plane₂ = planeF 2 from rfl)
    }
    slot := by
      exact fun st => match st with
        | ⟨0, _⟩ => .active O₀
        | ⟨1, _⟩ => .active O₁
        | ⟨2, _⟩ => .active O₂
        | ⟨k + 3, hk⟩ => absurd hk (Nat.not_lt_of_le (Nat.le_add_left 3 k))
  } : StageChain P.toLocalChartAtlas Kj
      (fun j => Ξ j (Γ j)) Γ S eg c ![cw₀, cw₁, cw₂]), rfl⟩

end DifferentialGeometry.Geometry.Collapse
