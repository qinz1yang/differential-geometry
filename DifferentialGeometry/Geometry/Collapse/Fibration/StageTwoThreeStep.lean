module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageCutoffs
public import DifferentialGeometry.Analysis.InnerProductSpace.ProjectedRank
public import DifferentialGeometry.Analysis.InnerProductSpace.Orthogonal
public import DifferentialGeometry.Geometry.Collapse.Fibration.AdjustmentChoiceApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.CloudProjectionScales
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageCloudInputs
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageClouds
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageStepApplications
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageTargets

@[expose] public section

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

section Model

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
  (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)

open Classical in
theorem gafStage_projMap_mvfderiv (st : Fin 3) {p : X}
    (hF : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
      (cgpGlobalMap L Z) p) (w : TangentSpace 𝓘(ℝ, E3) p) :
    mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (gafStageTags L Z st)) p w =
      (gafStageQ L Z st).starProjection (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p w) := by
  have hfun : cgpProjMap L Z (gafStageTags L Z st) =
      fun y => (gafStageQ L Z st).starProjection (cgpGlobalMap L Z y) :=
    funext fun y => (gafStageQ_starProjection_globalMap L Z st y).symm
  rw [hfun]
  exact DifferentialGeometry.Analysis.mvfderiv_clm_comp _ hF w

theorem gafStage_two_normal
    (hF : ∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
      (cgpGlobalMap L Z) p)
    (plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) (centres : Set X) {eg : ℝ}
    (hrank : ∀ x ∈ gafCloud L Z 1, ∃ i ∈ centres, ∀ q : X, cgpProjMap L Z (cgpEdgeProjectionTags L Z) q = x →
      ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q w -
          (plane x).starProjection
            ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) q w)‖ < eg) (p : X) :
    (gafStageQ L Z 1).starProjection (cgpGlobalMap L Z p) ∈ gafCloud L Z 1 →
    ∀ w, ‖(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) -
        (plane ((gafStageQ L Z 1).starProjection (cgpGlobalMap L Z p))).starProjection)
      ((gafStageQ L Z 1).starProjection (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p w))‖ ≤
      eg * Real.sqrt (g.inner p w w) := by
  intro hx w
  have htags : cgpEdgeProjectionTags L Z = gafStageTags L Z 1 := rfl
  set x := (gafStageQ L Z 1).starProjection (cgpGlobalMap L Z p) with hxdef
  have hx' : x ∈ gafCloud L Z 1 := by rw [hxdef]; exact hx
  let i := Classical.choose (hrank x hx')
  have hi := (Classical.choose_spec (hrank x hx')).2
  have hq : cgpProjMap L Z (cgpEdgeProjectionTags L Z) p = x := by
    rw [htags, hxdef]
    exact (gafStageQ_starProjection_globalMap L Z 1 p).symm
  rw [← gafStage_projMap_mvfderiv L Z 1 (hF p), ← htags]
  by_cases hw0 : w = 0
  · subst hw0
    simp
  have hBw : 0 < g.inner p w w := g.pos p w hw0
  have hs : 0 < Real.sqrt (g.inner p w w) := Real.sqrt_pos.mpr hBw
  have hss : Real.sqrt (g.inner p w w) ^ 2 = g.inner p w w := Real.sq_sqrt hBw.le
  set s := Real.sqrt (g.inner p w w) with hsdef
  have hw : (ρ i)⁻¹ ^ 2 * g.inner p (((ρ i)⁻¹ * s)⁻¹ • w) (((ρ i)⁻¹ * s)⁻¹ • w) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← hss]
    field_simp [(hρ i).ne', hs.ne']
  have hlt := hi p hq (((ρ i)⁻¹ * s)⁻¹ • w) hw
  have heq : (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) p
        (((ρ i)⁻¹ * s)⁻¹ • w) -
      (plane x).starProjection ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) p
        (((ρ i)⁻¹ * s)⁻¹ • w)) =
      s⁻¹ • (ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) -
        (plane x).starProjection)
        (mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) p w) := by
    have hcs : (ρ i)⁻¹ * ((ρ i)⁻¹ * s)⁻¹ = s⁻¹ := by
      calc
        (ρ i)⁻¹ * ((ρ i)⁻¹ * s)⁻¹ = (ρ i)⁻¹ * (s⁻¹ * ρ i) := by
          rw [mul_inv_rev, inv_inv]
        _ = s⁻¹ := by
          rw [← mul_assoc, mul_comm (ρ i)⁻¹ s⁻¹, mul_assoc,
            inv_mul_cancel₀ (hρ i).ne', mul_one]
    rw [map_smul, smul_smul, hcs, map_smul, sub_apply, ContinuousLinearMap.id_apply, smul_sub]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)] at hlt
  have h2 : ‖(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) -
      (plane x).starProjection)
      (mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpEdgeProjectionTags L Z)) p w)‖ < eg * s := by
    rw [inv_mul_lt_iff₀ hs] at hlt
    linarith
  exact h2.le

theorem gafStage_three_normal
    (hF : ∀ p, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
      (cgpGlobalMap L Z) p)
    (plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))) {eg : ℝ}
    (hrank : ∀ x ∈ gafCloud L Z 2, ∃ i : L.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap L Z (cgpSlimProjectionTags L Z) q = x → ∀ v,
        ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap L Z (cgpSlimProjectionTags L Z)) q v -
            ((plane x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap L Z (cgpSlimProjectionTags L Z)) q) v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))‖ ≤
          eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v)) (p : X) :
    (gafStageQ L Z 2).starProjection (cgpGlobalMap L Z p) ∈ gafCloud L Z 2 →
    ∀ w, ‖(ContinuousLinearMap.id ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) -
        (plane ((gafStageQ L Z 2).starProjection (cgpGlobalMap L Z p))).starProjection)
      ((gafStageQ L Z 2).starProjection (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p w))‖ ≤
      eg * Real.sqrt (g.inner p w w) := by
  intro hx w
  obtain ⟨i, hi⟩ := hrank _ hx
  have hq : cgpProjMap L Z (cgpSlimProjectionTags L Z) p =
      (gafStageQ L Z 2).starProjection (cgpGlobalMap L Z p) :=
    (gafStageQ_starProjection_globalMap L Z 2 p).symm
  have hn := norm_orthogonal_projection_le_of_scaled _ _ (inv_pos.mpr (hρ i.1)) w (hi p hq w)
  simpa only [show cgpSlimProjectionTags L Z = gafStageTags L Z 2 from rfl,
    gafStage_projMap_mvfderiv L Z 2 (hF p)] using hn

end Model

section Packets

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricSpaceNStageTwoThreeStep
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedSpaceNStageTwoThreeStep
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricSpaceCStageTwoThreeStep
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem stageTwo_cutoff_point
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hpert : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤
      4 * gafKappa / 5 * ρ p)
    (hZM : ∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) (p : X) :
    (f p ∈ tsupport (gafStageTwoCutoff P.toLocalChartFamily P.zero) →
      (gafStageQ P.toLocalChartFamily P.zero 1).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 1) ∧
      DifferentiableAt ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero) (f p) ∧
      ‖fderiv ℝ (gafStageTwoCutoff P.toLocalChartFamily P.zero) (f p)‖ ≤
        gafCutoffConstant / ρ p := by
  have hcut := stageTwo_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert hZM
  have hseg := hcut.2.2.2.2 p 1 ⟨zero_le_one, le_rfl⟩
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p + (1 : ℝ) • f p = f p := by
    simp
  rw [h1] at hseg
  have hopen : IsOpen {z | 0 < gafScaleMarker P.toLocalChartFamily P.zero z} :=
    isOpen_lt continuous_const (gafScaleMarker P.toLocalChartFamily P.zero).continuous
  refine ⟨fun hp => ?_, ?_, hseg.2⟩
  · obtain ⟨j, hj, hη, ht⟩ := hcut.2.2.2.1 p hp
    exact gafStage_core_one P.toLocalChartFamily P.zero p
      ⟨j, hj, by rw [norm_planeAxis]; exact hη, ht⟩
  · exact (hcut.1.contDiffAt (hopen.mem_nhds hseg.1)).differentiableAt (by simp)

theorem stageThree_cutoff_point
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hpert : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤
      4 * gafKappa / 5 * ρ p)
    (hZM : ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) (p : X) :
    (f p ∈ tsupport (gafStageThreeCutoff P.toLocalChartFamily P.zero) →
      (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero p) ∈ gafCloud P.toLocalChartFamily P.zero 2) ∧
      DifferentiableAt ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero) (f p) ∧
      ‖fderiv ℝ (gafStageThreeCutoff P.toLocalChartFamily P.zero) (f p)‖ ≤
        gafCutoffConstant / ρ p := by
  have hcut := stageThree_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert hZM
  have hseg := hcut.2.2.2.2 p 1 ⟨zero_le_one, le_rfl⟩
  have h1 : (1 - (1 : ℝ)) • cgpGlobalMap P.toLocalChartFamily P.zero p + (1 : ℝ) • f p = f p := by
    simp
  rw [h1] at hseg
  refine ⟨fun hp => ?_, hcut.1.differentiable (by simp) _, hseg⟩
  obtain ⟨j, hj, hη⟩ := hcut.2.2.2.1 p hp
  exact gafStage_core_two P.toLocalChartFamily P.zero p
    ⟨j, hj, by rw [norm_planeAxis]; exact hη⟩

theorem stageTwo_step
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 1,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 1)
        (sel x) = x)
    (plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (Pst : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {Ξ sg eg E H₀ : ℝ} (hΞ : 0 ≤ Ξ) (hsg : 0 < sg) (heg : 0 ≤ eg) (hE0 : 0 ≤ E)
    (hE : E ≤ 3 * sg / 10) (hEκ : E ≤ 4 * gafKappa / 5) (hH₀ : 0 ≤ H₀)
    (hPst : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg * ρ (sel x)),
      ‖Pst z - (x + (plane x).starProjection (z - x))‖ ≤ Ξ * (sg * ρ (sel x)))
    (hPd : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∀ z ∈ ball x (sg * ρ (sel x)),
      DifferentiableAt ℝ Pst z ∧ ‖fderiv ℝ Pst z - (plane x).starProjection‖ ≤ Ξ)
    (hrank : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 1, ∃ i ∈ P.edge.centres,
      ∀ q : X,
      cgpProjMap P.toLocalChartFamily P.zero (cgpEdgeProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ w : TangentSpace 𝓘(ℝ, E3) q, (ρ i)⁻¹ ^ 2 * g.inner q w w = 1 →
          ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
              (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w -
            (plane x).starProjection
              ((ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
                (cgpEdgeProjectionTags P.toLocalChartFamily P.zero)) q w)‖ < eg)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) f p)
    (hprior : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ E * ρ p)
    (hpriorD : ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) f p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        H₀ * Real.sqrt (g.inner p w w))
    (hZM : ∀ (j : P.edge.finite_centres.toFinset) p, P.edge.cutoff j.1 p = 0 →
      |gafEdgeMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) :
    ∀ p,
      ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) Pst
          (gafStageTwoCutoff P.toLocalChartFamily P.zero) (f p) -
          cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤
        (E + (5 / 3 * Ξ * sg + (1 + Ξ) * E)) * ρ p ∧
      DifferentiableAt ℝ (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) Pst
          (gafStageTwoCutoff P.toLocalChartFamily P.zero)) (f p) ∧
      ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 1) Pst
          (gafStageTwoCutoff P.toLocalChartFamily P.zero) ∘ f) p w -
          mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        ((5 / 3 * Ξ * sg + (1 + Ξ) * E) * gafCutoffConstant * (gafDerivativeBound + H₀) +
          Ξ * (gafDerivativeBound + H₀) + eg + 2 * H₀) * Real.sqrt (g.inner p w w) := by
  intro p
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    rw [mul_comm Λ (1000000 * Δ)]
    exact hLΛ.le.trans (by norm_num)
  have hpert : ∀ q, ‖f q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤
      4 * gafKappa / 5 * ρ q := fun q =>
    (hprior q).trans (mul_le_mul_of_nonneg_right hEκ (hρ q).le)
  have hcut_range : ∀ z, gafStageTwoCutoff P.toLocalChartFamily P.zero z ∈ Icc (0 : ℝ) 1 :=
    (stageTwo_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert hZM).2.1
  have hpt := stageTwo_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert
    hZM p
  have hσs_one : σs ≤ 1 := hσs1.trans (by norm_num)
  have hder := derivative_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT ⟨hσs, hσs_one⟩ hσc hγc
    hεr
  have hF : ∀ q, MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
      (cgpGlobalMap P.toLocalChartFamily P.zero) q := fun q =>
    (hder.1 q).mdifferentiableAt (by simp)
  have hnormal := gafStage_two_normal P.toLocalChartFamily P.zero hF plane P.edge.centres
    hrank p
  refine ⟨?_, ?_⟩
  · exact gafStage_step_value P.toLocalChartFamily P.zero hΔ hΛ hsmall 1 sel hsel plane
      Pst (gafStageTwoCutoff P.toLocalChartFamily P.zero) hcut_range hΞ hsg hE0 hE hPst f p
      hpt.1 (hprior p)
  · exact gafStage_step_deriv P.toLocalChartFamily P.zero hΔ hΛ hsmall 1 sel hsel plane
      Pst (gafStageTwoCutoff P.toLocalChartFamily P.zero) hcut_range hΞ hsg hE0 hE
      gafCutoffConstant_nonneg (zero_le_one.trans one_le_gafDerivativeBound) hH₀ heg hPst hPd
      f p hpt.1 (hprior p) (hf p) (fun _ => hpt.2) (fun w => Real.sqrt (g.inner p w w))
      (fun w => Real.sqrt_nonneg _) (hder.2 p) hnormal (hpriorD p)

theorem stageThree_step
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100)
    (hσc : σc ∈ Icc (0 : ℝ) 1) (hγc : γc ∈ Icc (0 : ℝ) 1) (hεr : εr ∈ Icc (0 : ℝ) 1)
    (sel : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) → X)
    (hsel : ∀ x ∈ gafCloudEnlarged P.toLocalChartFamily P.zero 2,
      cgpProjMap P.toLocalChartFamily P.zero (gafStageTags P.toLocalChartFamily P.zero 2)
        (sel x) = x)
    (plane : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      Submodule ℝ (DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
    (Pst : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →
      DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    {Ξ sg eg E H₀ : ℝ} (hΞ : 0 ≤ Ξ) (hsg : 0 < sg) (heg : 0 ≤ eg) (hE0 : 0 ≤ E)
    (hE : E ≤ 3 * sg / 10) (hEκ : E ≤ 4 * gafKappa / 5) (hH₀ : 0 ≤ H₀)
    (hPst : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ z ∈ ball x (sg * ρ (sel x)),
      ‖Pst z - (x + (plane x).starProjection (z - x))‖ ≤ Ξ * (sg * ρ (sel x)))
    (hPd : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2, ∀ z ∈ ball x (sg * ρ (sel x)),
      DifferentiableAt ℝ Pst z ∧ ‖fderiv ℝ Pst z - (plane x).starProjection‖ ≤ Ξ)
    (hrank : ∀ x ∈ gafCloud P.toLocalChartFamily P.zero 2,
      ∃ i : P.toLocalChartFamily.slim.finite_centres.toFinset,
      ∀ q, cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q = x →
        ∀ v, ‖(ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q v -
            ((plane x).orthogonalProjectionOnto.comp ((ρ i.1)⁻¹ • mvfderiv 𝓘(ℝ, E3)
              (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero))
                q) v : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))‖ ≤
          eg * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner q v v))
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) f p)
    (hprior : ∀ p, ‖f p - cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤ E * ρ p)
    (hpriorD : ∀ p w, ‖mvfderiv 𝓘(ℝ, E3) f p w -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        H₀ * Real.sqrt (g.inner p w w))
    (hZM : ∀ (j : P.slim.finite_centres.toFinset) p, P.slim.cutoff j.1 p = 0 →
      |gafSlimMarker P.toLocalChartFamily P.zero j (f p)| ≤ ρ j.1 / 32) :
    ∀ p,
      ‖adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2) Pst
          (gafStageThreeCutoff P.toLocalChartFamily P.zero) (f p) -
          cgpGlobalMap P.toLocalChartFamily P.zero p‖ ≤
        (E + (5 / 3 * Ξ * sg + (1 + Ξ) * E)) * ρ p ∧
      DifferentiableAt ℝ (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2) Pst
          (gafStageThreeCutoff P.toLocalChartFamily P.zero)) (f p) ∧
      ∀ w, ‖mvfderiv 𝓘(ℝ, E3) (adjustmentMap (gafStageQ P.toLocalChartFamily P.zero 2) Pst
          (gafStageThreeCutoff P.toLocalChartFamily P.zero) ∘ f) p w -
          mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) p w‖ ≤
        ((5 / 3 * Ξ * sg + (1 + Ξ) * E) * gafCutoffConstant * (gafDerivativeBound + H₀) +
          Ξ * (gafDerivativeBound + H₀) + eg + 2 * H₀) * Real.sqrt (g.inner p w w) := by
  intro p
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by
    have h' : Λ * (1000000 * Δ) = 1000000 * Δ * Λ := by ring
    rw [h']
    exact hLΛ.le.trans (by norm_num)
  have hpert : ∀ q, ‖f q - cgpGlobalMap P.toLocalChartFamily P.zero q‖ ≤
      4 * gafKappa / 5 * ρ q := fun q =>
    (hprior q).trans (mul_le_mul_of_nonneg_right hEκ (hρ q).le)
  have hcut := stageThree_cutoff P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert hZM
  have hpt := stageThree_cutoff_point P hΛ hΔ hμ hτ hLΛ hLmax he hT hσs hσs1 f hpert
    hZM p
  have hder := derivative_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT ⟨hσs, by linarith only [hσs1]⟩ hσc hγc
    hεr
  have hF : ∀ q, MDifferentiableAt 𝓘(ℝ, E3)
      𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
      (cgpGlobalMap P.toLocalChartFamily P.zero) q := fun q =>
    (hder.1 q).mdifferentiableAt (by simp)
  have hnormal := gafStage_three_normal P.toLocalChartFamily P.zero hF plane hrank p
  have hval := gafStage_step_value P.toLocalChartFamily P.zero hΔ hΛ hsmall 2 sel hsel plane
    Pst _ hcut.2.1 hΞ hsg hE0 hE hPst f p hpt.1 (hprior p)
  have hdv := gafStage_step_deriv P.toLocalChartFamily P.zero hΔ hΛ hsmall 2 sel hsel plane
    Pst _ hcut.2.1 hΞ hsg hE0 hE gafCutoffConstant_nonneg
    (zero_le_one.trans one_le_gafDerivativeBound) hH₀ heg hPst hPd f p hpt.1 (hprior p) (hf p)
    (fun _ => hpt.2) (fun w => Real.sqrt (g.inner p w w)) (fun w => Real.sqrt_nonneg _)
    (fun w => hder.2 p w) hnormal (fun w => hpriorD p w)
  exact ⟨hval, hdv.1, hdv.2⟩

end Packets

end DifferentialGeometry.Geometry.Collapse
