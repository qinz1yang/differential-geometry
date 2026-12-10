module

public import DifferentialGeometry.Analysis.Calculus.Cutoff.MarkerLocalitySourceCutoff
public import DifferentialGeometry.Geometry.Collapse.Fibration.AdjustmentChoice
public import DifferentialGeometry.Geometry.Collapse.Fibration.GlobalDerivative
public import DifferentialGeometry.Geometry.Collapse.Fibration.RetainedMarkerCloud

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.Calculus.Cutoff
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Blocks

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)]

def blockVectorCLM (t : κ) : DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] V t :=
  (WithLp.fstL 2 ℝ (V t) ℝ).comp (PiLp.proj 2 (fun i => WithLp 2 (V i × ℝ)) t)

def blockMarkerCLM (t : κ) : DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] ℝ :=
  (WithLp.sndL 2 ℝ (V t) ℝ).comp (PiLp.proj 2 (fun i => WithLp 2 (V i × ℝ)) t)

omit [Fintype κ] in
theorem blockVectorCLM_apply (t : κ) (y : DifferentialGeometry.Geometry.Metric.BlockSpace V) : blockVectorCLM t y = (y t).fst := rfl

omit [Fintype κ] in
theorem blockMarkerCLM_apply (t : κ) (y : DifferentialGeometry.Geometry.Metric.BlockSpace V) : blockMarkerCLM t y = (y t).snd := rfl

theorem norm_blockVectorCLM_le (t : κ) : ‖(blockVectorCLM t : DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] V t)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul, blockVectorCLM_apply]
    exact (WithLp.norm_fst_le (x := y t)).trans (PiLp.norm_apply_le y t)

theorem norm_blockMarkerCLM_le (t : κ) : ‖(blockMarkerCLM t : DifferentialGeometry.Geometry.Metric.BlockSpace V →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    rw [one_mul, blockMarkerCLM_apply]
    exact (WithLp.norm_snd_le (x := y t)).trans (PiLp.norm_apply_le y t)

end Blocks

theorem abs_deriv_edgeTransition_le_cgpProfileBound (y : ℝ) :
    |deriv edgeTransition y| ≤ cgpProfileBound := by
  have hP := cgpProfileBound_spec.2.2.2.2.2.2.2
  have hχd : DifferentiableAt ℝ edgeTransition y :=
    (edgeTransition_contDiff.differentiable (by simp)) y
  have hinner : HasDerivAt (fun s : ℝ => (s - 1 / 2) / (1 - 1 / 2)) (1 / (1 - 1 / 2))
      ((y + 1) / 2) := ((hasDerivAt_id _).sub_const _).div_const _
  have hval : ((y + 1) / 2 - 1 / 2) / (1 - 1 / 2) = y := by ring
  have h1 : HasDerivAt edgeTransition (deriv edgeTransition y)
      (((y + 1) / 2 - 1 / 2) / (1 - 1 / 2)) := by
    rw [hval]
    exact hχd.hasDerivAt
  have hcomp : HasDerivAt (cfsRamp edgeTransition (1 / 2) 1)
      (deriv edgeTransition y * (1 / (1 - 1 / 2))) ((y + 1) / 2) := h1.comp ((y + 1) / 2) hinner
  have h := hP ((y + 1) / 2)
  rw [hcomp.deriv, abs_mul] at h
  have h2 : |(1 : ℝ) / (1 - 1 / 2)| = 2 := by norm_num
  rw [h2] at h
  have hP1 := cgpProfileBound_spec.1
  linarith [abs_nonneg (deriv edgeTransition y)]

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

local instance instMetricNS
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNS
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCS
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

def gafCircleVector
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (j : P.circle.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ² :=
  blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)

def gafCircleMarker
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (j : P.circle.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) →L[ℝ] ℝ :=
  blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²) (.inl j)

theorem stageOne_sourceCutoff
    (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V)
    (hΛ : 0 ≤ Λ) (hΔ : 1 ≤ Δ) (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (hLmax : 4 * (10 + 2 * (2000000 * Δ) + Δ / 3) ≤ Lmax)
    (he : e < 1 / 40) (hT : 1600 * (1000000 * Δ) ≤ T) (hσs : 0 ≤ σs) (hσs1 : σs ≤ 1 / 100) :
    let F := cgpGlobalMap P.toLocalChartFamily P.zero
    let ψ := markerLocalitySourceCutoff edgeTransition (fun j => ρ j.1) (gafCircleVector P)
      (gafCircleMarker P)
    ContDiff ℝ ∞ ψ ∧ (∀ z, ψ z ∈ Icc (0 : ℝ) 1) ∧
      (∀ p, (∃ j, p ∈ ball j.1 (200 * ρ j.1) ∧
          ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6) → ψ (F p) = 1) ∧
      (∀ p, F p ∈ tsupport ψ → ∃ j, p ∈ ball j.1 (200 * ρ j.1) ∧
          ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ ≤ 13 / 2) ∧
      (∀ p, ‖fderiv ℝ ψ (F p)‖ ≤ gafCutoffConstant / ρ p) := by
  intro F ψ
  have hΔ0 : 0 < Δ := by linarith
  have hsmall : Λ * (1000000 * Δ) ≤ 1 / 4 := by nlinarith
  have hAS := (retained_cloud_marker_radius_bounds P.toLocalChartFamily P.zero hΔ hσs hσs1 hΛ hsmall).1
  have hblock : ∀ (j : P.circle.finite_centres.toFinset) p,
      gafCircleVector P j (F p) = (ρ j.1 * P.circle.cutoff j.1 p) •
        cgpCoord P.toLocalChartFamily P.zero (.inl j) p ∧
      gafCircleMarker P j (F p) = ρ j.1 * P.circle.cutoff j.1 p := fun _ _ => ⟨rfl, rfl⟩
  have hζU : ∀ (j : P.circle.finite_centres.toFinset) p, p ∉ ball j.1 (200 * ρ j.1) →
      P.circle.cutoff j.1 p = 0 := by
    intro j p hp
    by_contra h
    exact hp (cgpMarkerCutoff_ne_zero P.toLocalChartFamily hΔ0 (.inl j) p h)
  have hcomp : ∀ (j : P.circle.finite_centres.toFinset) p, 0 < P.circle.cutoff j.1 p →
      3 / 4 * ρ j.1 ≤ ρ p ∧ ρ p ≤ 5 / 4 * ρ j.1 := by
    intro j p hpos
    have hm : 0 < cgpMarker P.toLocalChartFamily P.zero (.inl j) (F p) := by
      change 0 < ρ j.1 * P.circle.cutoff j.1 p
      exact mul_pos (hρ _) hpos
    obtain ⟨h1, h2⟩ := hAS (.inl j) p hm
    change 3 * ρ j.1 / 4 ≤ ρ p at h1
    change ρ p ≤ 5 * ρ j.1 / 4 at h2
    constructor <;> linarith
  have hplateau : ∀ (j : P.circle.finite_centres.toFinset) p, p ∈ ball j.1 (200 * ρ j.1) →
      ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6 → P.circle.cutoff j.1 p = 1 := by
    intro j p hp hη
    have hj := (Set.Finite.mem_toFinset _).mp j.2
    have h := P.toLocalChartFamilyQ.circle_cutoff_apply hj p
    simp only [mem_ball.mp hp, ↓reduceIte] at h
    rw [h]
    refine circleCutoffBump.one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right]
    have h8 : (circleCutoffBump : ContDiffBump (0 : ℝ²)).rIn = 8 := rfl
    rw [h8]
    exact le_of_lt (lt_trans hη (by norm_num))
  have hcount : ∀ p, (Finset.univ.filter fun j : P.circle.finite_centres.toFinset =>
      0 < P.circle.cutoff j.1 p).card ≤ gafMultiplicity := by
    intro p
    have hN := cgp_active_tags_ncard_le_active_bound P hΛ hΔ hμ hτ hLΛ hLmax he hT p
    set A : Set (GlobalBlockIndex P.toLocalChartFamily P.zero) :=
      {i | i ≠ cgpScaleTag P.toLocalChartFamily P.zero ∧
        i ≠ cgpEdgeTag P.toLocalChartFamily P.zero ∧
        p ∈ tsupport (cgpCutoff P.toLocalChartFamily P.zero i)} with hA
    let S := Finset.univ.filter fun j : P.circle.finite_centres.toFinset =>
      0 < P.circle.cutoff j.1 p
    have hsub : ((S.map ⟨Sum.inl, Sum.inl_injective⟩ :
        Finset (GlobalBlockIndex P.toLocalChartFamily P.zero)) : Set _) ⊆ A := by
      intro i hi
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image,
        Finset.mem_coe] at hi
      obtain ⟨j, hjS, rfl⟩ := hi
      have hpos : 0 < P.circle.cutoff j.1 p := (Finset.mem_filter.mp hjS).2
      refine ⟨by simp [cgpScaleTag], by simp [cgpEdgeTag], subset_tsupport _ ?_⟩
      exact hpos.ne'
    have hcard : (S.card : ℝ) ≤ A.ncard := by
      have := Set.ncard_le_ncard hsub (Set.toFinite A)
      rw [Set.ncard_coe_finset, Finset.card_map] at this
      exact_mod_cast this
    exact Nat.le_floor (hcard.trans hN)
  have hu : ∀ j, ‖gafCircleVector P j‖ ≤ 1 := fun _ => norm_blockVectorCLM_le _
  have hv : ∀ j, ‖gafCircleMarker P j‖ ≤ 1 := fun _ => norm_blockMarkerCLM_le _
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := markerLocalitySourceCutoff_row edgeTransition_contDiff
    (fun _ ht => edgeTransition_eq_zero ht) (fun _ ht => edgeTransition_eq_one ht)
    edgeTransition_mem_Icc cgpProfileBound_spec.1 abs_deriv_edgeTransition_le_cgpProfileBound
    gafMultiplicity (gafCircleVector P) (gafCircleMarker P) hu hv (fun j => ρ j.1)
    (fun _ => hρ _) ρ hρ (fun j => ball j.1 (200 * ρ j.1))
    (fun j => cgpCoord P.toLocalChartFamily P.zero (.inl j)) (fun j => P.circle.cutoff j.1) F
    hζU hblock hcount hcomp hplateau
  exact ⟨h1, h2, h3, h4, h6⟩

end DifferentialGeometry.Geometry.Collapse
