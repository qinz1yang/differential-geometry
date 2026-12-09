module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainChartBound
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainPatches
public import DifferentialGeometry.Geometry.Collapse.ClosedCollapseValidity
public import DifferentialGeometry.Geometry.Metric.CloudManifold
public import DifferentialGeometry.Analysis.Calculus.FDeriv.LeftInverse
public import DifferentialGeometry.Topology.Maps.Extension

public section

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

theorem slim_section_balls {Δ : ℝ} (hΔ : 1 ≤ Δ) {a : ℝ}
    (ha : a ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ))) :
    |a| ≤ 7 * 10 ^ 5 * Δ ∧ ∀ b ∈ closedBall a (1 / 100),
      b ∈ ball (0 : ℝ) (23 / 4 * (10 ^ 5 * Δ)) ∧ |b| < 6 * (10 ^ 5 * Δ) := by
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ha
  refine ⟨by linarith only [hΔ, ha], fun b hb => ?_⟩
  rw [mem_closedBall, Real.dist_eq] at hb
  have h := abs_sub_abs_le_abs_sub b a
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  constructor <;> linarith only [hΔ, ha, hb, h]

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

section Slim

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz}

theorem norm_slimCoord_le (j : P.slim.finite_centres.toFinset) :
    ‖axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)‖ ≤ 1 := by
  have h1 := norm_axisCoordCLM_le
  have h2 := norm_blockVectorCLM_le (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
    (.inr (.inl j) : GlobalBlockIndex P.toLocalChartFamily P.zero)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    change ‖axisCoordCLM‖ * ‖blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily
      P.zero => ℝ²) (.inr (.inl j) : GlobalBlockIndex P.toLocalChartFamily P.zero)‖ ≤ 1
    exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (one_mul 1).le)

theorem slimCoord_sgpFullGraph (j : P.slim.finite_centres.toFinset)
    (sgn cc zsgn zc : X → ℝ) (a : ℝ) :
    axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)
      (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc a) = a := by
  rw [ContinuousLinearMap.comp_apply, gafSlimVector, blockVectorCLM_apply, sgpFullGraph_own]
  exact axisCoordCLM_planeAxis a

theorem slimBlock_of_cutoff (j : P.slim.finite_centres.toFinset) {p : X}
    (hcut : P.slim.cutoff j.1 p = 1) :
    (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero p)) =
      ρ j.1 • (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p ∧
    gafSlimMarker P.toLocalChartFamily P.zero j
        ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
          (cgpGlobalMap P.toLocalChartFamily P.zero p)) = ρ j.1 := by
  have htag : cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j)) ∈
      gafStageTags P.toLocalChartFamily P.zero 2 := by
    change cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j)) ∈
      cgpSlimProjectionTags P.toLocalChartFamily P.zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hcut' : cgpMarkerCutoff P.toLocalChartFamily (.inr (.inl j)) p = 1 := hcut
  have hbl := markerBlock_projMap P.toLocalChartFamily P.zero htag axisCoordCLM p
  rw [hcut', mul_one] at hbl
  refine ⟨?_, hbl.2⟩
  calc _ = ρ j.1 • axisCoordCLM (cgpCoord P.toLocalChartFamily P.zero
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inr (.inl j))) p) := hbl.1
    _ = _ := by
      change ρ j.1 • axisCoordCLM (planeAxis ((P.slim.centre j.1
        ((Set.Finite.mem_toFinset _).mp j.2)).coord p)) = _
      rw [axisCoordCLM_planeAxis]

theorem slimCloud_mem (j : P.slim.finite_centres.toFinset) {p : X}
    (hp : p ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| ≤ 7 * 10 ^ 5 * Δ) :
    cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p ∈
      gafCloud P.toLocalChartFamily P.zero 2 := by
  have hmem : p ∈ slimCloudSet P.toLocalChartFamily 7 := ⟨j, hp, hη⟩
  exact ⟨p, hmem, rfl⟩

end Slim

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem sgpFullGraph_slope_le (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (i : P.slim.finite_centres.toFinset) (sgn cc zsgn zc : X → ℝ) (hsgn : ∀ j, |sgn j| ≤ 1)
    (hzsgn : ∀ k, |zsgn k| ≤ 1) (a : ℝ) :
    ‖fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero i sgn cc zsgn zc) a‖ ≤
      gafGraphOmega := by
  obtain ⟨hΛ, hΔ, -, -, hLΛ, -, he, hT, hσs, hσs1, -⟩ := C.std
  have hi : i.1 ∈ P.slim.centres := (Set.Finite.mem_toFinset _).mp i.2
  have hs01 := slim_comparison_list P.toLocalChartAtlasWithResidual hΛ hΔ hLΛ he hT hσs hσs1 hi
  have hs0 : ∀ k (hk : k ∈ P.zero.centres), sgpZeroMeets P.zero (Δ := Δ) (ρ := ρ) i.1 k hk →
      1 ≤ (P.zero.zero k hk).radius / ρ i.1 :=
    fun k hk hmt => (one_le_div_twenty hΔ hT).trans ((hs01.2.2.2.2.1 k hk hmt).1)
  exact ((full_model_bounds P.toLocalChartFamily P.zero hΔ hΛ hLΛ i sgn cc zsgn zc hsgn
    hzsgn hs0 hs01.2.2.2.1 a).1).trans sgpGraphBound_le_gafGraphOmega

theorem slim_of_graph (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) (sgn cc zsgn zc : X → ℝ)
    (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hcl : ∀ x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1),
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc
          ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)‖ < eg 2 ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
          fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
            ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
            (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j.1
              ((Set.Finite.mem_toFinset _).mp j.2)).coord x w)‖ ≤
          eg 2 * Real.sqrt ((ρ j.1)⁻¹ ^ 2 * g.inner x w w))
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 2) {q : X}
    (hq : cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q = x)
    (hqj : q ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q| ≤ 8 * 10 ^ 5 * Δ) :
    ∀ v ∈ C.plane 2 x, ‖v‖ ≤ 2 * gafGraphOmega *
      ‖axisCoordCLM (gafSlimVector P.toLocalChartFamily P.zero j v)‖ := by
  have hrough := (hcl q hqj hη).2
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E3) q) := inferInstanceAs (FiniteDimensional ℝ E3)
  have hπT : ∀ y, axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)
      (fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
        ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q) y) = y :=
    DifferentialGeometry.Analysis.leftInverse_fderiv _ (slimCoord_sgpFullGraph j sgn cc zsgn zc)
      ((contDiff_sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc).differentiable (by simp) _)
  have hT : ∀ y, ‖fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
      ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q) y‖ ≤
      gafGraphOmega * ‖y‖ := fun y =>
    ((fderiv ℝ _ _).le_opNorm y).trans (mul_le_mul_of_nonneg_right
      (C.sgpFullGraph_slope_le j sgn cc zsgn zc hsgn hzsgn _) (norm_nonneg y))
  obtain ⟨i, hPP⟩ := C.test2.2.2.1 x hx
  have hPPq := hPP q hq
  intro v hv
  exact DifferentialGeometry.Analysis.retained_coordinate_of_pp_rescaled (V := TangentSpace 𝓘(ℝ, E3) q)
    (H := BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (E := ℝ)
    (ci := ρ i.1) (cj := ρ j.1) (e := eg 2) (Ω := gafGraphOmega)
    (mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) q)
    (ContinuousLinearMap.toLinearMap₁₂ (g.inner q)) (fun w hw => by simpa using g.pos q w hw)
    (C.plane 2 x) (hρ i.1) (hρ j.1) (C.numbers.1 2).2.2.2 hPPq.1 hPPq.2.1
    (fun w hw => hPPq.2.2.1 w (fun k hk => by simpa using hw k hk))
    (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    (norm_slimCoord_le j)
    (fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
      ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q))
    hπT hT
    (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j.1
      ((Set.Finite.mem_toFinset _).mp j.2)).coord q)
    hrough one_le_gafGraphOmega (os_small R 2) v hv

theorem slim_retained_coordinate (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset)
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 2) {q : X}
    (hq : cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q = x)
    (hqj : q ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q| ≤ 8 * 10 ^ 5 * Δ) :
    ∀ v ∈ C.plane 2 x, ‖v‖ ≤ 2 * gafGraphOmega *
      ‖axisCoordCLM (gafSlimVector P.toLocalChartFamily P.zero j v)‖ :=
  by
    obtain ⟨sgn, cc, zsgn, zc, hsgn, hzsgn, hcl⟩ := R.slim j
    exact C.slim_of_graph R j sgn cc zsgn zc hsgn hzsgn hcl hx hq hqj hη

theorem slim_section (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) :
    ∃ secE : ℝ → X, ContinuousOn secE (ball 0 (23 / 4 * (10 ^ 5 * Δ))) ∧
      ∀ b ∈ ball (0 : ℝ) (23 / 4 * (10 ^ 5 * Δ)),
        (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE b) = b ∧
        secE b ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧ P.slim.cutoff j.1 (secE b) = 1 ∧
        3 / 4 * ρ j.1 ≤ ρ (secE b) ∧ ρ (secE b) ≤ 5 / 4 * ρ j.1 := by
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  have hj : j.1 ∈ P.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hbud : Λ * (10 ^ 6 * Δ) ≤ 1 / 4 := by
    simpa only [show (10 : ℝ) ^ 6 = 1000000 by norm_num] using C.small
  obtain ⟨sec, hsc, hs⟩ := Collapse.slim_section P.toLocalChartFamily (by linarith only [hΔ]) hΛ hbud hj
  obtain ⟨secE, hcont, heq⟩ := DifferentialGeometry.Topology.exists_continuousOn_extension j.1 sec hsc
  refine ⟨secE, hcont, fun b hb => ?_⟩
  rw [heq b hb]
  exact hs ⟨b, hb⟩

theorem slim_scale (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw) {p : X} {r : ℝ}
    (hx : cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p ∈
      gafCloud P.toLocalChartFamily P.zero 2) (hr : 3 / 4 * r ≤ ρ p) (hΞ : Ξ 2 ≤ 1 / 10) :
    9 / 20 * S 2 * r ≤ S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)) ∧
      S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)) / 4 ≤
        3 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p))) := by
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  obtain ⟨hΞ2, hS2, -, -⟩ := C.numbers.1 2
  have hxe := gafCloud_subset_enlarged P.toLocalChartFamily P.zero (by linarith only [hΔ]) 2 hx
  have hQ3 : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero p) =
      cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p :=
    gafStageQ_starProjection_globalMap P.toLocalChartFamily P.zero 2 p
  have hrat := gafCloudEnlarged_preimage_ratio P.toLocalChartFamily P.zero hΔ hΛ C.small 2
    (C.sel 2) (C.hsel 2) _ hxe p hQ3
  have hsel0 := hρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
    (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p))
  have hinv : 10 ≤ (Ξ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hΞ2]
    linarith only [hΞ]
  refine ⟨?_, ?_⟩
  · have hlower : 9 / 20 * r ≤ ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)) := by
      linarith only [hrat.1, hr]
    calc
      9 / 20 * S 2 * r = S 2 * (9 / 20 * r) := by ring
      _ ≤ S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)) :=
        mul_le_mul_of_nonneg_left hlower hS2.le
  · have hr0 : 0 ≤ S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)) := mul_nonneg hS2.le hsel0.le
    have hmul := mul_le_mul_of_nonneg_right hinv hr0
    nlinarith only [hmul, hr0]

theorem slim_hgraph (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) (sgn cc zsgn zc : X → ℝ)
    (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hcl : ∀ x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1),
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc
          ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)‖ < eg 2 ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
          fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
            ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
            (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j.1
              ((Set.Finite.mem_toFinset _).mp j.2)).coord x w)‖ ≤
          eg 2 * Real.sqrt ((ρ j.1)⁻¹ ^ 2 * g.inner x w w))
    (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2))
    {p : X} (hp : p ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1))
    (hη : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| ≤ 7 * 10 ^ 5 * Δ) :
    ∃ (R₀ m sl : ℝ) (L : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
      (gr : L → Lᗮ), (∀ v' ∈ L, m * ‖v'‖ ≤
          ‖axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j) v'‖) ∧
      sl < m ∧ Module.finrank ℝ L = Module.finrank ℝ ℝ ∧ ContDiffOn ℝ ∞ gr (ball 0 R₀) ∧
      (∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ gr t‖ ≤ sl) ∧
      O.zeroSet ∩ ball (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)
          (3 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)))) =
        {z | ∃ t ∈ ball (0 : L) R₀, z = cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p + orthogonalCoordinateSum L (t, gr t)} ∩
          ball (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)
            (3 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
              (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)))) := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  have hcl7 := slimCloud_mem j hp hη
  have hΩ := one_le_gafGraphOmega
  have hm : ∀ v ∈ C.plane 2 (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p),
      1 / (2 * gafGraphOmega) * ‖v‖ ≤
        ‖axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j) v‖ := by
    intro v hv
    have h06 := C.slim_of_graph R j sgn cc zsgn zc hsgn hzsgn hcl hcl7 rfl hp
      (by linarith only [hΔ, hη]) v hv
    rw [ContinuousLinearMap.comp_apply, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith only [h06]
  have hdim : Module.finrank ℝ (C.plane 2 (cgpProjMap P.toLocalChartFamily P.zero
      (cgpSlimProjectionTags P.toLocalChartFamily P.zero) p)) = Module.finrank ℝ ℝ := by
    rw [(C.test2.1 _ hcl7).1, Module.finrank_self]
    rfl
  exact CloudManifold.exists_orthogonalGraph_representation O (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
    ⟨_, hcl7⟩ hm (R.eps_lt_margin 2).2 hdim

theorem slimPatch_near_graph (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    (Φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hval : ∀ x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1),
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        Φ ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)‖ < eg 2) :
    ∀ w ∈ C.slimPatch j,
      ∃ (y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (sw : ℝ),
        sw ∈ (univ : Set ℝ) ∧ ‖(ρ j.1)⁻¹ • y - Φ sw‖ ≤ eg 2 ∧
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y = ρ j.1 • sw ∧
        ‖w - y‖ ≤ 25 / 12 * Ξ 2 * S 2 * ρ j.1 := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  intro w hw
  obtain ⟨q, -, hqb, -, hηq, -, -, hu, -, hmw⟩ := C.slimPatch_witness j w hw
  have hqb' : q ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) := by
    simpa only [show (10 : ℝ) ^ 6 = 1000000 by norm_num] using hqb
  have hηq' : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q| ≤
      8 * 10 ^ 5 * Δ := by linarith only [hΔ, hηq]
  have hv := hval q hqb' hηq'
  have hQ3 : (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
      (cgpGlobalMap P.toLocalChartFamily P.zero q) =
      cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q :=
    gafStageQ_starProjection_globalMap P.toLocalChartFamily P.zero 2 q
  refine ⟨cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) q,
    (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord q, mem_univ _, hv.le, ?_, ?_⟩
  · rw [← hQ3, smul_eq_mul]
    exact hu
  · rw [← hQ3]
    exact hmw.le

theorem slim_section_point (j : P.slim.finite_centres.toFinset) (hΔ : 1 ≤ Δ) (secE : ℝ → X)
    (hsec : ∀ b ∈ ball (0 : ℝ) (23 / 4 * (10 ^ 5 * Δ)),
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE b) = b ∧
      secE b ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧ P.slim.cutoff j.1 (secE b) = 1 ∧
      3 / 4 * ρ j.1 ≤ ρ (secE b) ∧ ρ (secE b) ≤ 5 / 4 * ρ j.1)
    {a : ℝ} (ha : a ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ))) :
    secE a ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE a)| ≤
        7 * 10 ^ 5 * Δ ∧ 3 / 4 * ρ j.1 ≤ ρ (secE a) := by
  have hballs := slim_section_balls hΔ ha
  have ha' := (hballs.2 a (mem_closedBall_self (by norm_num))).1
  have hs := hsec a ha'
  refine ⟨hs.2.1, ?_, hs.2.2.2.1⟩
  rw [hs.1]
  exact hballs.1

theorem slim_hxC (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    (Φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hval : ∀ x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1),
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        Φ ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)‖ < eg 2)
    (hΞ : Ξ 2 ≤ 1 / 10) (secE : ℝ → X)
    (hsec : ∀ b ∈ ball (0 : ℝ) (23 / 4 * (10 ^ 5 * Δ)),
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE b) = b ∧
      secE b ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧ P.slim.cutoff j.1 (secE b) = 1 ∧
      3 / 4 * ρ j.1 ≤ ρ (secE b) ∧ ρ (secE b) ≤ 5 / 4 * ρ j.1) :
    ∀ a ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), a ∈ (univ : Set ℝ) ∧
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
          (secE a) - Φ a‖ ≤ eg 2 ∧
      9 / 20 * S 2 * ρ j.1 ≤ S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (secE a))) ∧
      S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (secE a))) / 4 ≤
        3 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (secE a)))) := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  intro a ha
  have hballs := slim_section_balls hΔ ha
  have hpt := slim_section_point j hΔ secE hsec ha
  have hη : (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE a) = a :=
    (hsec a (hballs.2 a (mem_closedBall_self (by norm_num))).1).1
  have hv := hval (secE a) hpt.1 (by linarith only [hΔ, hpt.2.1])
  rw [hη] at hv
  exact ⟨mem_univ a, hv.le, C.slim_scale (slimCloud_mem j hpt.1 hpt.2.1) hpt.2.2 hΞ⟩

theorem slim_hplat (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    {O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2)}
    (hO : C.slot 2 = .active O) (secE : ℝ → X)
    (hsec : ∀ b ∈ ball (0 : ℝ) (23 / 4 * (10 ^ 5 * Δ)),
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE b) = b ∧
      secE b ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧ P.slim.cutoff j.1 (secE b) = 1 ∧
      3 / 4 * ρ j.1 ≤ ρ (secE b) ∧ ρ (secE b) ≤ 5 / 4 * ρ j.1) :
    ∀ a ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), ∀ b ∈ closedBall a (1 / 100),
      secE b ∈ {p | p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)} ∧
      C.stageMap 2 (secE b) ∈ O.zeroSet := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  intro a ha b hb
  have hb' := (slim_section_balls hΔ ha).2 b hb
  have hs := hsec b hb'.1
  have hball' : secE b ∈ ball j.1 (1000000 * Δ * ρ j.1) := by
    simpa only [show (10 : ℝ) ^ 6 = 1000000 by norm_num] using hs.2.1
  have h6 : |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE b)| <
      6 * (10 ^ 5 * Δ) := by
    rw [hs.1]
    exact hb'.2
  exact ⟨⟨hball', h6⟩, (C.plat hO (p := secE b) ⟨j, hball', h6⟩).2.2⟩

theorem slim_hsecv (j : P.slim.finite_centres.toFinset) (hΔ : 1 ≤ Δ) (secE : ℝ → X)
    (hsec : ∀ b ∈ ball (0 : ℝ) (23 / 4 * (10 ^ 5 * Δ)),
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE b) = b ∧
      secE b ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧ P.slim.cutoff j.1 (secE b) = 1 ∧
      3 / 4 * ρ j.1 ≤ ρ (secE b) ∧ ρ (secE b) ≤ 5 / 4 * ρ j.1) :
    ∀ a ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), ∀ b ∈ closedBall a (1 / 100),
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero (secE b))) = ρ j.1 • b ∧
      gafSlimMarker P.toLocalChartFamily P.zero j
          ((gafStageQ P.toLocalChartFamily P.zero 2).starProjection
            (cgpGlobalMap P.toLocalChartFamily P.zero (secE b))) = ρ j.1 := by
  intro a ha b hb
  have hs := hsec b ((slim_section_balls hΔ ha).2 b hb).1
  have h := slimBlock_of_cutoff j hs.2.2.1
  rw [hs.1] at h
  exact h

theorem slim_hgraph_section (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) (sgn cc zsgn zc : X → ℝ)
    (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hcl : ∀ x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1),
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc
          ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)‖ < eg 2 ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
          fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
            ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
            (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j.1
              ((Set.Finite.mem_toFinset _).mp j.2)).coord x w)‖ ≤
          eg 2 * Real.sqrt ((ρ j.1)⁻¹ ^ 2 * g.inner x w w))
    (O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2)) (secE : ℝ → X)
    (hsec : ∀ b ∈ ball (0 : ℝ) (23 / 4 * (10 ^ 5 * Δ)),
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE b) = b ∧
      secE b ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧ P.slim.cutoff j.1 (secE b) = 1 ∧
      3 / 4 * ρ j.1 ≤ ρ (secE b) ∧ ρ (secE b) ≤ 5 / 4 * ρ j.1) :
    ∀ a ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
    ∃ (R₀ m sl : ℝ) (L : Submodule ℝ (BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)))
      (gr : L → Lᗮ), (∀ v' ∈ L, m * ‖v'‖ ≤
          ‖axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j) v'‖) ∧
      sl < m ∧ Module.finrank ℝ L = Module.finrank ℝ ℝ ∧ ContDiffOn ℝ ∞ gr (ball 0 R₀) ∧
      (∀ t ∈ ball (0 : L) R₀, ‖fderiv ℝ gr t‖ ≤ sl) ∧
      O.zeroSet ∩ ball (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
          (secE a)) (3 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (secE a))))) =
        {z | ∃ t ∈ ball (0 : L) R₀, z = cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (secE a) + orthogonalCoordinateSum L (t, gr t)} ∩
          ball (cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
            (secE a)) (3 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
              (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (secE a))))) := by
  intro a ha
  have hpt := slim_section_point j C.std.2.1 secE hsec ha
  exact C.slim_hgraph R j sgn cc zsgn zc hsgn hzsgn hcl O hpt.1 hpt.2.1

theorem slimPatch_eq_of_active (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    {O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2)}
    (hO : C.slot 2 = .active O) :
    C.slimPatch j = markedPatch O.zeroSet
      (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
      (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) := by
  unfold slimPatch
  rw [hO]
  rfl

theorem slim_markedPatch_near_graph_of_active (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset)
    {O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2)}
    (hO : C.slot 2 = .active O)
    (Φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²))
    (hval : ∀ x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1),
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        Φ ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)‖ < eg 2) :
    ∀ w ∈ markedPatch O.zeroSet
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
      ∃ (y : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (sw : ℝ),
        sw ∈ (univ : Set ℝ) ∧ ‖(ρ j.1)⁻¹ • y - Φ sw‖ ≤ eg 2 ∧
        (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) y = ρ j.1 • sw ∧
        ‖w - y‖ ≤ 25 / 12 * Ξ 2 * S 2 * ρ j.1 := fun w hw =>
  C.slimPatch_near_graph j Φ hval w ((Set.ext_iff.mp (C.slimPatch_eq_of_active j hO) w).mpr hw)

theorem slot_two_active (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (j : P.slim.finite_centres.toFinset) :
    ∃ O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2),
      C.slot 2 = .active O := by
  have hj : j.1 ∈ P.slim.centres := (Set.Finite.mem_toFinset _).mp j.2
  cases hO : C.slot 2 with
  | active O => exact ⟨O, rfl⟩
  | inactive h =>
    exfalso
    have h' : P.slim.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj

theorem slim_core (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) (sgn cc zsgn zc : X → ℝ)
    (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hcl : ∀ x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1),
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc
          ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)‖ < eg 2 ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
          fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
            ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
            (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j.1
              ((Set.Finite.mem_toFinset _).mp j.2)).coord x w)‖ ≤
          eg 2 * Real.sqrt ((ρ j.1)⁻¹ ^ 2 * g.inner x w w))
    {O : CloudManifold (gafStageDim 2) Kj (Ξ 2) (cw 2) (gafCloud P.toLocalChartFamily P.zero 2)
      (gafCloudEnlarged P.toLocalChartFamily P.zero 2) (fun x => S 2 * ρ (C.sel 2 x)) (C.plane 2)}
    (hO : C.slot 2 = .active O) (secE : ℝ → X)
    (hsecC : ContinuousOn secE (ball 0 (23 / 4 * (10 ^ 5 * Δ))))
    (hsec : ∀ b ∈ ball (0 : ℝ) (23 / 4 * (10 ^ 5 * Δ)),
      (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord (secE b) = b ∧
      secE b ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1) ∧ P.slim.cutoff j.1 (secE b) = 1 ∧
      3 / 4 * ρ j.1 ≤ ρ (secE b) ∧ ρ (secE b) ≤ 5 / 4 * ρ j.1) :
    BijOn ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (markedPatch O.zeroSet (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ))
        (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      (∀ w ∈ markedPatch O.zeroSet
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ),
        ∃ p ∈ {p | p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
          |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)},
          C.stageMap 2 p = w) ∧
      ∃ φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
        InvOn φ ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (markedPatch O.zeroSet (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily
            P.zero j)) (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ))
          (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
        MapsTo φ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) (markedPatch O.zeroSet
          (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ)) ∧
        ∀ K ⊆ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), IsCompact K →
          IsCompact (markedPatch O.zeroSet
            (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
            (gafSlimMarker P.toLocalChartFamily P.zero j) (ρ j.1) (10 ^ 5 * Δ) ∩
            ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) ⁻¹'
              K) := by
  have hΔ : 1 ≤ Δ := C.std.2.1
  have hc0 := C.c_pos 2
  have hc1 := C.c_le 2
  have hxC := C.slim_hxC j (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
    (fun x hx hη => (hcl x hx hη).1) O.eps_le secE hsec
  have hv : ‖gafSlimMarker P.toLocalChartFamily P.zero j‖ ≤ 1 := norm_blockMarkerCLM_le _
  have hΦd : ∀ b ∈ (univ : Set ℝ),
      DifferentiableAt ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc) b :=
    fun b _ => (contDiff_sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc).differentiable
      (by simp) b
  have hcont : ∀ a ∈ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)),
      ContinuousOn (fun b => C.stageMap 2 (secE b)) (closedBall a (1 / 100)) :=
    fun a ha => (C.stageMap_contMDiff 2).continuous.comp_continuousOn
      (hsecC.mono fun b hb => ((slim_section_balls hΔ ha).2 b hb).1)
  have hs1 : 5 / 4 * c 2 ≤ 1 / 100 := by linarith only [hc1]
  have hs2 : 5 / 4 * c 2 < 1 / 10 := by linarith only [hc1]
  with_reducible_and_instances
    exact one_sheet (M := X) (R := ρ j.1) (ℓ := 10 ^ 5 * Δ)
      (Ω := gafGraphOmega) (e := eg 2) (ε := Ξ 2) (S := S 2) (c := c 2)
      O.zeroSet (axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily
        P.zero j)) (norm_slimCoord_le j) (gafSlimMarker P.toLocalChartFamily P.zero j)
      (hv := hv) (hρ j.1) one_le_gafGraphOmega (C.numbers.1 2).2.1
      (R.os 2).2.1.le (C.numbers.1 2).1.le (R.os 2).1.le
      (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc) convex_univ
      (hΦ := hΦd)
      (fun b _ => C.sgpFullGraph_slope_le j sgn cc zsgn zc hsgn hzsgn b)
      (fun a => cgpProjMap P.toLocalChartFamily P.zero (cgpSlimProjectionTags P.toLocalChartFamily P.zero)
        (secE a))
      (fun a => S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (secE a))))
      (fun a => 3 * (Ξ 2)⁻¹ * (S 2 * ρ (C.sel 2 (cgpProjMap P.toLocalChartFamily P.zero
        (cgpSlimProjectionTags P.toLocalChartFamily P.zero) (secE a)))))
      (hxC := by with_reducible_and_instances exact hxC)
      (hgraph := by with_reducible_and_instances
        exact C.slim_hgraph_section R j sgn cc zsgn zc hsgn hzsgn hcl O secE hsec)
      (hMW := by with_reducible_and_instances
        exact C.slim_markedPatch_near_graph_of_active j hO (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
          (fun x hx hη => (hcl x hx hη).1)) (C.stageMap 2)
      (fun q => (gafStageQ P.toLocalChartFamily P.zero 2).starProjection
        (cgpGlobalMap P.toLocalChartFamily P.zero q)) secE ρ
      {p | p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)}
      (r₀ := 1 / 100) hc0.le hs1 hs2
      (hcont := hcont)
      (slim_hsecv j hΔ secE hsec)
      (fun _ _ b _ => (C.stageMap_error 2 (secE b)).le)
      (fun a ha b hb => (hsec b ((slim_section_balls hΔ ha).2 b hb).1).2.2.2.2)
      (C.slim_hplat j hO secE hsec)

theorem slim_chart_one_sheet_of_graph (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) (sgn cc zsgn zc : X → ℝ)
    (hsgn : ∀ j, |sgn j| ≤ 1) (hzsgn : ∀ k, |zsgn k| ≤ 1)
    (hcl : ∀ x ∈ ball j.1 (10 ^ 6 * Δ * ρ j.1),
      |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x| ≤ 8 * 10 ^ 5 * Δ →
      ‖(ρ j.1)⁻¹ • cgpProjMap P.toLocalChartFamily P.zero
          (cgpSlimProjectionTags P.toLocalChartFamily P.zero) x -
        sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc
          ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)‖ < eg 2 ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ j.1)⁻¹ • mvfderiv 𝓘(ℝ, E3) (cgpProjMap P.toLocalChartFamily P.zero
            (cgpSlimProjectionTags P.toLocalChartFamily P.zero)) x w -
          fderiv ℝ (sgpFullGraph P.toLocalChartFamily P.zero j sgn cc zsgn zc)
            ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord x)
            (mvfderiv 𝓘(ℝ, E3) (P.slim.centre j.1
              ((Set.Finite.mem_toFinset _).mp j.2)).coord x w)‖ ≤
          eg 2 * Real.sqrt ((ρ j.1)⁻¹ ^ 2 * g.inner x w w)) :
    BijOn ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.slimPatch j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      (∀ w ∈ C.slimPatch j, ∃ p, (p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) ∧
        C.stageMap 2 p = w) ∧
      ∃ φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
        InvOn φ ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (C.slimPatch j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
        MapsTo φ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) (C.slimPatch j) ∧
        ∀ K ⊆ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), IsCompact K →
          IsCompact (C.slimPatch j ∩
            ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) ⁻¹'
              K) :=
  by
    obtain ⟨O, hO⟩ := C.slot_two_active j
    obtain ⟨secE, hsecC, hsec⟩ := C.slim_section j
    rw [C.slimPatch_eq_of_active j hO]
    exact C.slim_core R j sgn cc zsgn zc hsgn hzsgn hcl hO secE hsecC hsec

theorem slim_chart_one_sheet (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.slim.finite_centres.toFinset) :
    BijOn ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
        (C.slimPatch j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
      (∀ w ∈ C.slimPatch j, ∃ p, (p ∈ ball j.1 (1000000 * Δ * ρ j.1) ∧
        |(P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord p| < 6 * (10 ^ 5 * Δ)) ∧
        C.stageMap 2 p = w) ∧
      ∃ φ : ℝ → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
        InvOn φ ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j))
          (C.slimPatch j) (ball 0 (11 / 2 * (10 ^ 5 * Δ))) ∧
        MapsTo φ (ball 0 (11 / 2 * (10 ^ 5 * Δ))) (C.slimPatch j) ∧
        ∀ K ⊆ ball (0 : ℝ) (11 / 2 * (10 ^ 5 * Δ)), IsCompact K →
          IsCompact (C.slimPatch j ∩
            ((ρ j.1)⁻¹ • axisCoordCLM.comp (gafSlimVector P.toLocalChartFamily P.zero j)) ⁻¹'
              K) :=
  by
    obtain ⟨sgn, cc, zsgn, zc, hsgn, hzsgn, hcl⟩ := R.slim j
    exact C.slim_chart_one_sheet_of_graph R j sgn cc zsgn zc hsgn hzsgn hcl

end StageChain

end DifferentialGeometry.Geometry.Collapse
