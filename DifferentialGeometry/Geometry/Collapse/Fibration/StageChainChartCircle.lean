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

variable {X : Type} [MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ}

theorem circle_chart_section (P : LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V) (hΛ : 0 ≤ Λ) (hbud : Λ * 102 ≤ 1 / 4)
    (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    ∃ secE : ℝ² → X, ContinuousOn secE (ball 0 (23 / 4)) ∧ ∀ b ∈ ball (0 : ℝ²) (23 / 4),
      cgpCoord P.toLocalChartFamily P.zero (.inl j) (secE b) = b ∧
      secE b ∈ ball j.1 (200 * ρ j.1) ∧ P.circle.cutoff j.1 (secE b) = 1 ∧
      3 / 4 * ρ j.1 ≤ ρ (secE b) ∧ ρ (secE b) ≤ 5 / 4 * ρ j.1 := by
  have hj : j.1 ∈ P.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  obtain ⟨sec, hsc, hs⟩ := circle_section P.toLocalChartFamily hΛ hbud hj
  obtain ⟨secE, hcont, heq⟩ := DifferentialGeometry.Topology.exists_continuousOn_extension j.1 sec hsc
  refine ⟨secE, hcont, fun b hb => ?_⟩
  rw [heq b hb]
  exact hs ⟨b, hb⟩

namespace StageChain

variable {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ
    εr e T V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem circle_retained_coordinate (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.toLocalChartFamily.circle.finite_centres.toFinset)
    {x : BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)}
    (hx : x ∈ gafCloud P.toLocalChartFamily P.zero 0) {q : X}
    (hq : cgpGlobalMap P.toLocalChartFamily P.zero q = x) (hqj : q ∈ ball j.1 (200 * ρ j.1))
    (hη : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) q‖ ≤ 8) :
    ∀ v ∈ C.plane 0 x,
      ‖v‖ ≤ 2 * gafGraphOmega * ‖gafCircleVector P.toLocalChartAtlas j v‖ := by
  have hj : j.1 ∈ P.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  obtain ⟨Φ, hΦs, hΦown, hΦbd, hΦcl⟩ := R.circle j.1 hj
  obtain ⟨-, hrough⟩ := hΦcl q hqj hη
  obtain ⟨i, hPP⟩ := C.test0.2.2.1 x hx
  obtain ⟨hsurj, hnorm, hlow, -⟩ := hPP q hq
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E3) q) := inferInstanceAs (FiniteDimensional ℝ E3)
  have hρi := hρ i.1
  have hρj := hρ j.1
  have hown : ∀ a, gafCircleVector P.toLocalChartAtlas j (Φ a) = a := by
    intro a
    rw [gafCircleVector, blockVectorCLM_apply, hΦown j rfl a]
    rfl
  have hπT : ∀ y, gafCircleVector P.toLocalChartAtlas j
      (fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily j.1 hj q) y) = y :=
    DifferentialGeometry.Analysis.leftInverse_fderiv _ hown ((hΦs.differentiable (by simp)) _)
  have hT : ∀ y, ‖fderiv ℝ Φ (cgpCircleCoord P.toLocalChartFamily j.1 hj q) y‖ ≤
      gafGraphOmega * ‖y‖ := fun y =>
    ((fderiv ℝ Φ _).le_opNorm y).trans (mul_le_mul_of_nonneg_right
      ((hΦbd _).1.trans tcpGraphConst_le_gafGraphOmega) (norm_nonneg y))
  exact DifferentialGeometry.Analysis.retained_coordinate_of_pp_rescaled (V := TangentSpace 𝓘(ℝ, E3) q)
    (H := BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)) (E := ℝ²)
    (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap P.toLocalChartFamily P.zero) q)
    (ContinuousLinearMap.toLinearMap₁₂ (g.inner q)) (fun w hw => by simpa using g.pos q w hw)
    (C.plane 0 x) hρi hρj (C.numbers.1 0).2.2.2 hsurj hnorm
    (fun w hw => hlow w (fun k hk => by simpa using hw k hk))
    (gafCircleVector P.toLocalChartAtlas j) (norm_blockVectorCLM_le _) _ hπT hT _ hrough
    one_le_gafGraphOmega (os_small R 0)

theorem circle_chart_one_sheet (C : StageChain P.toLocalChartAtlas Kj Ξ Γ S eg c cw)
    (R : RoughStratumCharts P Ξ S eg cw) (j : P.toLocalChartFamily.circle.finite_centres.toFinset) :
    BijOn ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (C.circlePatch j)
        (ball 0 (11 / 2 * 1)) ∧
      (∀ w ∈ C.circlePatch j, ∃ p, (p ∈ ball j.1 (200 * ρ j.1) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6) ∧ C.stageMap 0 p = w) ∧
      ∃ φ : ℝ² → BlockSpace (fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²),
        ContDiffOn ℝ ∞ φ (ball 0 (11 / 2 * 1)) ∧
        InvOn φ ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) (C.circlePatch j)
          (ball 0 (11 / 2 * 1)) ∧
        MapsTo φ (ball 0 (11 / 2 * 1)) (C.circlePatch j) ∧
        ∀ K ⊆ ball (0 : ℝ²) (11 / 2 * 1), IsCompact K →
          IsCompact (C.circlePatch j ∩
            ((ρ j.1)⁻¹ • gafCircleVector P.toLocalChartAtlas j) ⁻¹' K) := by
  obtain ⟨hΛ, hΔ, -⟩ := C.std
  have hj : j.1 ∈ P.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hρj := hρ j.1
  have hbud : Λ * 102 ≤ 1 / 4 := by
    have h := C.small
    nlinarith only [h, hΛ, hΔ]
  obtain ⟨Φ, hΦs, -, hΦbd, hΦcl⟩ := R.circle j.1 hj
  obtain ⟨secE, hsecC, hsec⟩ := circle_chart_section P.toLocalChartAtlas hΛ hbud j
  have hΩ := one_le_gafGraphOmega
  obtain ⟨hΞ0, hS0, -, he0⟩ := C.numbers.1 0
  obtain ⟨hεos, heos, -⟩ := R.os 0
  have hc0 := C.c_pos 0
  have hc1 := C.c_le 0
  have hsub : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1), closedBall a (1 / 100) ⊆ ball (0 : ℝ²) (23 / 4) := by
    intro a ha b hb
    rw [mem_ball_zero_iff] at ha ⊢
    rw [mem_closedBall, dist_eq_norm] at hb
    have h2 : ‖b‖ ≤ ‖b - a‖ + ‖a‖ := by
      simpa only [sub_neg_eq_add, sub_add_cancel, norm_neg] using norm_sub_le (b - a) (-a)
    linarith only [ha, hb, h2]
  have hsub6 : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1), ∀ b ∈ closedBall a (1 / 100), ‖b‖ < 6 := by
    intro a ha b hb
    exact (mem_ball_zero_iff.mp (hsub a ha hb)).trans (by norm_num)
  cases hO : C.slot 0 with
  | inactive h =>
    exfalso
    have h' : P.circle.centres = ∅ := h
    exact Set.eq_empty_iff_forall_notMem.mp h' _ hj
  | active O =>
  have hpatch : C.circlePatch j = markedPatch O.zeroSet (gafCircleVector P.toLocalChartAtlas j)
      (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1 := by
    unfold circlePatch
    rw [hO]
    rfl
  have hblock : ∀ b ∈ ball (0 : ℝ²) (23 / 4),
      gafCircleVector P.toLocalChartAtlas j (cgpGlobalMap P.toLocalChartFamily P.zero (secE b)) =
        ρ j.1 • b ∧
      gafCircleMarker P.toLocalChartAtlas j (cgpGlobalMap P.toLocalChartFamily P.zero (secE b)) =
        ρ j.1 := by
    intro b hb
    obtain ⟨hη, -, hcut, -⟩ := hsec b hb
    have hcut' : cgpMarkerCutoff P.toLocalChartFamily (.inl j) (secE b) = 1 := hcut
    have hbl := cgpGlobalMap_markerBlock P.toLocalChartFamily P.zero (.inl j) (secE b)
    rw [hcut', mul_one] at hbl
    refine ⟨?_, ?_⟩
    · change blockVectorCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl j))
          (cgpGlobalMap P.toLocalChartFamily P.zero (secE b)) = _
      rw [hbl.1]
      change ρ j.1 • cgpCoord P.toLocalChartFamily P.zero (.inl j) (secE b) = _
      rw [hη]
    · change blockMarkerCLM (V := fun _ : GlobalBlockIndex P.toLocalChartFamily P.zero => ℝ²)
        (cgpMarkerTag P.toLocalChartFamily P.zero (.inl j))
          (cgpGlobalMap P.toLocalChartFamily P.zero (secE b)) = _
      rw [hbl.2]
      rfl
  have hcloud : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1),
      cgpGlobalMap P.toLocalChartFamily P.zero (secE a) ∈ gafCloud P.toLocalChartFamily P.zero 0 := by
    intro a ha
    have ha' : a ∈ ball (0 : ℝ²) (23 / 4) := hsub a ha (mem_closedBall_self (by norm_num))
    obtain ⟨hη, hball, -⟩ := hsec a ha'
    rw [gafCloud_zero]
    refine ⟨secE a, ⟨j, hball, ?_⟩, rfl⟩
    rw [hη]
    rw [mem_ball_zero_iff] at ha
    linarith only [ha]
  have hxC : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1), a ∈ (univ : Set ℝ²) ∧
      ‖(ρ j.1)⁻¹ • cgpGlobalMap P.toLocalChartFamily P.zero (secE a) - Φ a‖ ≤ eg 0 ∧
      9 / 20 * S 0 * ρ j.1 ≤ S 0 * ρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a))) ∧
      S 0 * ρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a))) / 4 ≤
        3 * (Ξ 0)⁻¹ * (S 0 * ρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a)))) := by
    intro a ha
    have ha' : a ∈ ball (0 : ℝ²) (23 / 4) := hsub a ha (mem_closedBall_self (by norm_num))
    obtain ⟨hη, hball, -, hsc1, -⟩ := hsec a ha'
    have hη' : cgpCircleCoord P.toLocalChartFamily j.1 hj (secE a) = a := hη
    have hval := (hΦcl (secE a) hball (by
      rw [hη']
      rw [mem_ball_zero_iff] at ha
      linarith only [ha])).1
    rw [hη'] at hval
    have hxe : cgpGlobalMap P.toLocalChartFamily P.zero (secE a) ∈
        gafCloudEnlarged P.toLocalChartFamily P.zero 0 :=
      gafCloud_subset_enlarged P.toLocalChartFamily P.zero (by linarith only [hΔ]) 0 (hcloud a ha)
    have hrat := gafCloudEnlarged_preimage_ratio P.toLocalChartFamily P.zero hΔ hΛ C.small 0
      (C.sel 0) (C.hsel 0) _ hxe (secE a) (gafStageQ_zero_starProjection _ _)
    have hsel0 := hρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a)))
    have hΞle : Ξ 0 ≤ 1 / 10 := O.eps_le
    have hinv : 10 ≤ (Ξ 0)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hΞ0]
      linarith only [hΞle]
    refine ⟨mem_univ a, hval.le, ?_, ?_⟩
    · have hlower : 9 / 20 * ρ j.1 ≤
          ρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a))) := by
        linarith only [hrat.1, hsc1]
      calc
        9 / 20 * S 0 * ρ j.1 = S 0 * (9 / 20 * ρ j.1) := by ring
        _ ≤ S 0 * ρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a))) :=
          mul_le_mul_of_nonneg_left hlower hS0.le
    · have hr : 0 ≤ S 0 * ρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a))) := by
        exact mul_nonneg hS0.le hsel0.le
      have hmul := mul_le_mul_of_nonneg_right hinv hr
      nlinarith only [hmul, hr]
  have hm : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1),
      ∀ v ∈ C.plane 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a)),
        1 / (2 * gafGraphOmega) * ‖v‖ ≤ ‖gafCircleVector P.toLocalChartAtlas j v‖ := by
    intro a ha v hv
    have ha' : a ∈ ball (0 : ℝ²) (23 / 4) := hsub a ha (mem_closedBall_self (by norm_num))
    have hη := (hsec a ha').1
    have hball := (hsec a ha').2.1
    have h06 := C.circle_retained_coordinate R j (hcloud a ha) rfl hball (by
      rw [hη]
      rw [mem_ball_zero_iff] at ha
      linarith only [ha]) v hv
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith only [h06]
  have hdim : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1),
      Module.finrank ℝ (C.plane 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a))) =
        Module.finrank ℝ ℝ² := by
    intro a ha
    rw [(C.test0.1 _ (hcloud a ha)).1, finrank_euclideanSpace_fin]
    rfl
  have hgraph := fun a (ha : a ∈ ball (0 : ℝ²) (11 / 2 * 1)) =>
    CloudManifold.exists_orthogonalGraph_representation O (gafCircleVector P.toLocalChartAtlas j) ⟨_, hcloud a ha⟩ (hm a ha)
      (R.eps_lt_margin 0).2 (hdim a ha)
  have hMW : ∀ w ∈ markedPatch O.zeroSet (gafCircleVector P.toLocalChartAtlas j)
      (gafCircleMarker P.toLocalChartAtlas j) (ρ j.1) 1, ∃ (y : BlockSpace (fun _ : GlobalBlockIndex
        P.toLocalChartFamily P.zero => ℝ²)) (sw : ℝ²), sw ∈ (univ : Set ℝ²) ∧
      ‖(ρ j.1)⁻¹ • y - Φ sw‖ ≤ eg 0 ∧ gafCircleVector P.toLocalChartAtlas j y = ρ j.1 • sw ∧
      ‖w - y‖ ≤ 25 / 12 * Ξ 0 * S 0 * ρ j.1 := by
    intro w hw
    rw [← hpatch] at hw
    obtain ⟨q, -, hqb, -, hηq, -, -, hu, -, hmw⟩ := C.circlePatch_witness j w hw
    have hηq' : ‖cgpCircleCoord P.toLocalChartFamily j.1 hj q‖ ≤ 8 := by
      have h : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) q‖ < 31 / 5 := hηq
      exact (le_of_lt h).trans (by norm_num)
    exact ⟨cgpGlobalMap P.toLocalChartFamily P.zero q, cgpCoord P.toLocalChartFamily P.zero (.inl j) q,
      mem_univ _, (hΦcl q hqb hηq').1.le, hu, hmw.le⟩
  have hcont : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1),
      ContinuousOn (fun b => C.stageMap 0 (secE b)) (closedBall a (1 / 100)) := fun a ha =>
    (C.stageMap_contMDiff 0).continuous.comp_continuousOn (hsecC.mono (hsub a ha))
  have hsecv : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1), ∀ b ∈ closedBall a (1 / 100),
      gafCircleVector P.toLocalChartAtlas j (cgpGlobalMap P.toLocalChartFamily P.zero (secE b)) =
        ρ j.1 • b ∧
      gafCircleMarker P.toLocalChartAtlas j (cgpGlobalMap P.toLocalChartFamily P.zero (secE b)) =
        ρ j.1 := fun a ha b hb => hblock b (hsub a ha hb)
  have herr : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1), ∀ b ∈ closedBall a (1 / 100),
      ‖C.stageMap 0 (secE b) - cgpGlobalMap P.toLocalChartFamily P.zero (secE b)‖ ≤
        c 0 * ρ (secE b) := by
    intro a ha b hb
    have h := C.stageMap_error 0 (secE b)
    rw [gafStageQ_zero_starProjection] at h
    exact h.le
  have hρs : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1), ∀ b ∈ closedBall a (1 / 100),
      ρ (secE b) ≤ 5 / 4 * ρ j.1 := fun a ha b hb => (hsec b (hsub a ha hb)).2.2.2.2
  have hplat : ∀ a ∈ ball (0 : ℝ²) (11 / 2 * 1), ∀ b ∈ closedBall a (1 / 100),
      secE b ∈ {p | p ∈ ball j.1 (200 * ρ j.1) ∧
        ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) p‖ < 6} ∧ C.stageMap 0 (secE b) ∈ O.zeroSet := by
    intro a ha b hb
    obtain ⟨hη, hball, -⟩ := hsec b (hsub a ha hb)
    have h6 : ‖cgpCoord P.toLocalChartFamily P.zero (.inl j) (secE b)‖ < 6 := by
      rw [hη]
      exact hsub6 a ha b hb
    exact ⟨⟨hball, h6⟩, (C.plat hO (p := secE b) ⟨j, hball, h6⟩).2.2⟩
  rw [hpatch]
  exact one_sheet O.zeroSet (gafCircleVector P.toLocalChartAtlas j)
    (norm_blockVectorCLM_le _) (gafCircleMarker P.toLocalChartAtlas j) (norm_blockMarkerCLM_le _)
    hρj hΩ hS0 heos.le hΞ0.le hεos.le Φ convex_univ
    (fun b _ => (hΦs.differentiable (by simp)) b)
    (fun b _ => (hΦbd b).1.trans tcpGraphConst_le_gafGraphOmega)
    (fun a => cgpGlobalMap P.toLocalChartFamily P.zero (secE a))
    (fun a => S 0 * ρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a))))
    (fun a => 3 * (Ξ 0)⁻¹ * (S 0 * ρ (C.sel 0 (cgpGlobalMap P.toLocalChartFamily P.zero (secE a)))))
    hxC hgraph hMW (C.stageMap 0) (cgpGlobalMap P.toLocalChartFamily P.zero) secE ρ _ hc0.le
    (by linarith only [hc1]) (by linarith only [hc1]) hcont hsecv herr hρs hplat

end StageChain

end DifferentialGeometry.Geometry.Collapse
