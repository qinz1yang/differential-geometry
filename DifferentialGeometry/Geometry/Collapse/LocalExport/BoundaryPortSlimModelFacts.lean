module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortSlimGraphModel
public import DifferentialGeometry.Geometry.Collapse.BoundarySlimOrZeroTags
public import DifferentialGeometry.Geometry.Fibration.StagePlaneFullMarker

@[expose] public section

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

attribute [local instance] nezero_finrank_euclideanThree_LC87

section Generic

variable {κ : Type*} {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_block_eq_zero_of_block_zero [Finite κ] (Φ : E → BlockSpace V) (t : κ)
    (h0 : ∀ u, Φ u t = 0) (a h : E) : fderiv ℝ Φ a h t = 0 := by
  have := Fintype.ofFinite κ
  by_cases hd : DifferentiableAt ℝ Φ a
  · have h1 : HasFDerivAt (fun u => blockProjCLM (V := V) t (Φ u))
        ((blockProjCLM (V := V) t).comp (fderiv ℝ Φ a)) a :=
      (blockProjCLM (V := V) t).hasFDerivAt.comp a hd.hasFDerivAt
    have hfun : (fun u => blockProjCLM (V := V) t (Φ u)) = fun _ => 0 := funext h0
    rw [hfun] at h1
    have h3 := h1.unique (hasFDerivAt_const 0 a)
    have h4 := congrArg (fun L : E →L[ℝ] WithLp 2 (V t × ℝ) => L h) h3
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      zero_apply] at h4
    rw [blockProjCLM_apply] at h4
    exact h4
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

end Generic

section Model

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ vs : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

variable (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs U₁ U₂ Ue₁ Ue₂)
  (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂)

open Classical in
theorem sgpFullGraph_blockRestrict (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (u : ℝ) :
    blockRestrict (slimOrZeroTags L Z) (fullGraph L Z i sgn c zsgn zc u) =
      fullGraph L Z i sgn c zsgn zc u := by
  refine PiLp.ext fun t => ?_
  rw [blockRestrict_apply]
  split_ifs with ht
  · rfl
  · rw [full_graph_apply]
    rcases t with j | j | j | j | j
    · rfl
    · exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
    · rfl
    · exact (ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim
    · rfl

theorem sgpFullGraph_marker_fderiv (hΔ : 0 < Δ) (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (j : L.slim.finite_centres.toFinset) (a : ℝ)
    (hplat : j ≠ i → j.1 ∈ slimList L.slim i.1 →
      |(ρ j.1 / ρ i.1)⁻¹ * (sgn j.1 * a + c j.1)| < 8 * (10 ^ 5 * Δ)) (h : ℝ) :
    blockMarkerCLM (.inr (.inl j) : BlockTag L Z)
      (fderiv ℝ (fullGraph L Z i sgn c zsgn zc) a h) = 0 := by
  classical
  have hΦ : DifferentiableAt ℝ (fullGraph L Z i sgn c zsgn zc) a :=
    ((cont_diff_slim_full_graph L Z i sgn c zsgn zc).differentiable (by simp)) a
  have hval : ∀ y, fullGraph L Z i sgn c zsgn zc y (.inr (.inl j)) =
      slimModelBlock L i sgn c j y := fun _ => rfl
  by_cases hji : j = i
  · refine blockMarkerCLM_fderiv_eq_zero (c := 1) _ hΦ (Eventually.of_forall fun y => ?_) h
    dsimp only
    rw [hval]
    simp only [slimModelBlock, hji, ite_true]
    rfl
  · by_cases hS : j.1 ∈ slimList L.slim i.1
    · refine blockMarkerCLM_fderiv_eq_zero (c := ρ j.1 / ρ i.1) _ hΦ ?_ h
      have hℓ : (0 : ℝ) < 10 ^ 5 * Δ := by positivity
      have hev := scaledCutoffBlock_snd_eventually (s := ρ j.1 / ρ i.1)
        (r := 8 * (10 ^ 5 * Δ)) (φ := sgpProfile (10 ^ 5 * Δ))
        (fun z hz => sgpProfile_eq_one hℓ (by rwa [Real.norm_eq_abs] at hz))
        (u := fun y => sgn j.1 * y + c j.1)
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt
        (by rw [smul_eq_mul, Real.norm_eq_abs]; exact hplat hji hS)
      filter_upwards [hev] with y hy
      rw [hval]
      simp only [slimModelBlock, hji, hS, ite_true, ite_false]
      exact hy
    · refine blockMarkerCLM_fderiv_eq_zero (c := 0) _ hΦ (Eventually.of_forall fun y => ?_) h
      dsimp only
      rw [hval]
      simp only [slimModelBlock, hji, hS, ite_false]
      rfl

theorem sgpFullGraph_slim_block_eq_zero (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (j : L.slim.finite_centres.toFinset)
    (hj : ρ j.1 ≤ 99 / 100 * ρ i.1) (u : ℝ) :
    fullGraph L Z i sgn c zsgn zc u (.inr (.inl j)) = 0 := by
  classical
  have hri := hρ i.1
  have hji : j ≠ i := by
    rintro rfl
    linarith [hρ j.1]
  have hS : j.1 ∉ slimList L.slim i.1 := by
    intro hS
    have h1 := (slim_list_bounds L hΔ hΛ hLΛ hS).2.1
    have h2 := (lt_div_iff₀ hri).mp h1
    linarith
  change slimModelBlock L i sgn c j u = 0
  unfold slimModelBlock
  rw [ite_eq_right hji, ite_eq_right hS]

theorem sgpFullGraph_circle_block (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (j : L.circle.finite_centres.toFinset) (u : ℝ) :
    fullGraph L Z i sgn c zsgn zc u (.inl j) = 0 :=
  rfl

theorem sgpFullGraph_edge_block (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (j : L.edgeB.finite_centres.toFinset) (u : ℝ) :
    fullGraph L Z i sgn c zsgn zc u (.inr (.inr (.inl j))) = 0 :=
  rfl

theorem sgpFullGraph_zero_block_of_not_meets (i : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) (k : Z.finite_centres.toFinset)
    (habs : ¬ zeroMeets Z (Δ := Δ) (ρ := ρ) i.1 k.1 ((Set.Finite.mem_toFinset _).mp k.2))
    (u : ℝ) : fullGraph L Z i sgn c zsgn zc u (.inr (.inr (.inr (.inl k)))) = 0 := by
  classical
  change slimZeroModelBlock L Z i zsgn zc k u = 0
  unfold slimZeroModelBlock
  rw [ite_eq_right habs]

theorem cgpGlobalMap_slim_block (i : L.slim.finite_centres.toFinset) (q : X) :
    globalBlockMap L Z q (.inr (.inl i)) =
      WithLp.toLp 2 ((ρ i.1 * L.slim.cutoff i.1 q) •
        planeAxis ((L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord q),
        ρ i.1 * L.slim.cutoff i.1 q) :=
  rfl

theorem own_coordinate (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ) :
    ∃ Pc : BlockSpace (fun _ : BlockTag L Z => ℝ²) →L[ℝ] ℝ, (∀ z, ‖Pc z‖ ≤ ‖z‖) ∧
      (∀ u, Pc (fullGraph L Z i sgn c zsgn zc u) = u) ∧
      ∀ q, L.slim.cutoff i.1 q = 1 →
        Pc ((ρ i.1)⁻¹ • blockProjection L Z (slimOrZeroTags L Z) q) =
          (L.slim.centre i.1 ((Set.Finite.mem_toFinset _).mp i.2)).coord q := by
  let f : BlockSpace (fun _ : BlockTag L Z => ℝ²) →ₗ[ℝ] ℝ :=
    { toFun := fun z => (z (.inr (.inl i))).fst 0
      map_add' := fun z w => by simp
      map_smul' := fun a z => by simp }
  have hf : ∀ z, ‖f z‖ ≤ 1 * ‖z‖ := by
    intro z
    rw [one_mul]
    calc ‖f z‖ = ‖(z (.inr (.inl i))).fst 0‖ := rfl
      _ ≤ ‖(z (.inr (.inl i))).fst‖ := PiLp.norm_apply_le _ 0
      _ ≤ ‖z (.inr (.inl i))‖ := WithLp.norm_fst_le _ _
      _ ≤ ‖z‖ := PiLp.norm_apply_le _ _
  refine ⟨f.mkContinuous 1 hf, fun z => ?_, fun u => ?_, fun q hq => ?_⟩
  · rw [LinearMap.mkContinuous_apply]
    simpa using hf z
  · rw [LinearMap.mkContinuous_apply]
    change (fullGraph L Z i sgn c zsgn zc u (.inr (.inl i))).fst 0 = u
    rw [full_graph_own]
    simp [planeAxis_apply]
  · rw [LinearMap.mkContinuous_apply]
    have hi := (Set.Finite.mem_toFinset _).mp i.2
    have h1 : blockProjection L Z (slimOrZeroTags L Z) q (.inr (.inl i)) =
        globalBlockMap L Z q (.inr (.inl i)) :=
      blockProjection_apply_of_mem L Z (slimTag_mem_slimOrZeroTags L Z i) q
    change (((ρ i.1)⁻¹ • blockProjection L Z (slimOrZeroTags L Z) q) (.inr (.inl i))).fst 0 = _
    rw [PiLp.smul_apply, h1, cgpGlobalMap_slim_block, hq, mul_one]
    have hc : (ρ i.1)⁻¹ * (ρ i.1 * (L.slim.centre i.1 hi).coord q) =
        (L.slim.centre i.1 hi).coord q := by
      rw [← mul_assoc, inv_mul_cancel₀ (hρ i.1).ne', one_mul]
    simpa [planeAxis_apply] using hc

theorem sgpFullGraph_marker_fderiv_of_close (hΔ : 0 < Δ) (i a : L.slim.finite_centres.toFinset)
    (sgn c zsgn zc : X → ℝ) {y : BlockSpace (fun _ : BlockTag L Z => ℝ²)} {u η eg : ℝ}
    (heg0 : 0 ≤ eg) (heg : eg < 1 / 100) (hs : 99 / 100 ≤ ρ i.1 / ρ a.1)
    (hη : |η| ≤ 351 / 49 * (10 ^ 5 * Δ)) (hℓ : 1 ≤ 10 ^ 5 * Δ)
    (hTG : ‖(ρ a.1)⁻¹ • y - fullGraph L Z a sgn c zsgn zc u‖ < eg)
    (hy : y (.inr (.inl i)) = WithLp.toLp 2 ((ρ i.1 * 1) • planeAxis η, ρ i.1 * 1)) (v : ℝ) :
    ((fderiv ℝ (fullGraph L Z a sgn c zsgn zc) u v) (.inr (.inl i))).snd = 0 := by
  classical
  have hnum := plateau_numbers hℓ (s := ρ i.1 / ρ a.1) hs heg0 heg
  have hplat : i ≠ a → i.1 ∈ slimList L.slim a.1 →
      |(ρ i.1 / ρ a.1)⁻¹ * (sgn i.1 * u + c i.1)| < 8 * (10 ^ 5 * Δ) := by
    intro hia hlist
    have hmt : fullGraph L Z a sgn c zsgn zc u (.inr (.inl i)) =
        sgpBlockEmbed (sgpModelBlock (10 ^ 5 * Δ) (ρ i.1 / ρ a.1) (sgn i.1 * u + c i.1)) := by
      change slimModelBlock L a sgn c i u = _
      simp only [slimModelBlock, hia, hlist, ite_true, ite_false]
    have hcl := embed_block_close _ hTG hy hmt
    have harg := scaledCutoffBlock_arg_lt_of_close (div_pos (hρ i.1) (hρ a.1)) hnum.1
      (by rw [Real.norm_eq_abs]; exact hη) hcl hnum.2
    rw [smul_eq_mul, Real.norm_eq_abs] at harg
    exact harg
  exact sgpFullGraph_marker_fderiv L Z hΔ a sgn c zsgn zc i u hplat v

theorem sgpSlimModelBlock_eq_zero_of_small (hΔ : 0 < Δ) (hΛ : 0 ≤ Λ)
    (hLΛ : 1000000 * Δ * Λ < 1 / 100000) (i : L.slim.finite_centres.toFinset) (sgn c : X → ℝ)
    (j : L.slim.finite_centres.toFinset) (hj : ρ j.1 ≤ 99 / 100 * ρ i.1) (u : ℝ) :
    slimModelBlock L i sgn c j u = 0 := by
  classical
  have hri := hρ i.1
  have hji : j ≠ i := by
    rintro rfl
    linarith [hρ j.1]
  have hS : j.1 ∉ slimList L.slim i.1 := by
    intro hS
    have h1 := (slim_list_bounds L hΔ hΛ hLΛ hS).2.1
    have h2 := (lt_div_iff₀ hri).mp h1
    linarith
  unfold slimModelBlock
  rw [ite_eq_right hji, ite_eq_right hS]

end Model

section Zero

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricNBF_BPSm
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNBF_BPSm
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCBF_BPSm
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem rho_le_zero_radius_ratio_of_cutoff_tsupport
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (hT : 0 < T) (he : e < 1 / 40) {c : X} (hc : c ∈ P.zero.centres) {p : X}
    (hp : p ∈ tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
      ((P.zero.zero c hc).radial y))) :
    ρ p ≤ 20 * (P.zero.zero c hc).radius / T := by
  have hband := zero_cutoff_tsupport_subset_annulus P.zero he hc hp
  have hr := (P.zero.zero c hc).radius_pos
  have hcp : dist c p ≤ 10 * (P.zero.zero c hc).radius := by linarith [hband.2]
  have hratio := P.zero_local_comparison c hc p hcp
  have hρp := hρ p
  rw [le_div_iff₀ hρp] at hratio
  rw [le_div_iff₀ hT]
  linarith

theorem zero_block_eq_zero_of_twenty_radius_lt
    (P : LocalChartFamilyWithZeroCurvatureAndEdgeSectionsOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      ζ Λz U₁ U₂ Ue₁ Ue₂) (hT : 0 < T) (he : e < 1 / 40) (i : P.zero.finite_centres.toFinset)
    {p : X} (hρp : 20 * (P.zero.zero i.1 ((Set.Finite.mem_toFinset _).mp i.2)).radius / T < ρ p) :
    globalBlockMap P.toLocalChartFamilyWithEdgeFamilyOn P.zero p (.inr (.inr (.inr (.inl i)))) = 0 := by
  have hi := (Set.Finite.mem_toFinset _).mp i.2
  have hcut :
      Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero i.1 hi).radial p) = 0 := by
    by_contra h
    have hmem : p ∈ tsupport (fun y => Calculus.annularCutoff Calculus.cutoffProfile
        ((P.zero.zero i.1 hi).radial y)) := subset_tsupport _ h
    have := rho_le_zero_radius_ratio_of_cutoff_tsupport P hT he hi hmem
    linarith
  change WithLp.toLp 2 ((blockRadius P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inr (.inr (.inr (.inl i)))) p *
      Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero i.1 hi).radial p)) •
      blockCoord P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inr (.inr (.inr (.inl i)))) p,
    blockRadius P.toLocalChartFamilyWithEdgeFamilyOn P.zero (.inr (.inr (.inr (.inl i)))) p *
      Calculus.annularCutoff Calculus.cutoffProfile ((P.zero.zero i.1 hi).radial p)) = 0
  rw [hcut, mul_zero, zero_smul]
  rfl

end Zero

end DifferentialGeometry.Geometry.Collapse
