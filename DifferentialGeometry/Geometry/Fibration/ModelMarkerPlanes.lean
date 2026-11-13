module

public import DifferentialGeometry.Geometry.Fibration.FirstGraphModel
public import DifferentialGeometry.Geometry.Fibration.SlimGraphModel
public import DifferentialGeometry.Geometry.Fibration.StageOneCutoff
public import DifferentialGeometry.Analysis.Calculus.OrthogonalBlockDerivatives

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Calculus DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section Generic

variable {κ : Type*} [Fintype κ] {V : κ → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fintype κ] in
theorem blockMarkerCLM_fderiv_eq_zero [Finite κ] {Φ : E → BlockSpace V} {a : E} (t : κ) {c : ℝ}
    (hΦ : DifferentiableAt ℝ Φ a) (hloc : (fun y => (Φ y t).snd) =ᶠ[𝓝 a] fun _ => c) (h : E) :
    blockMarkerCLM t (fderiv ℝ Φ a h) = 0 := by
  have := Fintype.ofFinite κ
  have h1 : HasFDerivAt (fun y => blockMarkerCLM (V := V) t (Φ y))
      ((blockMarkerCLM (V := V) t).comp (fderiv ℝ Φ a)) a :=
    (blockMarkerCLM (V := V) t).hasFDerivAt.comp a hΦ.hasFDerivAt
  have h2 : HasFDerivAt (fun y => blockMarkerCLM (V := V) t (Φ y)) (0 : E →L[ℝ] ℝ) a :=
    (hasFDerivAt_const c a).congr_of_eventuallyEq hloc
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : E →L[ℝ] ℝ => L h) h3
  simpa using h4

omit [Fintype κ] in
theorem range_fderiv_le_ker_blockMarkerCLM [Finite κ] {Φ : E → BlockSpace V} {a : E} (t : κ)
    {c : ℝ} (hΦ : DifferentiableAt ℝ Φ a) (hloc : (fun y => (Φ y t).snd) =ᶠ[𝓝 a] fun _ => c) :
    LinearMap.range (fderiv ℝ Φ a : E →ₗ[ℝ] BlockSpace V) ≤
      LinearMap.ker ((blockMarkerCLM (V := V) t : BlockSpace V →L[ℝ] ℝ) :
        BlockSpace V →ₗ[ℝ] ℝ) := by
  rintro _ ⟨h, rfl⟩
  exact blockMarkerCLM_fderiv_eq_zero t hΦ hloc h

omit [Fintype κ] [∀ i, InnerProductSpace ℝ (V i)] [NormedSpace ℝ E] in
theorem scaledCutoffBlock_snd_eventually {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : F → ℝ} {r s : ℝ} (hφ : ∀ z, ‖z‖ ≤ r → φ z = 1) {u : E → F} {a : E}
    (hu : ContinuousAt u a) (ha : ‖s⁻¹ • u a‖ < r) :
    (fun y => (scaledCutoffBlock s φ (u y)).snd) =ᶠ[𝓝 a] fun _ => s := by
  have hcont : ContinuousAt (fun y => ‖s⁻¹ • u y‖) a :=
    (continuous_norm.continuousAt).comp ((continuous_const_smul s⁻¹).continuousAt.comp hu)
  filter_upwards [hcont.eventually (gt_mem_nhds ha)] with y hy
  change s * φ (s⁻¹ • u y) = s
  rw [hφ _ hy.le, mul_one]

end Generic

section Models

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

theorem tcpModelGraph_marker_fderiv
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (i : X)
    (S : Finset (GlobalBlockIndex L Z)) (Se : Finset L.edge.finite_centres.toFinset)
    (Ac : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ²) (cc : GlobalBlockIndex L Z → ℝ²) (A1 : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ)
    (c1 : GlobalBlockIndex L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (j : L.circle.finite_centres.toFinset)
    (a : ℝ²)
    (hplat : (.inl j : GlobalBlockIndex L Z) ∈ S → j.1 ≠ i →
      ‖(ρ j.1 / ρ i)⁻¹ • (Ac (.inl j) a + cc (.inl j))‖ < 8) (h : ℝ²) :
    blockMarkerCLM (.inl j : GlobalBlockIndex L Z) (fderiv ℝ (tcpModelGraph L Z i S Se Ac cc A1 c1 Bτ cτ) a h)
      = 0 := by
  classical
  have hΦ : DifferentiableAt ℝ (tcpModelGraph L Z i S Se Ac cc A1 c1 Bτ cτ) a :=
    ((contDiff_tcpModelGraph L Z i S Se Ac cc A1 c1 Bτ cτ).differentiable (by simp)) a
  have hval : ∀ y, tcpModelGraph L Z i S Se Ac cc A1 c1 Bτ cτ y (.inl j) =
      tcpModelComponent L Z i S Se Ac cc A1 c1 Bτ cτ (.inl j) y := fun _ => rfl
  by_cases hji : j.1 = i
  · refine blockMarkerCLM_fderiv_eq_zero (c := 1) _ hΦ (Eventually.of_forall fun y => ?_) h
    dsimp only
    rw [hval]
    simp only [tcpModelComponent, hji, ite_true]
    rfl
  · by_cases hS : (.inl j : GlobalBlockIndex L Z) ∈ S
    · refine blockMarkerCLM_fderiv_eq_zero (c := ρ j.1 / ρ i) _ hΦ ?_ h
      have hev := scaledCutoffBlock_snd_eventually (s := ρ j.1 / ρ i) (r := 8)
        (φ := (circleCutoffBump : ℝ² → ℝ))
        (fun z hz => circleCutoffBump.one_of_mem_closedBall (by
          rw [mem_closedBall, dist_zero_right]; exact hz))
        (u := fun y => Ac (.inl j) y + cc (.inl j))
        ((Ac (.inl j)).continuous.add continuous_const).continuousAt (hplat hS hji)
      filter_upwards [hev] with y hy
      rw [hval]
      simp only [tcpModelComponent, hji, hS, ite_true, ite_false]
      exact hy
    · refine blockMarkerCLM_fderiv_eq_zero (c := 0) _ hΦ (Eventually.of_forall fun y => ?_) h
      dsimp only
      rw [hval]
      simp only [tcpModelComponent, hji, hS, ite_false]
      rfl

theorem tcpModelGraph_scale_fderiv
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (i : X)
    (S : Finset (GlobalBlockIndex L Z)) (Se : Finset L.edge.finite_centres.toFinset)
    (Ac : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ²) (cc : GlobalBlockIndex L Z → ℝ²) (A1 : GlobalBlockIndex L Z → ℝ² →L[ℝ] ℝ)
    (c1 : GlobalBlockIndex L Z → ℝ) (Bτ : ℝ² →L[ℝ] ℝ) (cτ : ℝ) (a h : ℝ²) :
    fderiv ℝ (tcpModelGraph L Z i S Se Ac cc A1 c1 Bτ cτ) a h (cgpScaleTag L Z) = 0 := by
  have hd : ∀ t, Differentiable ℝ (tcpModelComponent L Z i S Se Ac cc A1 c1 Bτ cτ t) := fun t =>
    (contDiff_tcpModelComponent L Z i S Se Ac cc A1 c1 Bτ cτ t).differentiable (by simp)
  rw [tcpModelGraph, DifferentialGeometry.Analysis.fderiv_orthogonalBlocks_apply hd a h (cgpScaleTag L Z)]
  change fderiv ℝ (fun _ : ℝ² => (WithLp.toLp 2 (0, 1) : WithLp 2 (ℝ² × ℝ))) a h = 0
  rw [fderiv_const_apply]
  rfl

theorem sgpFullGraph_slim_marker_fderiv_eq_zero
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 0 < Δ)
    (i : L.slim.finite_centres.toFinset) (sgn c zsgn zc : X → ℝ)
    (j : L.slim.finite_centres.toFinset) (a : ℝ)
    (hplat : j ≠ i → j.1 ∈ sgpSlimList L.slim i.1 →
      |(ρ j.1 / ρ i.1)⁻¹ * (sgn j.1 * a + c j.1)| < 8 * (10 ^ 5 * Δ)) (h : ℝ) :
    blockMarkerCLM (.inr (.inl j) : GlobalBlockIndex L Z) (fderiv ℝ (sgpFullGraph L Z i sgn c zsgn zc) a h)
      = 0 := by
  classical
  have hΦ : DifferentiableAt ℝ (sgpFullGraph L Z i sgn c zsgn zc) a :=
    ((contDiff_sgpFullGraph L Z i sgn c zsgn zc).differentiable (by simp)) a
  have hval : ∀ y, sgpFullGraph L Z i sgn c zsgn zc y (.inr (.inl j)) =
      sgpSlimModelBlock L i sgn c j y := fun _ => rfl
  by_cases hji : j = i
  · refine blockMarkerCLM_fderiv_eq_zero (c := 1) _ hΦ (Eventually.of_forall fun y => ?_) h
    dsimp only
    rw [hval]
    simp only [sgpSlimModelBlock, hji, ite_true]
    rfl
  · by_cases hS : j.1 ∈ sgpSlimList L.slim i.1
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
      simp only [sgpSlimModelBlock, hji, hS, ite_true, ite_false]
      exact hy
    · refine blockMarkerCLM_fderiv_eq_zero (c := 0) _ hΦ (Eventually.of_forall fun y => ?_) h
      dsimp only
      rw [hval]
      simp only [sgpSlimModelBlock, hji, hS, ite_false]
      rfl

theorem egpModelGraph_marker_fderiv
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (hΔ : 0 < Δ) (i : X)
    (sgn c : GlobalBlockIndex L Z → ℝ) (j : L.edge.finite_centres.toFinset) (a : ℝ)
    (hplat : j.1 ≠ i → j.1 ∈ egpEdgeList L i →
      |(ρ j.1 / ρ i)⁻¹ * (sgn (.inr (.inr (.inl j))) * a + c (.inr (.inr (.inl j))))| < 8 * Δ)
    (h : ℝ) :
    blockMarkerCLM (.inr (.inr (.inl j)) : GlobalBlockIndex L Z) (fderiv ℝ (egpModelGraph L Z i sgn c) a h)
      = 0 := by
  classical
  have hΦ : DifferentiableAt ℝ (egpModelGraph L Z i sgn c) a :=
    ((contDiff_egpModelGraph L Z i sgn c).differentiable (by simp)) a
  have hval : ∀ y, egpModelGraph L Z i sgn c y (.inr (.inr (.inl j))) =
      egpModelComponent L Z i sgn c (.inr (.inr (.inl j))) y := fun _ => rfl
  by_cases hji : j.1 = i
  · refine blockMarkerCLM_fderiv_eq_zero (c := 1) _ hΦ (Eventually.of_forall fun y => ?_) h
    dsimp only
    rw [hval]
    simp only [egpModelComponent, hji, ite_true]
    rfl
  · by_cases hS : j.1 ∈ egpEdgeList L i
    · refine blockMarkerCLM_fderiv_eq_zero (c := ρ j.1 / ρ i) _ hΦ ?_ h
      have hev := scaledCutoffBlock_snd_eventually (s := ρ j.1 / ρ i) (r := 8 * Δ)
        (φ := scaledEdgeCoordinateProfile Δ)
        (fun z hz => by
          rw [Real.norm_eq_abs] at hz
          have hz' : |z / Δ| ≤ 8 := by
            rw [abs_div, abs_of_pos hΔ, div_le_iff₀ hΔ]
            exact hz
          exact intervalPlateauProfile_one (by norm_num) (by norm_num)
            ⟨by linarith [neg_abs_le (z / Δ)], by linarith [le_abs_self (z / Δ)]⟩)
        (u := fun y => sgn (.inr (.inr (.inl j))) * y + c (.inr (.inr (.inl j))))
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt
        (by rw [smul_eq_mul, Real.norm_eq_abs]; exact hplat hji hS)
      filter_upwards [hev] with y hy
      rw [hval]
      simp only [egpModelComponent, hji, hS, ite_true, ite_false]
      exact hy
    · refine blockMarkerCLM_fderiv_eq_zero (c := 0) _ hΦ (Eventually.of_forall fun y => ?_) h
      dsimp only
      rw [hval]
      simp only [egpModelComponent, hji, hS, ite_false]
      rfl

end Models

end DifferentialGeometry.Geometry.Collapse
