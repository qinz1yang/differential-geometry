module

public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdpBlocks
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Geometry.Collapse.Fibration.ZeroDomainIsotopyProfiles
public import DifferentialGeometry.Topology.Ehresmann.SublevelTransportLevel

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}

omit [CompactSpace X] in
theorem zsp_radial_facts (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (k : Z.finite_centres.toFinset) :
    Continuous (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ∧
    (∀ x, |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x -
      ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
        dist x (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center| < e) ∧
    (∃ O' : Set X, IsOpen O' ∧
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
      ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial O') ∧
    (∀ x, (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∈ Icc (1 / 5 : ℝ) 2 →
      1 - εr ≤ Real.sqrt ((scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹
        ^ 2) (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2)
          g).inner x
        (gradFun (scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2)
          (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2) g)
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x)
        (gradFun (scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2)
          (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2) g)
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x))) ∧
    (∀ x, (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x ∈ Icc (3 / 10 : ℝ) (4 / 5) →
      Calculus.annularCutoff Calculus.cutoffProfile
        ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial x) = 1) := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨hlip, -, hclose, -, -, -, -, hgrad, -, hsub10, ⟨O', hO'o, hO'sub, hO'sm, -⟩, -, -, -, -,
    -, hone, -⟩ := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial_spec
  refine ⟨@LipschitzWith.continuous X ℝ (mX.rescale
      ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹
        (inv_pos.mpr hR)).toPseudoEMetricSpace
      _ _ _ hlip, fun x => ?_, ⟨O', hO'o, hO'sub, hO'sm⟩, fun x hx => (hgrad x (hsub10 hx)).1, hone⟩
  have h1 := hclose x
  rw [@Metric.infDist_singleton X (mX.rescale ((Z.zero k.1
    ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ (inv_pos.mpr hR)).toPseudoMetricSpace] at h1
  exact h1

def zeroBlockRadialFunctional (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²) →L[ℝ] ℝ :=
  ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ •
    ((EuclideanSpace.proj (0 : Fin 2)).comp
        (blockVectorCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inr (.inr (.inl k))))) -
      (2 / 5 : ℝ) • blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inr (.inr (.inl k)))))

theorem zeroBlockRadialFunctional_apply
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :
    zeroBlockRadialFunctional L Z k y = ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
      (((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 -
        2 / 5 * (y (.inr (.inr (.inr (.inl k))))).snd) := by
  simp [zeroBlockRadialFunctional, blockVectorCLM_apply, blockMarkerCLM_apply]

theorem abs_zeroBlockRadialFunctional_le
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) :
    |zeroBlockRadialFunctional L Z k y| ≤ 7 / 5 * ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
      ‖y (.inr (.inr (.inr (.inl k))))‖ ∧
    |zeroBlockRadialFunctional L Z k y| ≤ 7 / 5 * ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
      ‖y‖ := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨h1, h2⟩ := EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm (y (.inr (.inr (.inr (.inl k)))))
  have hk : ‖y (.inr (.inr (.inr (.inl k))))‖ ≤ ‖y‖ := PiLp.norm_apply_le y _
  have hmain : |zeroBlockRadialFunctional L Z k y| ≤
      7 / 5 * ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
        ‖y (.inr (.inr (.inr (.inl k))))‖ := by
    rw [zeroBlockRadialFunctional_apply, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    have h3 : |((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 -
        2 / 5 * (y (.inr (.inr (.inr (.inl k))))).snd| ≤
        7 / 5 * ‖y (.inr (.inr (.inr (.inl k))))‖ := by
      calc _ ≤ |((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0| +
            |2 / 5 * (y (.inr (.inr (.inr (.inl k))))).snd| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]; linarith
    have := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hR).le
    linarith
  refine ⟨hmain, hmain.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hk (by positivity)

theorem zeroBlockRadialFunctional_globalMap
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    {p : X} (hp : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Icc (3 / 10 : ℝ) (4 / 5)) :
    zeroBlockRadialFunctional L Z k (cgpGlobalMap L Z p) + 2 / 5 =
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hone, -⟩ :=
    (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial_spec
  obtain ⟨h1, h2⟩ := cgpGlobalMap_zeroBlock L Z k p
  rw [zeroBlockRadialFunctional_apply, h1, h2, hone p hp]
  field_simp
  ring

theorem zsp_q_close
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) {δ₀ : ℝ}
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {p : X} (hp : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Icc (3 / 10 : ℝ) (4 / 5)) :
    |zeroBlockRadialFunctional L Z k (f p) + 2 / 5 - (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p|
      < 7 / 5 * δ₀ := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  rw [← zeroBlockRadialFunctional_globalMap L Z k hp, add_sub_add_right_eq_sub, ← map_sub]
  have h1 := (abs_zeroBlockRadialFunctional_le L Z k (f p - cgpGlobalMap L Z p)).1
  have h2 : ‖(f p - cgpGlobalMap L Z p) (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius := hZE p
  have h3 : 7 / 5 * ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
      ‖(f p - cgpGlobalMap L Z p) (.inr (.inr (.inr (.inl k))))‖ < 7 / 5 * δ₀ := by
    have := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) <
      7 / 5 * ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹)
    calc _ < _ := this
      _ = 7 / 5 * δ₀ := by field_simp
  linarith

theorem zsp_q_deriv
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ (cgpGlobalMap L Z))
    {Hd : ℝ} (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p), ‖mvfderiv 𝓘(ℝ, E3) f p W -
      mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p W‖ ≤ Hd * Real.sqrt (g.inner p W W))
    {p : X} (hp : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Ioo (3 / 10 : ℝ) (4 / 5)) (W : TangentSpace 𝓘(ℝ, E3) p) :
    |mvfderiv 𝓘(ℝ, E3) (fun z => zeroBlockRadialFunctional L Z k (f z)) p W -
        mvfderiv 𝓘(ℝ, E3) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p W| ≤
      7 / 5 * Hd * Real.sqrt (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2 *
        g.inner p W W) := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨hηc, -, ⟨O', hO'o, hO'sub, hO'sm⟩, -, -⟩ := zsp_radial_facts Z k
  have hpO : p ∈ O' := hO'sub ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p :=
    (hO'sm.contMDiffAt (hO'o.mem_nhds hpO)).mdifferentiableAt (by simp)
  have h1 := mvfderiv_clm_comp (zeroBlockRadialFunctional L Z k) ((hf p).mdifferentiableAt
    (by simp)) W
  have h2 := mvfderiv_clm_comp (zeroBlockRadialFunctional L Z k) ((hF p).mdifferentiableAt
    (by simp)) W
  have hopen : IsOpen {z | 3 / 10 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∧
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 4 / 5} :=
    (isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const)
  have hev : (fun z => zeroBlockRadialFunctional L Z k (cgpGlobalMap L Z z)) =ᶠ[𝓝 p]
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial - fun _ => 2 / 5 := by
    filter_upwards [hopen.mem_nhds hp] with z hz
    have := zeroBlockRadialFunctional_globalMap L Z k (p := z) ⟨hz.1.le, hz.2.le⟩
    simp only [Pi.sub_apply]
    linarith
  have hη : mvfderiv 𝓘(ℝ, E3) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p W =
      zeroBlockRadialFunctional L Z k (mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p W) := by
    rw [← h2, ContinuousLinearMap.ext fun v => DifferentialGeometry.Analysis.mvfderiv_congr hev v, mvfderiv_sub hηd mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
  rw [h1, hη, ← map_sub]
  have h3 := (abs_zeroBlockRadialFunctional_le L Z k (mvfderiv 𝓘(ℝ, E3) f p W -
    mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p W)).2
  have h4 := mul_le_mul_of_nonneg_left (hder p W) (by positivity : (0 : ℝ) ≤
    7 / 5 * ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹)
  rw [DifferentialGeometry.Analysis.Real.sqrt_inv_sq_mul hR]
  calc _ ≤ _ := h3
    _ ≤ _ := h4
    _ = _ := by ring

theorem zsp_level_transversal
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ (cgpGlobalMap L Z))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {p : X}
    (hlev : zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) +
      τ * (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) *
        (zeroBlockRadialFunctional L Z k (f p) + 2 / 5 -
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p)) = 2 / 5) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z =>
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        τ * (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) p) := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨hηc, -, ⟨O', hO'o, hO'sub, hO'sm⟩, hgrad, -⟩ := zsp_radial_facts Z k
  have hloc : |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p - 2 / 5| < 1 / 500 :=
    zsp_level_location hτ (fun h1 h2 => by
      have := zsp_q_close L Z k f hZE (p := p) ⟨by linarith, by linarith⟩
      linarith) hlev
  obtain ⟨hl1, hl2⟩ := abs_lt.mp hloc
  have hpO : p ∈ O' := hO'sub ⟨by linarith, by linarith⟩
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p :=
    (hO'sm.contMDiffAt (hO'o.mem_nhds hpO)).mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => zeroBlockRadialFunctional L Z k (f z)) p :=
    (((zeroBlockRadialFunctional L Z k).contDiff.contMDiff.comp hf) p).mdifferentiableAt (by simp)
  have hopen : IsOpen {z | 34 / 100 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∧
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 46 / 100} :=
    (isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const)
  have hev : (fun z =>
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        τ * (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) =ᶠ[𝓝 p]
      (fun z => (1 - τ) * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        (fun z => τ * zeroBlockRadialFunctional L Z k (f z)) + fun _ => τ * (2 / 5) := by
    filter_upwards [hopen.mem_nhds ⟨by linarith, by linarith⟩] with z hz
    rw [zspPsi_eq_self (by linarith [hz.1]) (by linarith [hz.2]),
      zspChi_eq_one hz.1.le hz.2.le]
    simp only [Pi.add_apply]
    ring
  set gR := scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2)
    (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2) g
    with hgR
  set W := gradFun gR (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p with hW
  have hn := hgrad p ⟨by linarith, by linarith⟩
  set n := Real.sqrt (gR.inner p W W) with hn_def
  have hn0 : 0 < n := by linarith
  have hin : gR.inner p W W = n ^ 2 := by
    rw [hn_def, Real.sq_sqrt]
    exact le_of_lt (Real.sqrt_pos.mp hn0)
  have hdη : mvfderiv 𝓘(ℝ, E3) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p W =
      n ^ 2 := by
    rw [← hin]
    exact (inner_gradFun gR _ p W).symm
  have hdq := zsp_q_deriv L Z k f hf hF hder (p := p) ⟨by linarith, by linarith⟩ W
  have hsq : Real.sqrt (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2 *
      g.inner p W W) = n := rfl
  rw [hsq] at hdq
  have hval : mvfderiv 𝓘(ℝ, E3) ((fun z => (1 - τ) *
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        (fun z => τ * zeroBlockRadialFunctional L Z k (f z)) + fun _ => τ * (2 / 5)) p W =
      (1 - τ) * mvfderiv 𝓘(ℝ, E3) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p W +
        τ * mvfderiv 𝓘(ℝ, E3) (fun z => zeroBlockRadialFunctional L Z k (f z)) p W := by
    have hA : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => (1 - τ) *
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) p := hηd.const_smul (1 - τ)
    have hB : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => τ * zeroBlockRadialFunctional L Z k (f z)) p :=
      hqd.const_smul τ
    rw [mvfderiv_add (hA.add hB) mdifferentiableAt_const, mvfderiv_const, add_zero,
      mvfderiv_add hA hB]
    rw [DifferentialGeometry.mvfderiv_const_mul _ (1 - τ) hηd, DifferentialGeometry.mvfderiv_const_mul _ τ hqd]
    rfl
  have hpos : 0 < mvfderiv 𝓘(ℝ, E3) ((fun z => (1 - τ) *
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        (fun z => τ * zeroBlockRadialFunctional L Z k (f z)) + fun _ => τ * (2 / 5)) p W := by
    rw [hval, hdη]
    obtain ⟨hd1, hd2⟩ := abs_le.mp hdq
    have hτ0 := hτ.1
    have hτ1 := hτ.2
    nlinarith
  rw [← ContinuousLinearMap.ext fun v => DifferentialGeometry.Analysis.mvfderiv_congr hev v] at hpos
  refine DifferentialGeometry.Topology.Ehresmann.surjective_of_ne_zero _ fun h0 => ?_
  have h00 : mvfderiv 𝓘(ℝ, E3) (fun z =>
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        τ * (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) p W = 0 := by
    unfold mvfderiv
    rw [h0]
    rfl
  linarith

omit [CompactSpace X] in
theorem contMDiff_zspH0 (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V)
    (k : Z.finite_centres.toFinset) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun z => zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) := by
  obtain ⟨hηc, -, ⟨O', hO'o, hO'sub, hO'sm⟩, -, -⟩ := zsp_radial_facts Z k
  intro p
  by_cases hlo : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p < 3 / 10
  · have hev : (fun z => zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))
        =ᶠ[𝓝 p] fun _ => (3 / 10 : ℝ) := by
      filter_upwards [(isOpen_lt hηc continuous_const).mem_nhds hlo] with z hz
      exact zspPsi_eq_low (le_of_lt hz)
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  by_cases hhi : 1 / 2 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p
  · have hev : (fun z => zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))
        =ᶠ[𝓝 p] fun _ => (1 / 2 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const hηc).mem_nhds hhi] with z hz
      exact zspPsi_eq_high (le_of_lt hz)
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  push Not at hlo hhi
  have hpO : p ∈ O' := hO'sub ⟨by linarith, by linarith⟩
  exact contDiff_zspPsi.contMDiff.contMDiffAt.comp p
    (hO'sm.contMDiffAt (hO'o.mem_nhds hpO))

theorem contMDiff_zspK
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ f) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun z =>
      zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
        (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) := by
  obtain ⟨hηc, -, ⟨O', hO'o, hO'sub, hO'sm⟩, -, -⟩ := zsp_radial_facts Z k
  intro p
  by_cases hlo : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p < 33 / 100
  · have hev : (fun z =>
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) =ᶠ[𝓝 p]
        fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt hηc continuous_const).mem_nhds hlo] with z hz
      rw [zspChi_eq_zero (Or.inl (le_of_lt hz)), zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  by_cases hhi : 47 / 100 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p
  · have hev : (fun z =>
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) =ᶠ[𝓝 p]
        fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const hηc).mem_nhds hhi] with z hz
      rw [zspChi_eq_zero (Or.inr (le_of_lt hz)), zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  push Not at hlo hhi
  have hpO : p ∈ O' := hO'sub ⟨by linarith, by linarith⟩
  have hη := hO'sm.contMDiffAt (hO'o.mem_nhds hpO)
  have hq : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun z => zeroBlockRadialFunctional L Z k (f z)) p :=
    ((zeroBlockRadialFunctional L Z k).contDiff.contMDiff.comp hf) p
  exact (contDiff_zspChi.contMDiff.contMDiffAt.comp p hη).mul
    ((hq.add contMDiffAt_const).sub hη)

def zspDomain (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) : Set X :=
  ball (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
      (35 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∪
    {p | 9 / 10 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
        (f p (.inr (.inr (.inr (.inl k))))).snd ∧
      ((f p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 ≤
        2 / 5 * (f p (.inr (.inr (.inr (.inl k))))).snd}

def zspFace (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) : Set X :=
  {p | 9 / 10 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
      (f p (.inr (.inr (.inr (.inl k))))).snd ∧
    ((f p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
      2 / 5 * (f p (.inr (.inr (.inr (.inl k))))).snd}

private theorem zsp_sublevel_convex_le {x y a t : ℝ}
    (hx : x ≤ a) (hy : y ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    x + t * (y - x) ≤ a := by
  calc
    x + t * (y - x) = (1 - t) * x + t * y := by ring
    _ ≤ (1 - t) * a + t * a := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht1))
      (mul_le_mul_of_nonneg_left hy ht0)
    _ = a := by ring

private theorem zsp_sublevel_convex_lt {x y a t : ℝ}
    (hx : a < x) (hy : a < y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a < x + t * (y - x) := by
  by_cases ht : t = 0
  · simpa only [ht, zero_mul, add_zero] using hx
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
  calc
    a = (1 - t) * a + t * a := by ring
    _ < (1 - t) * x + t * y := add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht1))
      (mul_lt_mul_of_pos_left hy htpos)
    _ = x + t * (y - x) := by ring

theorem zsp_sublevel_eq
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) (he : e < 1 / 40) :
    {z | zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) ≤ 2 / 5} =
      zspDomain L Z k f ∧
    {z | zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) = 2 / 5} =
      zspFace L Z k f := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨-, hcl, -, -, hone⟩ := zsp_radial_facts Z k
  have hrad := original_radial L Z k f hδ₀ hZE
  have hann := original_annulus L Z k f hδ₀ hZE
  have h45 : (4 / 10 : ℝ) = 2 / 5 := by norm_num
  have hq : ∀ z, zeroBlockRadialFunctional L Z k (f z) + 2 / 5 - 2 / 5 =
      ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
        (((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 -
          2 / 5 * (f z (.inr (.inr (.inr (.inl k))))).snd) := fun z => by
    rw [add_sub_cancel_right, zeroBlockRadialFunctional_apply]
  have hqle : ∀ z, zeroBlockRadialFunctional L Z k (f z) + 2 / 5 ≤ 2 / 5 ↔
      ((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 ≤
        2 / 5 * (f z (.inr (.inr (.inr (.inl k))))).snd := fun z => by
    rw [← sub_nonpos, hq z]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have : 0 < ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
          (((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 -
            2 / 5 * (f z (.inr (.inr (.inr (.inl k))))).snd) :=
        mul_pos (inv_pos.mpr hR) (by linarith only [hc])
      linarith only [h, this]
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hR).le (by linarith only [h])
  have hqeq : ∀ z, zeroBlockRadialFunctional L Z k (f z) + 2 / 5 = 2 / 5 ↔
      ((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
        2 / 5 * (f z (.inr (.inr (.inr (.inl k))))).snd := fun z => by
    rw [← sub_eq_zero, hq z, mul_eq_zero, sub_eq_zero]
    simp [hR.ne']
  have hvband : ∀ z, (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∈
      Icc (3 / 10 : ℝ) (4 / 5) →
        (1 - δ₀) * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
        (f z (.inr (.inr (.inr (.inl k))))).snd := fun z hb => by
    obtain ⟨-, hF2⟩ := cgpGlobalMap_zeroBlock L Z k z
    obtain ⟨-, hc2⟩ := EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm (f z (.inr (.inr (.inr (.inl k)))) -
      cgpGlobalMap L Z z (.inr (.inr (.inr (.inl k)))))
    rw [WithLp.sub_snd, hF2, hone z hb, mul_one] at hc2
    have := (abs_lt.mp (hc2.trans_lt (hZE z))).1
    linarith only [this]
  have hv9band : ∀ z, (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∈
      Icc (3 / 10 : ℝ) (4 / 5) →
        9 / 10 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
        (f z (.inr (.inr (.inr (.inl k))))).snd := fun z hb => by
    have hcoeff : (9 / 10 : ℝ) ≤ 1 - δ₀ := by linarith only [hδ₀]
    exact (mul_le_mul_of_nonneg_right hcoeff hR.le).trans (hvband z hb).le
  have hball : ∀ z, z ∈ ball (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
      (35 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ↔
      ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
        dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center < 35 / 100 := fun z => by
    rw [mem_ball, inv_mul_lt_iff₀ hR]
    constructor <;> intro h <;> linarith only [h]
  have hdom : ∀ z, zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
      zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
        (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) ≤ 2 / 5 ↔
      z ∈ zspDomain L Z k f := by
    intro z
    have hd := abs_lt.mp (hcl z)
    obtain ⟨c0, c1⟩ := zspChi_mem ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)
    rw [zspDomain, mem_union, hball z]
    simp only [mem_ofPred_eq]
    by_cases hA : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 3 / 10
    · rw [zspPsi_eq_low hA.le,
        zspChi_eq_zero (Or.inl (by linarith only [hA])), zero_mul,
        add_zero]
      exact ⟨fun _ => Or.inl (by linarith only [hd.1, hA, he]), fun _ => by norm_num⟩
    by_cases hB : 1 / 2 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z
    · rw [zspPsi_eq_high hB.le,
        zspChi_eq_zero (Or.inr (by linarith only [hB])), zero_mul,
        add_zero]
      refine ⟨fun h => by norm_num at h, ?_⟩
      rintro (h | ⟨hv, hu⟩)
      · linarith only [hd.2, hB, he, h]
      · have := (hrad z hv).2.1 (by rw [h45]; exact hu)
        linarith only [this, hB]
    push Not at hA hB
    by_cases hC : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 381 / 1000
    · obtain ⟨-, hv, hu⟩ := hann z hA hC
      rw [h45] at hu
      refine ⟨fun _ => Or.inr ⟨by linarith only [hv, hR], hu.le⟩, fun _ => ?_⟩
      have hqlt : zeroBlockRadialFunctional L Z k (f z) + 2 / 5 < 2 / 5 := by
        have := (hqle z).mpr hu.le
        rcases this.lt_or_eq with h | h
        · exact h
        · exact absurd ((hqeq z).mp h) hu.ne
      by_cases h31 : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 31 / 100
      · rw [zspChi_eq_zero (Or.inl (by linarith only [h31])), zero_mul, add_zero]
        exact standardSmoothRamp_le_iff.mpr (by linarith only [hC])
      · push Not at h31
        rw [zspPsi_eq_self h31 (by linarith only [hC])]
        exact zsp_sublevel_convex_le (by linarith only [hC]) hqlt.le c0 c1
    push Not at hC
    have hclose := zsp_q_close L Z k f hZE (p := z) ⟨hA, by linarith only [hB]⟩
    have hnb : ¬ ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
        dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center < 35 / 100 := by
      intro h
      linarith only [hd.2, hC, he, h]
    have hv9 : 9 / 10 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
        (f z (.inr (.inr (.inr (.inl k))))).snd :=
      hv9band z ⟨hA, by linarith only [hB]⟩
    rw [or_iff_right hnb, and_iff_right hv9, ← hqle z]
    by_cases hD : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 46 / 100
    · rw [zspPsi_eq_self (by linarith only [hC]) (by linarith only [hD]),
        zspChi_eq_one (by linarith only [hC]) hD,
        one_mul, add_sub_cancel]
    · push Not at hD
      have hq4 : 2 / 5 < zeroBlockRadialFunctional L Z k (f z) + 2 / 5 := by
        have := (abs_lt.mp hclose).1
        linarith only [this, hD, hδ₀]
      refine ⟨fun h => ?_, fun h => by linarith only [h, hq4]⟩
      by_cases h49 : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 49 / 100
      · rw [zspPsi_eq_self (by linarith only [hC]) h49] at h
        exfalso
        exact not_le_of_gt (zsp_sublevel_convex_lt
          (x := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)
          (by linarith only [hD]) hq4 c0 c1) h
      · push Not at h49
        rw [zspChi_eq_zero (Or.inr (by linarith only [h49])), zero_mul, add_zero,
          standardSmoothRamp_le_iff] at h
        linarith only [h, hD]
  refine ⟨Set.ext hdom, Set.ext fun z => ?_⟩
  simp only [mem_ofPred_eq, zspFace]
  constructor
  · intro h
    have hloc := zsp_level_location
      (η := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)
      (q := zeroBlockRadialFunctional L Z k (f z) + 2 / 5) (τ := 1) ⟨zero_le_one, le_rfl⟩ (fun h1 h2 => by
        have := zsp_q_close L Z k f hZE (p := z)
          ⟨by linarith only [h1, h2], by linarith only [h1, h2]⟩
        linarith only [this, hδ₀]) (by rw [one_mul]; exact h)
    obtain ⟨hl1, hl2⟩ := abs_lt.mp hloc
    rw [zspPsi_eq_self (by linarith only [hl1]) (by linarith only [hl2]),
      zspChi_eq_one (by linarith only [hl1]) (by linarith only [hl2]),
      one_mul, add_sub_cancel] at h
    exact ⟨hv9band z ⟨by linarith only [hl1], by linarith only [hl2]⟩, (hqeq z).mp h⟩
  · rintro ⟨hv, hu⟩
    have hloc := (hrad z hv).2.2 (by rw [h45]; exact hu)
    obtain ⟨hl1, hl2⟩ := abs_lt.mp hloc
    rw [zspPsi_eq_self (by linarith only [hl1]) (by linarith only [hl2]),
      zspChi_eq_one (by linarith only [hl1]) (by linarith only [hl2]),
      one_mul, add_sub_cancel]
    exact (hqeq z).mpr hu

theorem exists_zero_domain_diffeomorphism
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ (cgpGlobalMap L Z))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) (he : e < 1 / 40) :
    IsCompact (zspDomain L Z k f) ∧
    (∃ Ψ : X ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ X,
      Ψ '' {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ≤ 2 / 5} =
        zspDomain L Z k f ∧
      Ψ '' {z | (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z = 2 / 5} =
        zspFace L Z k f) ∧
    frontier (zspDomain L Z k f) = zspFace L Z k f ∧
    closedBall (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        ((381 / 1000 - e) * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ⊆
      interior (zspDomain L Z k f) ∧
    zspDomain L Z k f ⊆ ball (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        ((402 / 1000 + e) * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∧
    ∀ z ∈ zspFace L Z k f,
      |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z - 2 / 5| < 1 / 500 := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨hηc, hcl, -, -, -⟩ := zsp_radial_facts Z k
  obtain ⟨hsub, hlev⟩ := zsp_sublevel_eq L Z k f hδ₀ hZE he
  have hrad := original_radial L Z k f hδ₀ hZE
  have hann := original_annulus L Z k f hδ₀ hZE
  have h45 : (4 / 10 : ℝ) = 2 / 5 := by norm_num
  have hh0 := contMDiff_zspH0 Z k
  have hk := contMDiff_zspK L Z k f hf
  have hh1c : Continuous fun z =>
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) :=
    (hh0.add hk).continuous
  have hclosed : IsClosed (zspDomain L Z k f) := by
    rw [← hsub]
    exact isClosed_le hh1c continuous_const
  have he0 : 0 < e := lt_of_le_of_lt (abs_nonneg _) (hcl (Z.zero k.1
    ((Set.Finite.mem_toFinset _).mp k.2)).center)
  refine ⟨hclosed.isCompact, ?_, ?_, ?_, ?_, fun z hz => ?_⟩
  rotate_left 4
  · have h := (hrad z hz.1).2.2 (by rw [h45]; exact hz.2)
    obtain ⟨h1, h2⟩ := abs_lt.mp h
    exact abs_lt.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  · obtain ⟨Ψ, h1, h2⟩ :=
      DifferentialGeometry.Topology.Ehresmann.exists_diffeomorph_image_sublevel_of_affine_family
      hh0 hk (2 / 5) fun τ hτ p hp =>
        zsp_level_transversal L Z k f hf hF hδ₀ hZE hHd hder hεr hτ hp
    refine ⟨Ψ, ?_, ?_⟩
    · rw [← hsub, ← h1]
      congr 1
      ext z
      exact standardSmoothRamp_le_iff.symm
    · rw [← hlev, ← h2]
      congr 1
      ext z
      exact standardSmoothRamp_eq_iff.symm
  · rw [← hsub, ← hlev]
    refine frontier_sublevel_eq_level_of_regular (I := 𝓘(ℝ, E3)) hh1c fun x hx => ⟨?_, ?_⟩
    · exact ((hh0.add hk) x).of_le (by norm_num)
    · have hs := zsp_level_transversal L Z k f hf hF hδ₀ hZE hHd hder hεr (τ := 1)
        ⟨zero_le_one, le_rfl⟩ (p := x) (by rw [one_mul]; exact hx)
      have heq : (fun z =>
          zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
            1 * (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
              (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
                (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) = fun z =>
          zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
            zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
              (zeroBlockRadialFunctional L Z k (f z) + 2 / 5 -
                (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) := by
        funext z
        rw [one_mul]
      rw [heq] at hs
      intro h0
      obtain ⟨v, hv⟩ := hs 1
      rw [h0] at hv
      exact absurd (show (0 : ℝ) = 1 from hv) zero_ne_one
  · have hUo : IsOpen (ball (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        (35 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∪
        {z | 3 / 10 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∧
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 381 / 1000}) :=
      isOpen_ball.union ((isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const))
    refine Subset.trans ?_ (interior_maximal ?_ hUo)
    · intro z hz
      rw [mem_closedBall] at hz
      by_cases hb : dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center <
          35 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius
      · exact Or.inl hb
      · push Not at hb
        have hd := abs_lt.mp (hcl z)
        have h1 : 35 / 100 ≤ ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
            dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center := by
          rw [le_inv_mul_iff₀ hR]
          linarith only [hb]
        have h2 : ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
            dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center ≤ 381 / 1000 - e := by
          rw [inv_mul_le_iff₀ hR]
          linarith only [hz]
        exact Or.inr ⟨by linarith only [h1, hd.1, he], by linarith only [h2, hd.2]⟩
    · rintro z (hz | ⟨h1, h2⟩)
      · exact Or.inl hz
      · obtain ⟨-, hv, hu⟩ := hann z h1.le h2
        rw [h45] at hu
        exact Or.inr ⟨by linarith only [hv, hR], hu.le⟩
  · rintro z (hz | ⟨hv, hu⟩)
    · refine _root_.Metric.ball_subset_ball ?_ hz
      nlinarith only [he0, hR]
    · have hη := (hrad z hv).2.1 (by rw [h45]; exact hu)
      have hd := abs_lt.mp (hcl z)
      rw [mem_ball]
      have h3 : ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
          dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center < 402 / 1000 + e := by
        linarith only [hη, hd.1]
      rw [inv_mul_lt_iff₀ hR] at h3
      linarith only [h3]

theorem zsp_band_marker
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) {δ₀ : ℝ}
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {z : X} (hb : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∈
      Icc (3 / 10 : ℝ) (4 / 5)) :
    (1 - δ₀) * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
      (f z (.inr (.inr (.inr (.inl k))))).snd := by
  obtain ⟨-, -, -, -, hone⟩ := zsp_radial_facts Z k
  obtain ⟨-, hF2⟩ := cgpGlobalMap_zeroBlock L Z k z
  obtain ⟨-, hc2⟩ := EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm (f z (.inr (.inr (.inr (.inl k)))) -
    cgpGlobalMap L Z z (.inr (.inr (.inr (.inl k)))))
  rw [WithLp.sub_snd, hF2, hone z hb, mul_one] at hc2
  have := (abs_lt.mp (hc2.trans_lt (hZE z))).1
  linarith only [this]

theorem zsp_q_grad_pos
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ (cgpGlobalMap L Z))
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) {p : X} (hp : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Ioo (3 / 10 : ℝ) (4 / 5)) :
    0 < mvfderiv 𝓘(ℝ, E3) (fun z => zeroBlockRadialFunctional L Z k (f z)) p
      (gradFun (scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2)
        (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2) g)
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) := by
  obtain ⟨-, -, -, hgrad, -⟩ := zsp_radial_facts Z k
  set gR := scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2)
    (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2) g
    with hgR
  set W := gradFun gR (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p with hW
  have hn := hgrad p ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  set n := Real.sqrt (gR.inner p W W) with hn_def
  have hn0 : 0 < n := by linarith only [hn, hεr]
  have hin : gR.inner p W W = n ^ 2 := by
    rw [hn_def, Real.sq_sqrt]
    exact le_of_lt (Real.sqrt_pos.mp hn0)
  have hdη : mvfderiv 𝓘(ℝ, E3) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p W =
      n ^ 2 := by
    rw [← hin]
    exact (inner_gradFun gR _ p W).symm
  have hdq := zsp_q_deriv L Z k f hf hF hder hp W
  have hsq : Real.sqrt (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2 *
      g.inner p W W) = n := rfl
  rw [hsq, hdη] at hdq
  obtain ⟨hd1, -⟩ := abs_le.mp hdq
  have hgap : 0 < n - 7 / 5 * Hd := by linarith only [hn, hεr, hHd]
  have hprod := mul_pos hn0 hgap
  nlinarith only [hd1, hprod]

theorem zsp_defining
    (L : LocalChartFamily X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc)
    (Z : ZeroModelFamily 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : GlobalBlockIndex L Z => ℝ²)) ∞ (cgpGlobalMap L Z))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        cgpGlobalMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (cgpGlobalMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) (he : e < 1 / 40) :
    ∃ O : Set X, IsOpen O ∧ zspFace L Z k f ⊆ O ∧
      (∀ z ∈ O, 99 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
          (f z (.inr (.inr (.inr (.inl k))))).snd ∧
        ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ∧
        (z ∈ zspDomain L Z k f ↔ ((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 ≤ 0)) ∧
      ∀ z ∈ zspFace L Z k f, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
        (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ≠ 0 := by
  have hR := (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos
  obtain ⟨hηc, hcl, -, -, -⟩ := zsp_radial_facts Z k
  have hrad := original_radial L Z k f hδ₀ hZE
  have h45 : (4 / 10 : ℝ) = 2 / 5 := by norm_num
  have hu : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0) :=
    ((EuclideanSpace.proj (0 : Fin 2)).comp (blockVectorCLM
      (V := fun _ : GlobalBlockIndex L Z => ℝ²) (.inr (.inr (.inr (.inl k)))))).contDiff.comp_contMDiff hf
  have hv : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => (f y (.inr (.inr (.inr (.inl k))))).snd) :=
    (blockMarkerCLM (V := fun _ : GlobalBlockIndex L Z => ℝ²)
      (.inr (.inr (.inr (.inl k))))).contDiff.comp_contMDiff hf
  have hface : ∀ z ∈ zspFace L Z k f,
      |(Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z - 4 / 10| < 2 / 1000 :=
    fun z hz => (hrad z hz.1).2.2 (by rw [h45]; exact hz.2)
  refine ⟨{z | 39 / 100 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∧
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z < 41 / 100},
    (isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const), fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_lt.mp (hface z hz)
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  · have hvz := zsp_band_marker L Z k f hZE (z := z)
      ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
    have hv0 : 0 < (f z (.inr (.inr (.inr (.inl k))))).snd := by
      nlinarith only [hvz, hδ₀, hR]
    refine ⟨by nlinarith only [hvz, hδ₀, hR],
      ((hu z).div₀ (hv z) hv0.ne').sub contMDiffAt_const, ?_⟩
    have hd := abs_lt.mp (hcl z)
    have hnb : z ∉ ball (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
        (35 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) := by
      rw [mem_ball, not_lt]
      have h3 : 35 / 100 ≤ ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
          dist z (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center := by
        linarith only [hd.2, hz.1, he]
      rw [le_inv_mul_iff₀ hR] at h3
      linarith only [h3]
    rw [zspDomain, mem_union, or_iff_right hnb, mem_ofPred_eq, sub_nonpos,
      div_le_iff₀ hv0]
    exact ⟨fun h => h.2, fun h => ⟨by nlinarith only [hvz, hδ₀, hR], h⟩⟩
  · obtain ⟨h1, h2⟩ := abs_lt.mp (hface z hz)
    have hvz := zsp_band_marker L Z k f hZE (z := z)
      ⟨by linarith only [h1], by linarith only [h2]⟩
    have hv0 : 0 < (f z (.inr (.inr (.inr (.inl k))))).snd := by
      nlinarith only [hvz, hδ₀, hR]
    have hpos := zsp_q_grad_pos L Z k f hf hF hHd hder hεr (p := z)
      ⟨by linarith only [h1], by linarith only [h2]⟩
    have hℓd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => zeroBlockRadialFunctional L Z k (f y)) z :=
      (((zeroBlockRadialFunctional L Z k).contDiff.contMDiff.comp hf) z).mdifferentiableAt (by simp)
    have hRv : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y =>
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius /
          (f y (.inr (.inr (.inr (.inl k))))).snd) z :=
      ((contMDiffAt_const.div₀ (hv z) hv0.ne').mdifferentiableAt (by simp))
    have hev : (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) =ᶠ[𝓝 z]
        (fun y => zeroBlockRadialFunctional L Z k (f y)) * fun y =>
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius /
            (f y (.inr (.inr (.inr (.inl k))))).snd := by
      filter_upwards [(isOpen_lt continuous_const (hv.continuous)).mem_nhds hv0] with y hy
      simp only [Pi.mul_apply, zeroBlockRadialFunctional_apply]
      field_simp
    have hℓz : zeroBlockRadialFunctional L Z k (f z) = 0 := by
      rw [zeroBlockRadialFunctional_apply, hz.2, sub_self, mul_zero]
    have hval := mvfderiv_mul hℓd hRv
    rw [hℓz, zero_smul, zero_add] at hval
    intro h0
    have h00 : mvfderiv 𝓘(ℝ, E3) (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z
          (gradFun (scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2)
              g) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) = 0 := by
      unfold mvfderiv
      rw [h0]
      rfl
    rw [ContinuousLinearMap.ext fun v => DifferentialGeometry.Analysis.mvfderiv_congr hev v, hval] at h00
    have hRv0 : 0 < (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius /
        (f z (.inr (.inr (.inr (.inl k))))).snd := div_pos hR hv0
    have : 0 < ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius /
        (f z (.inr (.inr (.inr (.inl k))))).snd) * mvfderiv 𝓘(ℝ, E3)
          (fun y => zeroBlockRadialFunctional L Z k (f y)) z
          (gradFun (scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2)
              g) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) :=
      mul_pos hRv0 hpos
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h00
    exact (ne_of_gt this) h00

end DifferentialGeometry.Geometry.Collapse
