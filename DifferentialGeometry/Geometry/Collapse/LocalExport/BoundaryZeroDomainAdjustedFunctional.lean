module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryZeroDomainModelBounds
public import DifferentialGeometry.Analysis.Real.SqrtBounds
public import DifferentialGeometry.Geometry.Collapse.Fibration.StageChainEdpBlocks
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
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

omit [CompleteSpace X] [SigmaCompactSpace X] in
theorem radial_facts (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)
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

def zeroAdjustedFunctional (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset) :
    DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²) →L[ℝ] ℝ :=
  ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ •
    ((EuclideanSpace.proj (0 : Fin 2)).comp
        (blockVectorCLM (V := fun _ : BlockTag L Z => ℝ²) (.inr (.inr (.inr (.inl k))))) -
      (2 / 5 : ℝ) • blockMarkerCLM (V := fun _ : BlockTag L Z => ℝ²) (.inr (.inr (.inr (.inl k)))))

theorem zeroAdjustedFunctional_apply
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) :
    zeroAdjustedFunctional L Z k y = ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
      (((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 -
        2 / 5 * (y (.inr (.inr (.inr (.inl k))))).snd) := by
  simp [zeroAdjustedFunctional, blockVectorCLM_apply, blockMarkerCLM_apply]

theorem abs_zeroAdjustedFunctional_le
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (y : DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) :
    |zeroAdjustedFunctional L Z k y| ≤ 7 / 5 * ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
      ‖y (.inr (.inr (.inr (.inl k))))‖ ∧
    |zeroAdjustedFunctional L Z k y| ≤ 7 / 5 * ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ *
      ‖y‖ := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  have hR := Zk.radius_pos
  obtain ⟨h1, h2⟩ := EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm (y (.inr (.inr (.inr (.inl k)))))
  have hk : ‖y (.inr (.inr (.inr (.inl k))))‖ ≤ ‖y‖ := PiLp.norm_apply_le y _
  have hmain : |zeroAdjustedFunctional L Z k y| ≤
      7 / 5 * (Zk.radius)⁻¹ *
        ‖y (.inr (.inr (.inr (.inl k))))‖ := by
    rw [zeroAdjustedFunctional_apply, ← hZk, abs_mul, abs_of_pos (inv_pos.mpr hR)]
    have h3 : |((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 -
        2 / 5 * (y (.inr (.inr (.inr (.inl k))))).snd| ≤
        7 / 5 * ‖y (.inr (.inr (.inr (.inl k))))‖ := by
      calc _ ≤ |((y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0| +
            |2 / 5 * (y (.inr (.inr (.inr (.inl k))))).snd| := abs_sub _ _
        _ ≤ _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]; linarith only [h1, h2]
    have := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hR).le
    linarith only [this]
  refine ⟨hmain, hmain.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hk (mul_nonneg (by norm_num) (inv_nonneg.mpr hR.le))

theorem zeroAdjustedFunctional_globalZeroBlockMap
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    {p : X} (hp : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Icc (3 / 10 : ℝ) (4 / 5)) :
    zeroAdjustedFunctional L Z k (globalBlockMap L Z p) + 2 / 5 =
      (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  have hR := Zk.radius_pos
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hone, -⟩ :=
    Zk.radial_spec
  obtain ⟨h1, h2⟩ := globalZeroBlockMap_apply L Z k p
  rw [← hZk] at h1 h2
  rw [zeroAdjustedFunctional_apply, ← hZk, h1, h2, hone p hp]
  field_simp
  ring

theorem zeroAdjustedFunctional_close_radial
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) {δ₀ : ℝ}
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {p : X} (hp : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Icc (3 / 10 : ℝ) (4 / 5)) :
    |zeroAdjustedFunctional L Z k (f p) + 2 / 5 - (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p|
      < 7 / 5 * δ₀ := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  have hR := Zk.radius_pos
  have hgl : zeroAdjustedFunctional L Z k (globalBlockMap L Z p) + 2 / 5 = Zk.radial p := by
    rw [hZk]
    exact zeroAdjustedFunctional_globalZeroBlockMap L Z k (p := p) (by rw [← hZk]; exact hp)
  rw [← hgl, add_sub_add_right_eq_sub, ← map_sub]
  have h1 := (abs_zeroAdjustedFunctional_le L Z k (f p - globalBlockMap L Z p)).1
  rw [← hZk] at h1
  have h2 : ‖(f p - globalBlockMap L Z p) (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * Zk.radius := hZE p
  have h3 : 7 / 5 * (Zk.radius)⁻¹ *
      ‖(f p - globalBlockMap L Z p) (.inr (.inr (.inr (.inl k))))‖ < 7 / 5 * δ₀ := by
    have := mul_lt_mul_of_pos_left h2 (mul_pos (by norm_num : (0 : ℝ) < 7 / 5)
      (inv_pos.mpr hR))
    calc _ < _ := this
      _ = 7 / 5 * δ₀ := by field_simp
  linarith only [h1, h3]

theorem zeroAdjustedFunctional_derivative_close
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ (globalBlockMap L Z))
    {Hd : ℝ} (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p), ‖mvfderiv 𝓘(ℝ, E3) f p W -
      mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z) p W‖ ≤ Hd * Real.sqrt (g.inner p W W))
    {p : X} (hp : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Ioo (3 / 10 : ℝ) (4 / 5)) (W : TangentSpace 𝓘(ℝ, E3) p) :
    |mvfderiv 𝓘(ℝ, E3) (fun z => zeroAdjustedFunctional L Z k (f z)) p W -
        mvfderiv 𝓘(ℝ, E3) (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p W| ≤
      7 / 5 * Hd * Real.sqrt (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2 *
        g.inner p W W) := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  have hR := Zk.radius_pos
  obtain ⟨hηc, -, ⟨O', hO'o, hO'sub, hO'sm⟩, -, -⟩ := radial_facts Z k
  rw [← hZk] at hηc hO'sub hO'sm
  have hpO : p ∈ O' := hO'sub ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      Zk.radial p :=
    (hO'sm.contMDiffAt (hO'o.mem_nhds hpO)).mdifferentiableAt (by simp)
  have h1 := mvfderiv_clm_comp (zeroAdjustedFunctional L Z k) ((hf p).mdifferentiableAt
    (by simp)) W
  have h2 := mvfderiv_clm_comp (zeroAdjustedFunctional L Z k) ((hF p).mdifferentiableAt
    (by simp)) W
  have hopen : IsOpen {z | 3 / 10 < Zk.radial z ∧
      Zk.radial z < 4 / 5} :=
    (isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const)
  have hev : (fun z => zeroAdjustedFunctional L Z k (globalBlockMap L Z z)) =ᶠ[𝓝 p]
      Zk.radial - fun _ => 2 / 5 := by
    filter_upwards [hopen.mem_nhds hp] with z hz
    rw [hZk] at hz
    have hgl := zeroAdjustedFunctional_globalZeroBlockMap L Z k (p := z) ⟨hz.1.le, hz.2.le⟩
    rw [← hZk] at hgl
    simp only [Pi.sub_apply]
    linarith only [hgl]
  have hη : mvfderiv 𝓘(ℝ, E3) Zk.radial p W =
      zeroAdjustedFunctional L Z k (mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z) p W) := by
    rw [← h2, ContinuousLinearMap.ext fun v => DifferentialGeometry.Analysis.mvfderiv_congr hev v, mvfderiv_sub hηd mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
  rw [h1, hη, ← map_sub]
  have h3 := (abs_zeroAdjustedFunctional_le L Z k (mvfderiv 𝓘(ℝ, E3) f p W -
    mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z) p W)).2
  rw [← hZk] at h3
  have h4 := mul_le_mul_of_nonneg_left (hder p W) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 5)
    (inv_pos.mpr hR).le)
  rw [DifferentialGeometry.Analysis.Real.sqrt_inv_sq_mul hR]
  calc _ ≤ _ := h3
    _ ≤ _ := h4
    _ = _ := by ring

theorem level_differential_surjective
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ (globalBlockMap L Z))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {p : X}
    (hlev : zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) +
      τ * (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) *
        (zeroAdjustedFunctional L Z k (f p) + 2 / 5 -
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p)) = 2 / 5) :
    Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z =>
      zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        τ * (zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z))) p) := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  have hZE' : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
      globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius := fun p => by
    rw [← hZk]; exact hZE p
  have hR := Zk.radius_pos
  obtain ⟨hηc, -, ⟨O', hO'o, hO'sub, hO'sm⟩, hgrad, -⟩ := radial_facts Z k
  rw [← hZk] at hηc hO'sub hO'sm hgrad
  have hloc : |Zk.radial p - 2 / 5| < 1 / 500 :=
    zsp_level_location hτ (fun h1 h2 => by
      rw [hZk] at h1 h2
      have hc := zeroAdjustedFunctional_close_radial L Z k f hZE' (p := p)
        ⟨by linarith only [h1], by linarith only [h2]⟩
      rw [← hZk] at hc
      linarith only [hc, hδ₀]) hlev
  obtain ⟨hl1, hl2⟩ := abs_lt.mp hloc
  have hpO : p ∈ O' := hO'sub ⟨by linarith only [hl1], by linarith only [hl2]⟩
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
      Zk.radial p :=
    (hO'sm.contMDiffAt (hO'o.mem_nhds hpO)).mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => zeroAdjustedFunctional L Z k (f z)) p :=
    (((zeroAdjustedFunctional L Z k).contDiff.contMDiff.comp hf) p).mdifferentiableAt (by simp)
  have hopen : IsOpen {z | 34 / 100 < Zk.radial z ∧
      Zk.radial z < 46 / 100} :=
    (isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const)
  have hev : (fun z =>
      zspPsi (Zk.radial z) +
        τ * (zspChi (Zk.radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            Zk.radial z))) =ᶠ[𝓝 p]
      (fun z => (1 - τ) * Zk.radial z) +
        (fun z => τ * zeroAdjustedFunctional L Z k (f z)) + fun _ => τ * (2 / 5) := by
    filter_upwards [hopen.mem_nhds ⟨by linarith only [hl1], by linarith only [hl2]⟩] with z hz
    rw [zspPsi_eq_self (by linarith only [hz.1]) (by linarith only [hz.2]),
      zspChi_eq_one hz.1.le hz.2.le]
    simp only [Pi.add_apply]
    ring
  set gR := scaleMetric ((Zk.radius)⁻¹ ^ 2)
    (pow_pos (inv_pos.mpr Zk.radius_pos) 2) g
    with hgR
  set W := gradFun gR Zk.radial p with hW
  have hn := hgrad p ⟨by linarith only [hl1], by linarith only [hl2]⟩
  set n := Real.sqrt (gR.inner p W W) with hn_def
  have hn0 : 0 < n := by linarith only [hn, hεr]
  have hin : gR.inner p W W = n ^ 2 := by
    rw [hn_def, Real.sq_sqrt]
    exact le_of_lt (Real.sqrt_pos.mp hn0)
  have hdη : mvfderiv 𝓘(ℝ, E3) Zk.radial p W =
      n ^ 2 := by
    rw [← hin]
    exact (inner_gradFun gR _ p W).symm
  have hdq := zeroAdjustedFunctional_derivative_close L Z k f hf hF hder (p := p)
    (by rw [← hZk]; exact ⟨by linarith only [hl1], by linarith only [hl2]⟩) W
  rw [← hZk] at hdq
  have hsq : Real.sqrt ((Zk.radius)⁻¹ ^ 2 *
      g.inner p W W) = n := rfl
  rw [hsq] at hdq
  have hval : mvfderiv 𝓘(ℝ, E3) ((fun z => (1 - τ) *
      Zk.radial z) +
        (fun z => τ * zeroAdjustedFunctional L Z k (f z)) + fun _ => τ * (2 / 5)) p W =
      (1 - τ) * mvfderiv 𝓘(ℝ, E3) Zk.radial p W +
        τ * mvfderiv 𝓘(ℝ, E3) (fun z => zeroAdjustedFunctional L Z k (f z)) p W := by
    have hA : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => (1 - τ) *
        Zk.radial z) p := hηd.const_smul (1 - τ)
    have hB : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => τ * zeroAdjustedFunctional L Z k (f z)) p :=
      hqd.const_smul τ
    rw [mvfderiv_add (hA.add hB) mdifferentiableAt_const, mvfderiv_const, add_zero,
      mvfderiv_add hA hB]
    rw [DifferentialGeometry.mvfderiv_const_mul _ (1 - τ) hηd, DifferentialGeometry.mvfderiv_const_mul _ τ hqd]
    rfl
  have hpos : 0 < mvfderiv 𝓘(ℝ, E3) ((fun z => (1 - τ) *
      Zk.radial z) +
        (fun z => τ * zeroAdjustedFunctional L Z k (f z)) + fun _ => τ * (2 / 5)) p W := by
    rw [hval, hdη]
    obtain ⟨hd1, hd2⟩ := abs_le.mp hdq
    have hτ0 := hτ.1
    have hτ1 := hτ.2
    nlinarith only [hn, hn0, hHd, hεr, hτ0, hτ1, hd1, hd2, hdη, hdq, hsq]
  rw [← ContinuousLinearMap.ext fun v => DifferentialGeometry.Analysis.mvfderiv_congr hev v] at hpos
  refine DifferentialGeometry.Topology.Ehresmann.surjective_of_ne_zero _ fun h0 => ?_
  have h00 : mvfderiv 𝓘(ℝ, E3) (fun z =>
      zspPsi (Zk.radial z) +
        τ * (zspChi (Zk.radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            Zk.radial z))) p W = 0 := by
    unfold mvfderiv
    rw [h0]
    rfl
  linarith only [hpos, h00]

omit [CompleteSpace X] [SigmaCompactSpace X] in
theorem contMDiff_referenceLevel (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁)
    (k : Z.finite_centres.toFinset) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun z => zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  obtain ⟨hηc, -, ⟨O', hO'o, hO'sub, hO'sm⟩, -, -⟩ := radial_facts Z k
  rw [← hZk] at hηc hO'sub hO'sm
  intro p
  by_cases hlo : Zk.radial p < 3 / 10
  · have hev : (fun z => zspPsi (Zk.radial z))
        =ᶠ[𝓝 p] fun _ => (3 / 10 : ℝ) := by
      filter_upwards [(isOpen_lt hηc continuous_const).mem_nhds hlo] with z hz
      exact zspPsi_eq_low (le_of_lt hz)
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  by_cases hhi : 1 / 2 < Zk.radial p
  · have hev : (fun z => zspPsi (Zk.radial z))
        =ᶠ[𝓝 p] fun _ => (1 / 2 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const hηc).mem_nhds hhi] with z hz
      exact zspPsi_eq_high (le_of_lt hz)
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  push Not at hlo hhi
  have hpO : p ∈ O' := hO'sub ⟨by linarith, by linarith⟩
  exact contDiff_zspPsi.contMDiff.contMDiffAt.comp p
    (hO'sm.contMDiffAt (hO'o.mem_nhds hpO))

theorem contMDiff_correction
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ f) :
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun z =>
      zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
        (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
          (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z)) := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  obtain ⟨hηc, -, ⟨O', hO'o, hO'sub, hO'sm⟩, -, -⟩ := radial_facts Z k
  rw [← hZk] at hηc hO'sub hO'sm
  intro p
  by_cases hlo : Zk.radial p < 33 / 100
  · have hev : (fun z =>
        zspChi (Zk.radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            Zk.radial z)) =ᶠ[𝓝 p]
        fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt hηc continuous_const).mem_nhds hlo] with z hz
      rw [zspChi_eq_zero (Or.inl (le_of_lt hz)), zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  by_cases hhi : 47 / 100 < Zk.radial p
  · have hev : (fun z =>
        zspChi (Zk.radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            Zk.radial z)) =ᶠ[𝓝 p]
        fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const hηc).mem_nhds hhi] with z hz
      rw [zspChi_eq_zero (Or.inr (le_of_lt hz)), zero_mul]
    exact contMDiffAt_const.congr_of_eventuallyEq hev
  push Not at hlo hhi
  have hpO : p ∈ O' := hO'sub ⟨by linarith, by linarith⟩
  have hη := hO'sm.contMDiffAt (hO'o.mem_nhds hpO)
  have hq : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun z => zeroAdjustedFunctional L Z k (f z)) p :=
    ((zeroAdjustedFunctional L Z k).contDiff.contMDiff.comp hf) p
  exact (contDiff_zspChi.contMDiff.contMDiffAt.comp p hη).mul
    ((hq.add contMDiffAt_const).sub hη)

def zeroDomain (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) : Set X :=
  ball (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).center
      (35 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) ∪
    {p | 9 / 10 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
        (f p (.inr (.inr (.inr (.inl k))))).snd ∧
      ((f p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 ≤
        2 / 5 * (f p (.inr (.inr (.inr (.inl k))))).snd}

def zeroFace (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) : Set X :=
  {p | 9 / 10 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius ≤
      (f p (.inr (.inr (.inr (.inl k))))).snd ∧
    ((f p (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
      2 / 5 * (f p (.inr (.inr (.inr (.inl k))))).snd}

private theorem zsp_blend_bounds_ZSP35_BGR {a b t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  constructor
  · have hleft := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (min_le_left a b))
    have hright := mul_nonneg h0 (sub_nonneg.mpr (min_le_right a b))
    nlinarith only [hleft, hright]
  · have hleft := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (le_max_left a b))
    have hright := mul_nonneg h0 (sub_nonneg.mpr (le_max_right a b))
    nlinarith only [hleft, hright]

theorem zeroDomain_eq_sublevel_and_face
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius) (he : e < 1 / 40) :
    {z | zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) ≤ 2 / 5} =
      zeroDomain L Z k f ∧
    {z | zspPsi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) +
        zspChi ((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) *
          (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
            (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z) = 2 / 5} =
      zeroFace L Z k f := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  have hZE' : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
      globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius := fun p => by
    rw [← hZk]; exact hZE p
  have hR := Zk.radius_pos
  obtain ⟨-, hcl, -, -, hone⟩ := radial_facts Z k
  rw [← hZk] at hcl hone
  have hrad := zeroModel_radial_bounds L Z k f hδ₀ hZE'
  rw [← hZk] at hrad
  have hann := zeroModel_annulus_bounds L Z k f hδ₀ hZE'
  rw [← hZk] at hann
  have h45 : (4 / 10 : ℝ) = 2 / 5 := by norm_num
  have hq : ∀ z, zeroAdjustedFunctional L Z k (f z) + 2 / 5 - 2 / 5 =
      (Zk.radius)⁻¹ *
        (((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 -
          2 / 5 * (f z (.inr (.inr (.inr (.inl k))))).snd) := fun z => by
    rw [add_sub_cancel_right, zeroAdjustedFunctional_apply, ← hZk]
  have hqle : ∀ z, zeroAdjustedFunctional L Z k (f z) + 2 / 5 ≤ 2 / 5 ↔
      ((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 ≤
        2 / 5 * (f z (.inr (.inr (.inr (.inl k))))).snd := fun z => by
    rw [← sub_nonpos, hq z]
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have : 0 < (Zk.radius)⁻¹ *
          (((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 -
            2 / 5 * (f z (.inr (.inr (.inr (.inl k))))).snd) :=
        mul_pos (inv_pos.mpr hR) (sub_pos.mpr hc)
      linarith only [h, this]
    · intro h
      exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hR).le (sub_nonpos.mpr h)
  have hqeq : ∀ z, zeroAdjustedFunctional L Z k (f z) + 2 / 5 = 2 / 5 ↔
      ((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 =
        2 / 5 * (f z (.inr (.inr (.inr (.inl k))))).snd := fun z => by
    rw [← sub_eq_zero, hq z, mul_eq_zero, sub_eq_zero]
    simp only [inv_ne_zero hR.ne', false_or]
  have hvband : ∀ z, Zk.radial z ∈
      Icc (3 / 10 : ℝ) (4 / 5) →
        (1 - δ₀) * Zk.radius <
        (f z (.inr (.inr (.inr (.inl k))))).snd := fun z hb => by
    obtain ⟨-, hF2⟩ := globalZeroBlockMap_apply L Z k z
    rw [← hZk] at hF2
    obtain ⟨-, hc2⟩ := EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm (f z (.inr (.inr (.inr (.inl k)))) -
      globalBlockMap L Z z (.inr (.inr (.inr (.inl k)))))
    rw [WithLp.sub_snd, hF2, hone z hb, mul_one] at hc2
    have := (abs_lt.mp (hc2.trans_lt (hZE z))).1
    linarith only [this]
  have hball : ∀ z, z ∈ ball Zk.center
      (35 / 100 * Zk.radius) ↔
      (Zk.radius)⁻¹ *
        dist z Zk.center < 35 / 100 := fun z => by
    rw [mem_ball, inv_mul_lt_iff₀ hR]
    simp only [mul_comm]
  have hdom : ∀ z, zspPsi (Zk.radial z) +
      zspChi (Zk.radial z) *
        (zeroAdjustedFunctional L Z k (f z) + 2 / 5 -
          Zk.radial z) ≤ 2 / 5 ↔
      z ∈ zeroDomain L Z k f := by
    intro z
    have hd := abs_lt.mp (hcl z)
    obtain ⟨c0, c1⟩ := zspChi_mem (Zk.radial z)
    rw [zeroDomain, ← hZk, mem_union, hball z]
    simp only [mem_ofPred_eq]
    by_cases hA : Zk.radial z < 3 / 10
    · rw [zspPsi_eq_low hA.le, zspChi_eq_zero (Or.inl (by linarith only [hA])), zero_mul,
        add_zero]
      exact ⟨fun _ => Or.inl (by linarith only [hd.1, he, hA]), fun _ => by norm_num⟩
    by_cases hB : 1 / 2 < Zk.radial z
    · rw [zspPsi_eq_high hB.le, zspChi_eq_zero (Or.inr (by linarith only [hB])), zero_mul,
        add_zero]
      refine ⟨fun h => by norm_num at h, ?_⟩
      rintro (h | ⟨hv, hu⟩)
      · linarith only [h, hd.2, he, hB]
      · have := (hrad z hv).2.1 (by rw [h45]; exact hu)
        linarith only [this, hB]
    push Not at hA hB
    by_cases hC : Zk.radial z < 381 / 1000
    · obtain ⟨-, hv, hu⟩ := hann z hA hC
      rw [h45] at hu
      refine ⟨fun _ => Or.inr ⟨by linarith only [hv, hR], hu.le⟩, fun _ => ?_⟩
      have hqlt : zeroAdjustedFunctional L Z k (f z) + 2 / 5 < 2 / 5 := by
        have := (hqle z).mpr hu.le
        rcases this.lt_or_eq with h | h
        · exact h
        · exact absurd ((hqeq z).mp h) hu.ne
      by_cases h31 : Zk.radial z < 31 / 100
      · rw [zspChi_eq_zero (Or.inl (by linarith only [h31])), zero_mul, add_zero]
        exact standardSmoothRamp_le_iff.mpr (by linarith only [hC])
      · push Not at h31
        rw [zspPsi_eq_self h31 (by linarith only [hC])]
        exact (zsp_blend_bounds_ZSP35_BGR
          (a := Zk.radial z)
          (b := zeroAdjustedFunctional L Z k (f z) + 2 / 5) c0 c1).2.trans
          (max_le (by linarith only [hC]) hqlt.le)
    push Not at hC
    have hv := hvband z ⟨hA, by linarith only [hB]⟩
    have hclose := zeroAdjustedFunctional_close_radial L Z k f hZE' (p := z)
      (by rw [← hZk]; exact ⟨hA, by linarith only [hB]⟩)
    rw [← hZk] at hclose
    have hnb : ¬ (Zk.radius)⁻¹ *
        dist z Zk.center < 35 / 100 := by
      intro h
      linarith only [hd.2, he, hC, h]
    have hv9 : 9 / 10 * Zk.radius ≤
        (f z (.inr (.inr (.inr (.inl k))))).snd := by nlinarith only [hR, hδ₀, hv]
    rw [or_iff_right hnb, and_iff_right hv9, ← hqle z]
    by_cases hD : Zk.radial z ≤ 46 / 100
    · rw [zspPsi_eq_self (by linarith only [hC]) (by linarith only [hD]),
        zspChi_eq_one (by linarith only [hC]) hD,
        one_mul, add_sub_cancel]
    · push Not at hD
      have hq4 : 2 / 5 < zeroAdjustedFunctional L Z k (f z) + 2 / 5 := by
        have := (abs_lt.mp hclose).1
        linarith only [this, hδ₀, hD]
      refine ⟨fun h => ?_, fun h => False.elim ((not_le.mpr hq4) h)⟩
      by_cases h49 : Zk.radial z ≤ 49 / 100
      · rw [zspPsi_eq_self (by linarith only [hC]) h49] at h
        have hlow := (zsp_blend_bounds_ZSP35_BGR
          (a := Zk.radial z)
          (b := zeroAdjustedFunctional L Z k (f z) + 2 / 5) c0 c1).1
        have hη4 : (2 / 5 : ℝ) < Zk.radial z := by
          linarith only [hD]
        have hgt := (lt_min hη4 hq4).trans_le hlow
        exact False.elim ((not_le.mpr hgt) h)
      · push Not at h49
        rw [zspChi_eq_zero (Or.inr (by linarith only [h49])), zero_mul, add_zero,
          standardSmoothRamp_le_iff] at h
        linarith only [h, h49]
  refine ⟨Set.ext hdom, Set.ext fun z => ?_⟩
  simp only [mem_ofPred_eq, zeroFace]
  constructor
  · intro h
    have hloc := zsp_level_location
      (η := Zk.radial z)
      (q := zeroAdjustedFunctional L Z k (f z) + 2 / 5) (τ := 1) ⟨zero_le_one, le_rfl⟩ (fun h1 h2 => by
        rw [hZk] at h1 h2
        have hc := zeroAdjustedFunctional_close_radial L Z k f hZE' (p := z)
          ⟨by linarith only [h1], by linarith only [h2]⟩
        rw [← hZk] at hc
        linarith only [hc, hδ₀]) (by rw [one_mul]; exact h)
    obtain ⟨hl1, hl2⟩ := abs_lt.mp hloc
    rw [zspPsi_eq_self (by linarith only [hl1]) (by linarith only [hl2]),
      zspChi_eq_one (by linarith only [hl1]) (by linarith only [hl2]), one_mul, add_sub_cancel] at h
    have hv := hvband z ⟨by linarith only [hl1], by linarith only [hl2]⟩
    exact ⟨by nlinarith only [hR, hδ₀, hv], (hqeq z).mp h⟩
  · rintro ⟨hv, hu⟩
    have hloc := (hrad z hv).2.2 (by rw [h45]; exact hu)
    obtain ⟨hl1, hl2⟩ := abs_lt.mp hloc
    rw [zspPsi_eq_self (by linarith only [hl1]) (by linarith only [hl2]),
      zspChi_eq_one (by linarith only [hl1]) (by linarith only [hl2]), one_mul, add_sub_cancel]
    exact (hqeq z).mpr hu

theorem marker_gt_on_band
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) {δ₀ : ℝ}
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {z : X} (hb : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial z ∈
      Icc (3 / 10 : ℝ) (4 / 5)) :
    (1 - δ₀) * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
      (f z (.inr (.inr (.inr (.inl k))))).snd := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  obtain ⟨-, -, -, -, hone⟩ := radial_facts Z k
  rw [← hZk] at hone
  obtain ⟨-, hF2⟩ := globalZeroBlockMap_apply L Z k z
  rw [← hZk] at hF2
  obtain ⟨-, hc2⟩ := EuclideanSpace.abs_withLp_prod_fst_zero_and_snd_le_norm (f z (.inr (.inr (.inr (.inl k)))) -
    globalBlockMap L Z z (.inr (.inr (.inr (.inl k)))))
  rw [WithLp.sub_snd, hF2, hone z hb, mul_one] at hc2
  have := (abs_lt.mp (hc2.trans_lt (hZE z))).1
  linarith only [this]

theorem zeroAdjustedFunctional_grad_pos
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ (globalBlockMap L Z))
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) {p : X} (hp : (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p ∈
      Ioo (3 / 10 : ℝ) (4 / 5)) :
    0 < mvfderiv 𝓘(ℝ, E3) (fun z => zeroAdjustedFunctional L Z k (f z)) p
      (gradFun (scaleMetric (((Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)⁻¹ ^ 2)
        (pow_pos (inv_pos.mpr (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius_pos) 2) g)
        (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial p) := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  obtain ⟨-, -, -, hgrad, -⟩ := radial_facts Z k
  rw [← hZk] at hgrad
  set gR := scaleMetric ((Zk.radius)⁻¹ ^ 2)
    (pow_pos (inv_pos.mpr Zk.radius_pos) 2) g
    with hgR
  set W := gradFun gR Zk.radial p with hW
  have hn := hgrad p ⟨by linarith only [hp.1], by linarith only [hp.2]⟩
  set n := Real.sqrt (gR.inner p W W) with hn_def
  have hn0 : 0 < n := by linarith only [hn, hεr]
  have hin : gR.inner p W W = n ^ 2 := by
    rw [hn_def, Real.sq_sqrt]
    exact le_of_lt (Real.sqrt_pos.mp hn0)
  have hdη : mvfderiv 𝓘(ℝ, E3) Zk.radial p W =
      n ^ 2 := by
    rw [← hin]
    exact (inner_gradFun gR _ p W).symm
  have hdq := zeroAdjustedFunctional_derivative_close L Z k f hf hF hder (p := p) (by rw [← hZk]; exact hp) W
  rw [← hZk] at hdq
  have hsq : Real.sqrt ((Zk.radius)⁻¹ ^ 2 *
      g.inner p W W) = n := rfl
  rw [hsq, hdη] at hdq
  obtain ⟨hd1, -⟩ := abs_le.mp hdq
  nlinarith only [hn, hn0, hHd, hεr, hd1]

theorem exists_definingFunction_on_faceNeighborhood
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁) (k : Z.finite_centres.toFinset)
    (f : X → DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²))
    (hf : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, DifferentialGeometry.Geometry.Metric.BlockSpace (fun _ : BlockTag L Z => ℝ²)) ∞ (globalBlockMap L Z))
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1 / 1000)
    (hZE : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
        globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius)
    {Hd : ℝ} (hHd : Hd < 1 / 100) (hder : ∀ p (W : TangentSpace 𝓘(ℝ, E3) p),
      ‖mvfderiv 𝓘(ℝ, E3) f p W - mvfderiv 𝓘(ℝ, E3) (globalBlockMap L Z) p W‖ ≤
        Hd * Real.sqrt (g.inner p W W))
    (hεr : εr < 1 / 2) (he : e < 1 / 40) :
    ∃ O : Set X, IsOpen O ∧ zeroFace L Z k f ⊆ O ∧
      (∀ z ∈ O, 99 / 100 * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius <
          (f z (.inr (.inr (.inr (.inl k))))).snd ∧
        ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ∧
        (z ∈ zeroDomain L Z k f ↔ ((f z (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f z (.inr (.inr (.inr (.inl k))))).snd - 2 / 5 ≤ 0)) ∧
      ∀ z ∈ zeroFace L Z k f, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ)
        (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z ≠ 0 := by
  set Zk := Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZk
  have hZE' : ∀ p, ‖f p (.inr (.inr (.inr (.inl k)))) -
      globalBlockMap L Z p (.inr (.inr (.inr (.inl k))))‖ <
      δ₀ * (Z.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius := fun p => by
    rw [← hZk]; exact hZE p
  have hR := Zk.radius_pos
  obtain ⟨hηc, hcl, -, -, -⟩ := radial_facts Z k
  rw [← hZk] at hηc hcl
  have hrad := zeroModel_radial_bounds L Z k f hδ₀ hZE'
  rw [← hZk] at hrad
  have h45 : (4 / 10 : ℝ) = 2 / 5 := by norm_num
  have hu : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞
      (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0) :=
    ((EuclideanSpace.proj (0 : Fin 2)).comp (blockVectorCLM
      (V := fun _ : BlockTag L Z => ℝ²) (.inr (.inr (.inr (.inl k)))))).contDiff.comp_contMDiff hf
  have hv : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y => (f y (.inr (.inr (.inr (.inl k))))).snd) :=
    (blockMarkerCLM (V := fun _ : BlockTag L Z => ℝ²)
      (.inr (.inr (.inr (.inl k))))).contDiff.comp_contMDiff hf
  have hface : ∀ z ∈ zeroFace L Z k f,
      |Zk.radial z - 4 / 10| < 2 / 1000 :=
    fun z hz => (hrad z hz.1).2.2 (by rw [h45]; exact hz.2)
  refine ⟨{z | 39 / 100 < Zk.radial z ∧
      Zk.radial z < 41 / 100},
    (isOpen_lt continuous_const hηc).inter (isOpen_lt hηc continuous_const), fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_lt.mp (hface z hz)
    exact ⟨by linarith only [h1], by linarith only [h2]⟩
  · have hvz := marker_gt_on_band L Z k f hZE' (z := z)
      (by rw [← hZk]; exact ⟨by linarith only [hz.1], by linarith only [hz.2]⟩)
    rw [← hZk] at hvz
    have hv0 : 0 < (f z (.inr (.inr (.inr (.inl k))))).snd :=
      lt_of_lt_of_le (mul_pos (by linarith only [hδ₀] : (0 : ℝ) < 1 - δ₀) hR) hvz.le
    refine ⟨(mul_lt_mul_of_pos_right (by linarith only [hδ₀] : (99 : ℝ) / 100 < 1 - δ₀) hR).trans hvz,
      ((hu z).div₀ (hv z) hv0.ne').sub contMDiffAt_const, ?_⟩
    have hd := abs_lt.mp (hcl z)
    have hnb : z ∉ ball Zk.center
        (35 / 100 * Zk.radius) := by
      rw [mem_ball, not_lt]
      have h3 : 35 / 100 ≤ (Zk.radius)⁻¹ *
          dist z Zk.center := by
        linarith only [hd.2, he, hz.1]
      rw [le_inv_mul_iff₀ hR] at h3
      simpa only [mul_comm] using h3
    rw [zeroDomain, ← hZk, mem_union, or_iff_right hnb, mem_ofPred_eq, sub_nonpos,
      div_le_iff₀ hv0]
    exact ⟨fun h => h.2, fun h =>
      ⟨(mul_le_mul_of_nonneg_right (by linarith only [hδ₀] : (9 : ℝ) / 10 ≤ 1 - δ₀) hR.le).trans hvz.le, h⟩⟩
  · obtain ⟨h1, h2⟩ := abs_lt.mp (hface z hz)
    have hvz := marker_gt_on_band L Z k f hZE' (z := z)
      (by rw [← hZk]; exact ⟨by linarith only [h1], by linarith only [h2]⟩)
    rw [← hZk] at hvz
    have hv0 : 0 < (f z (.inr (.inr (.inr (.inl k))))).snd :=
      lt_of_lt_of_le (mul_pos (by linarith only [hδ₀] : (0 : ℝ) < 1 - δ₀) hR) hvz.le
    have hpos := zeroAdjustedFunctional_grad_pos L Z k f hf hF hHd hder hεr (p := z)
      (by rw [← hZk]; exact ⟨by linarith only [h1], by linarith only [h2]⟩)
    rw [← hZk] at hpos
    have hℓd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y => zeroAdjustedFunctional L Z k (f y)) z :=
      (((zeroAdjustedFunctional L Z k).contDiff.contMDiff.comp hf) z).mdifferentiableAt (by simp)
    have hRv : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun y =>
        Zk.radius /
          (f y (.inr (.inr (.inr (.inl k))))).snd) z :=
      ((contMDiffAt_const.div₀ (hv z) hv0.ne').mdifferentiableAt (by simp))
    have hev : (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
          (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) =ᶠ[𝓝 z]
        (fun y => zeroAdjustedFunctional L Z k (f y)) * fun y =>
          Zk.radius /
            (f y (.inr (.inr (.inr (.inl k))))).snd := by
      filter_upwards [(isOpen_lt continuous_const (hv.continuous)).mem_nhds hv0] with y hy
      simp only [Pi.mul_apply, zeroAdjustedFunctional_apply, ← hZk]
      field_simp
    have hℓz : zeroAdjustedFunctional L Z k (f z) = 0 := by
      rw [zeroAdjustedFunctional_apply, ← hZk, hz.2, sub_self, mul_zero]
    have hval := mvfderiv_mul hℓd hRv
    rw [hℓz, zero_smul, zero_add] at hval
    intro h0
    have h00 : mvfderiv 𝓘(ℝ, E3) (fun y => ((f y (.inr (.inr (.inr (.inl k))))).fst : ℝ²) 0 /
        (f y (.inr (.inr (.inr (.inl k))))).snd - 2 / 5) z
          (gradFun (scaleMetric ((Zk.radius)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr Zk.radius_pos) 2)
              g) Zk.radial z) = 0 := by
      unfold mvfderiv
      rw [h0]
      rfl
    rw [ContinuousLinearMap.ext fun v => DifferentialGeometry.Analysis.mvfderiv_congr hev v, hval] at h00
    have hRv0 : 0 < Zk.radius /
        (f z (.inr (.inr (.inr (.inl k))))).snd := div_pos hR hv0
    have : 0 < (Zk.radius /
        (f z (.inr (.inr (.inr (.inl k))))).snd) * mvfderiv 𝓘(ℝ, E3)
          (fun y => zeroAdjustedFunctional L Z k (f y)) z
          (gradFun (scaleMetric ((Zk.radius)⁻¹ ^ 2)
            (pow_pos (inv_pos.mpr Zk.radius_pos) 2)
              g) Zk.radial z) :=
      mul_pos hRv0 hpos
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h00
    linarith only [h00, this]

end DifferentialGeometry.Geometry.Collapse
