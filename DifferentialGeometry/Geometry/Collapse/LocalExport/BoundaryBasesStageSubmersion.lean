module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryChainEDerivative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInterfaceBaseSplitting
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortChartFamilyBindings
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortCircleGram

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Analysis
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Hyperbolic
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

section GramBBP

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

local instance instMetricNG
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.N a) :=
  P.instMetricN a

local instance instChartedNG
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (a : X) : ChartedSpace E3 (P.N a) :=
  P.instChartedN a

local instance instMetricCG
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
      U₁ U₂ Ue₁ Ue₂)
    (a : X) : MetricSpace (P.C a) :=
  P.instMetricC a

theorem SlimCentreOn.derivative {β₁ : ℝ} {j : X} (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j)
    {x : X} (hx : dist x j < 91 / 100 * (10 ^ 6 * Δ) * ρ j) :
    ∃ w : TangentSpace 𝓘(ℝ, E3) x, (ρ j)⁻¹ ^ 2 * g.inner x w w = 1 ∧
      3 / 4 < mvfderiv 𝓘(ℝ, E3) c.coord x w := by
  have hr := hρ j
  have hd : (ρ j)⁻¹ * dist x j < 91 / 100 * (10 ^ 6 * Δ) := by
    rw [inv_mul_lt_iff₀ hr]
    linarith
  let P := c.zeroLevelChart
  let iZ := c.instZ
  let hMc : CompleteSpace X := ‹CompleteSpace X›
  let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
  let kR : CompleteSpace X := (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
  obtain ⟨w, hw, hdw⟩ := P.derivative x hd
  refine ⟨w, ?_, hdw⟩
  rw [scaleMetric_inner] at hw
  exact hw

theorem SlimCentreOn.enclosure {β₁ : ℝ} {j : X} (c : SlimCentreOn X g hmetric ρ hρ β₁ Δ σs K j)
    {x : X} (hx : dist x j < 10 ^ 6 * Δ * ρ j) (hc : |c.coord x| ≤ 905 * 10 ^ 3 * Δ) :
    dist x j < 91 / 100 * (10 ^ 6 * Δ) * ρ j := by
  have hr := hρ j
  have hd : (ρ j)⁻¹ * dist x j < 10 ^ 6 * Δ := by
    rw [inv_mul_lt_iff₀ hr]
    linarith
  have h' : (ρ j)⁻¹ * dist x j < 91 / 100 * (10 ^ 6 * Δ) := by
    let P := c.zeroLevelChart
    let iZ := c.instZ
    let hMc : CompleteSpace X := ‹CompleteSpace X›
    let mR : MetricSpace X := mX.rescale (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let bR := radialScaledBundle g (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
      Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ j)⁻¹ ^ 2) (pow_pos (inv_pos.mpr (hρ j)) 2) g).toContinuousRiemannianMetric)
    let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
      radialScaledManifold (m := mX) g hmetric (ρ j)⁻¹ (inv_pos.mpr (hρ j))
    let kR : CompleteSpace X :=
      (mX.rescale_completeSpace_iff (ρ j)⁻¹ (inv_pos.mpr (hρ j))).mpr hMc
    exact P.enclosure x hd hc
  rw [inv_mul_lt_iff₀ hr] at h'
  linarith

end GramBBP

theorem surjective_of_unit_approx {V F : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (A : V →ₗ[ℝ] F)
    (h : ∀ ξ : F, ‖ξ‖ = 1 → ∃ v, ‖A v - ξ‖ < 1) : Surjective A := by
  by_contra hns
  have hne : LinearMap.range A ≠ ⊤ := fun h' => hns (LinearMap.range_eq_top.mp h')
  have hperp : (LinearMap.range A)ᗮ ≠ ⊥ := by
    intro hbot
    exact hne (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨ξ₀, hξ₀K, hξ₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hperp
  have hn0 : ‖ξ₀‖ ≠ 0 := norm_ne_zero_iff.mpr hξ₀
  set ξ : F := ‖ξ₀‖⁻¹ • ξ₀ with hξdef
  have hξ : ‖ξ‖ = 1 := by
    rw [hξdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
  have hξK : ξ ∈ (LinearMap.range A)ᗮ := Submodule.smul_mem _ _ hξ₀K
  obtain ⟨v, hv⟩ := h ξ hξ
  have horth : inner ℝ (A v) ξ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' _ _).mp hξK (A v) (LinearMap.mem_range_self A v)
  have hsq : ‖A v - ξ‖ * ‖A v - ξ‖ = ‖A v‖ * ‖A v‖ + ‖ξ‖ * ‖ξ‖ :=
    norm_sub_sq_eq_norm_sq_add_norm_sq_real horth
  rw [hξ] at hsq
  have h0 : 0 ≤ ‖A v - ξ‖ := norm_nonneg _
  nlinarith [mul_self_nonneg ‖A v‖]

variable {K : ℕ} {A : ℝ → ℝ} {β : ℕ → ℝ}
  {βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ Λz θ : ℝ}
  {W : CompactCarrier.{0}} [ConnectedSpace W.Carrier] {g : SmoothRiemannianMetric W.model W.Carrier}
  {δn : ℝ} {n : ℕ} {B : NearlyCuspidalBoundary W g K δn}
  {oM : ManifoldOrientation 𝓘(ℝ, E3) (W.pieceInterior ⊤) 3}

namespace BoundarySupplyCore

variable (S : BoundarySupplyCore K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
  ζ Λz W g δn n B oM)

def circleKappa (j : S.CircleIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ² :=
  (S.rho j.1)⁻¹ • S.circleVector j

theorem norm_circleKappa_le (j : S.CircleIdx) :
    ‖S.circleKappa j‖ ≤ (S.rho j.1)⁻¹ := by
  have hr := S.rho_pos j.1
  unfold circleKappa
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have h1 : ‖S.circleVector j‖ ≤ 1 := norm_blockVectorCLM_le _
  calc (S.rho j.1)⁻¹ * ‖S.circleVector j‖ ≤ (S.rho j.1)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
    _ = (S.rho j.1)⁻¹ := mul_one _

theorem circleEta_eq_coord (j : S.CircleIdx) :
    S.circleEta j.1 =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       S.family.circle.coord j.1) := by
  funext q
  rw [S.circleEta_eq_circleCoordW, S.circleCoordW_val]

theorem circle_plateau_mem_nhds (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    letI := inducedMetricSpace S.completion.metric
    {q' : W.pieceInterior ⊤ | dist q' j.1 < 200 * S.rho j.1 ∧
      ‖S.circleEta j.1 q'‖ < 6} ∈ 𝓝 q := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hball : ball j.1 (200 * S.rho j.1) ∈ 𝓝 q := isOpen_ball.mem_nhds hq
  have hcont : ContinuousAt (S.circleEta j.1) q := by
    rw [S.circleEta_eq_coord j]
    exact ((S.family.circle.contMDiffOn_coord hj).continuousOn.continuousAt hball)
  have hpre : S.circleEta j.1 ⁻¹' ball 0 6 ∈ 𝓝 q :=
    hcont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; exact hη))
  filter_upwards [hball, hpre] with q' h1 h2
  exact ⟨h1, by simpa [mem_ball_zero_iff] using h2⟩

theorem circleKappa_boundaryOriginalMap_eventuallyEq (j : S.CircleIdx)
    {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    (fun q' : W.pieceInterior ⊤ => S.circleKappa j (S.boundaryOriginalMap q'.val)) =ᶠ[𝓝 q]
      S.circleEta j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  filter_upwards [S.circle_plateau_mem_nhds j hq hη] with q' hq'
  obtain ⟨hd, hη'⟩ := hq'
  have hd' := inv_mul_dist_lt_of_mem_ball (X := W.pieceInterior ⊤)
    (ρ := fun x : W.pieceInterior ⊤ => S.rho x) (S.rho_pos j.1) (mem_ball.mpr hd)
  have hcut : S.family.circle.cutoff j.1 q' = 1 := by
    have h8 : ‖S.family.circle.coord j.1 q'‖ ≤ 8 := by
      rw [← congrFun (S.circleEta_eq_coord j) q']
      linarith
    simp only [CircleFamilyOn.coord, hj, ↓reduceDIte] at h8
    exact S.family.circle.cutoff_eq_one j.1 hj q' hd' h8
  have hblk := (S.circleBlock_boundaryOriginalMap j q'.val).1
  rw [S.circleCutoffW_val, S.circleCoordW_val, hcut, mul_one] at hblk
  have hr := S.rho_pos j.1
  change (S.rho j.1)⁻¹ • S.circleVector j (S.boundaryOriginalMap q'.val) = _
  rw [hblk, smul_smul, inv_mul_cancel₀ hr.ne', one_smul,
    congrFun (S.circleEta_eq_coord j) q']

theorem four_le_distanceToBoundary_of_circle_plateau (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) (j : S.CircleIdx)
    {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hne : (.inl j : S.IntTag) ≠ S.scaleTag := by simp [scaleTag]
  have hd' := inv_mul_dist_lt_of_mem_ball (X := W.pieceInterior ⊤)
    (ρ := fun x : W.pieceInterior ⊤ => S.rho x) (S.rho_pos j.1) (mem_ball.mpr hq)
  have hcut : S.family.circle.cutoff j.1 q = 1 := by
    have h8 : ‖S.family.circle.coord j.1 q‖ ≤ 8 := by
      rw [← congrFun (S.circleEta_eq_coord j) q]
      linarith
    simp only [CircleFamilyOn.coord, hj, ↓reduceDIte] at h8
    exact S.family.circle.cutoff_eq_one j.1 hj q hd' h8
  have hslot : S.boundaryOriginalMap q.val (Sum.inl (.inl j)) =
      S.interiorMapOn q (.inl j) := by
    change S.intSlotW (.inl j) q.val = _
    simp only [intSlotW, hne, ↓reduceIte]
    exact Subtype.val_injective.extend_apply _ _ q
  have hmk := (S.circleBlock_boundaryOriginalMap j q.val).2
  rw [S.circleCutoffW_val, hcut, mul_one] at hmk
  have hnz : S.interiorMapOn q (.inl j) ≠ 0 := by
    intro h0
    have h1 : S.circleMarker j (S.boundaryOriginalMap q.val) = 0 := by
      change (S.boundaryOriginalMap q.val (Sum.inl (.inl j))).snd = 0
      rw [hslot, h0]
      rfl
    rw [hmk] at h1
    exact (S.rho_pos j.1).ne' h1
  exact (S.four_lt_distanceToBoundary_of_mem_tsupport_slot hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hne
    (subset_tsupport _ hnz)).le

theorem circleEta_eq_cgpCircleCoord (j : S.CircleIdx) :
    letI := inducedMetricSpace S.completion.metric
    letI := S.completion.complete
    S.circleEta j.1 = circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn j.1
      ((Set.Finite.mem_toFinset _).mp j.2) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  funext q
  simp only [circleEta, hj, ↓reduceDIte]
  rfl

def slimKappa (j : S.SlimIdx) :
    BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] ℝ :=
  (S.rho j.1)⁻¹ • ((EuclideanSpace.proj (0 : Fin 2)).comp (S.slimVector j))

theorem norm_slimKappa_le (j : S.SlimIdx) : ‖S.slimKappa j‖ ≤ (S.rho j.1)⁻¹ := by
  have hr := S.rho_pos j.1
  unfold slimKappa
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  have h1 : ‖(EuclideanSpace.proj (0 : Fin 2)).comp (S.slimVector j)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul, ContinuousLinearMap.comp_apply]
    refine (PiLp.norm_apply_le (S.slimVector j y) 0).trans ?_
    exact (S.slimVector j).le_opNorm y |>.trans (by
      have h2 : ‖S.slimVector j‖ ≤ 1 := norm_blockVectorCLM_le _
      nlinarith [norm_nonneg y])
  calc (S.rho j.1)⁻¹ * ‖(EuclideanSpace.proj (0 : Fin 2)).comp (S.slimVector j)‖
      ≤ (S.rho j.1)⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hr).le
    _ = (S.rho j.1)⁻¹ := mul_one _

theorem slimEta_eq_coord_fun (j : S.SlimIdx) :
    S.slimEta j.1 =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       (S.family.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord) :=
  funext (S.slimEta_eq_coord j)

theorem slim_plateau_mem_nhds (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) :
    letI := inducedMetricSpace S.completion.metric
    {q' : W.pieceInterior ⊤ | dist q' j.1 < 1000000 * Δ * S.rho j.1 ∧
      |S.slimEta j.1 q'| < 6 * (10 ^ 5 * Δ)} ∈ 𝓝 q := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hball : ball j.1 (1000000 * Δ * S.rho j.1) ∈ 𝓝 q := isOpen_ball.mem_nhds hq
  have hball' : ball j.1 (10 ^ 6 * Δ * S.rho j.1) ∈ 𝓝 q := by
    have : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [this]
    exact hball
  have hcont : ContinuousAt (S.slimEta j.1) q := by
    rw [S.slimEta_eq_coord_fun j]
    exact ((S.family.slim.centre j.1 _).contMDiffOn_coord.continuousOn.continuousAt hball')
  have hpre : S.slimEta j.1 ⁻¹' {t | |t| < 6 * (10 ^ 5 * Δ)} ∈ 𝓝 q :=
    hcont.preimage_mem_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds hη)
  filter_upwards [hball, hpre] with q' h1 h2
  exact ⟨h1, h2⟩

theorem slim_cutoff_eq_one (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) (hΔ : 0 ≤ Δ) :
    S.slimCutoffW j q.val = 1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  rw [S.slimCutoffW_val, S.family.slim.cutoff_eq_centre_cutoff_of_mem hj]
  refine (S.family.slim.centre j.1 hj).cutoff_eq_one_of_abs_coord_le ?_ ?_
  · rw [mem_ball]
    convert hq using 2
    norm_num
  · rw [← S.slimEta_eq_coord j q]
    have : 6 * (10 ^ 5 * Δ) ≤ 8 * 10 ^ 5 * Δ := by nlinarith
    linarith

theorem slimKappa_boundaryOriginalMap_eventuallyEq (j : S.SlimIdx)
    {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) (hΔ : 0 ≤ Δ) :
    (fun q' : W.pieceInterior ⊤ => S.slimKappa j (S.boundaryOriginalMap q'.val)) =ᶠ[𝓝 q]
      S.slimEta j.1 := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  filter_upwards [S.slim_plateau_mem_nhds j hq hη] with q' hq'
  have hcut := S.slim_cutoff_eq_one j hq'.1 hq'.2 hΔ
  have hblk := (S.slimBlock_boundaryOriginalMap j q'.val).1
  rw [hcut, mul_one, S.slimCoordW_val] at hblk
  have hr := S.rho_pos j.1
  change (S.rho j.1)⁻¹ • (EuclideanSpace.proj (0 : Fin 2)) (S.slimVector j
    (S.boundaryOriginalMap q'.val)) = _
  rw [hblk, map_smul, planeAxis_apply, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    S.slimEta_eq_coord j q']
  have hp : (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ)
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 1 := by simp
  rw [hp]
  field_simp

theorem four_le_distanceToBoundary_of_slim_plateau (hΛ : 0 ≤ Λ) (hΔ : 0 < Δ)
    (hμ : μ ≤ 1 / 100) (hτ : τ ≤ 1 / 100) (hΔΛ : 100 * Δ * Λ ≤ 1 / 100) (hV : 0 ≤ V)
    (hβ1 : 0 < β 1) (hb : 0 < b) (he : e ≤ 1 / 10) (j : S.SlimIdx)
    {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) :
    ENNReal.ofReal 4 ≤ distanceToBoundary W g q.val := by
  have hne : (.inr (.inl j) : S.IntTag) ≠ S.scaleTag := by simp [scaleTag]
  have hcut := S.slim_cutoff_eq_one j hq hη hΔ.le
  have hslot : S.boundaryOriginalMap q.val (Sum.inl (.inr (.inl j))) =
      S.interiorMapOn q (.inr (.inl j)) := by
    change S.intSlotW (.inr (.inl j)) q.val = _
    simp only [intSlotW, hne, ↓reduceIte]
    exact Subtype.val_injective.extend_apply _ _ q
  have hmk := (S.slimBlock_boundaryOriginalMap j q.val).2
  rw [hcut, mul_one] at hmk
  have hnz : S.interiorMapOn q (.inr (.inl j)) ≠ 0 := by
    intro h0
    have h1 : S.slimMarker j (S.boundaryOriginalMap q.val) = 0 := by
      change (S.boundaryOriginalMap q.val (Sum.inl (.inr (.inl j)))).snd = 0
      rw [hslot, h0]
      rfl
    rw [hmk] at h1
    exact (S.rho_pos j.1).ne' h1
  exact (S.four_lt_distanceToBoundary_of_mem_tsupport_slot hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he hne
    (subset_tsupport _ hnz)).le

theorem slim_derivative_lower (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) (hΔ : 0 ≤ Δ) :
    ∃ u : TangentSpace (𝓡 3) q, (S.rho j.1)⁻¹ ^ 2 * S.completion.metric.inner q u u = 1 ∧
      3 / 4 < mvfderiv (𝓡 3) (S.slimEta j.1) q u := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  have hq' : dist q j.1 < 10 ^ 6 * Δ * S.rho j.1 := by
    have : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [this]
    exact hq
  have hc : |(S.family.slim.centre j.1 hj).coord q| ≤ 905 * 10 ^ 3 * Δ := by
    rw [← S.slimEta_eq_coord j q]
    have : 6 * (10 ^ 5 * Δ) ≤ 905 * 10 ^ 3 * Δ := by nlinarith
    linarith
  have hin := (S.family.slim.centre j.1 hj).enclosure hq' hc
  obtain ⟨u, hu1, hu2⟩ := (S.family.slim.centre j.1 hj).derivative hin
  refine ⟨u, hu1, ?_⟩
  rw [S.slimEta_eq_coord_fun j]
  exact hu2

end BoundarySupplyCore

theorem kappa_error {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : H →L[ℝ] F) (L : Submodule ℝ H)
    [L.HasOrthogonalProjection] (Da : H →L[ℝ] H) {Ξ k : ℝ} (hk : ‖κ‖ ≤ k)
    (hD : ‖Da - L.starProjection‖ ≤ Ξ) (w : H) :
    ‖κ (Da w) - κ w‖ ≤ k * (Ξ * ‖w‖ + ‖Lᗮ.starProjection w‖) := by
  have hw : L.starProjection w + Lᗮ.starProjection w = w := by
    have h := congrArg (fun T : H →L[ℝ] H => T w)
      L.id_eq_sum_starProjection_self_orthogonalComplement
    simp only [ContinuousLinearMap.id_apply, add_apply] at h
    exact h.symm
  have hsplit : Da w - w = (Da - L.starProjection) w - Lᗮ.starProjection w := by
    calc Da w - w = Da w - (L.starProjection w + Lᗮ.starProjection w) := by rw [hw]
      _ = (Da - L.starProjection) w - Lᗮ.starProjection w := by
        rw [sub_apply]
        abel
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk
  rw [← map_sub, hsplit]
  calc ‖κ ((Da - L.starProjection) w - Lᗮ.starProjection w)‖
      ≤ ‖κ‖ * ‖(Da - L.starProjection) w - Lᗮ.starProjection w‖ := κ.le_opNorm _
    _ ≤ k * (Ξ * ‖w‖ + ‖Lᗮ.starProjection w‖) := by
      refine mul_le_mul hk ?_ (norm_nonneg _) hk0
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      exact ((Da - L.starProjection).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg w))

theorem kappa_error_gen {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : H →L[ℝ] F) (L : Submodule ℝ H)
    [L.HasOrthogonalProjection] (P : H →L[ℝ] H) (hP : ∀ u, ‖P u‖ ≤ ‖u‖) (Da : H →L[ℝ] H)
    {Ξ k : ℝ} (hk : ‖κ‖ ≤ k) (hD : ‖Da - L.starProjection‖ ≤ Ξ) (a b : H) :
    ‖κ (Da (P a)) - κ (P b)‖ ≤ k * (Ξ * ‖a‖ + ‖a - b‖ + ‖Lᗮ.starProjection (P b)‖) := by
  have hw : L.starProjection (P b) + Lᗮ.starProjection (P b) = P b := by
    have h := congrArg (fun T : H →L[ℝ] H => T (P b))
      L.id_eq_sum_starProjection_self_orthogonalComplement
    simp only [ContinuousLinearMap.id_apply, add_apply] at h
    exact h.symm
  have hsplit : Da (P a) - P b = ((Da - L.starProjection) (P a) +
      L.starProjection (P a - P b)) - Lᗮ.starProjection (P b) := by
    calc Da (P a) - P b = Da (P a) - (L.starProjection (P b) + Lᗮ.starProjection (P b)) := by
          rw [hw]
      _ = ((Da - L.starProjection) (P a) + L.starProjection (P a - P b)) -
          Lᗮ.starProjection (P b) := by
        rw [sub_apply, map_sub]
        abel
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk
  have h1 : ‖(Da - L.starProjection) (P a)‖ ≤ Ξ * ‖a‖ :=
    ((Da - L.starProjection).le_opNorm _).trans (mul_le_mul hD (hP a) (norm_nonneg _)
      ((norm_nonneg _).trans hD))
  have h2 : ‖L.starProjection (P a - P b)‖ ≤ ‖a - b‖ := by
    refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
    rw [← map_sub]
    exact hP _
  rw [← map_sub, hsplit]
  calc ‖κ (((Da - L.starProjection) (P a) + L.starProjection (P a - P b)) -
        Lᗮ.starProjection (P b))‖
      ≤ ‖κ‖ * ‖((Da - L.starProjection) (P a) + L.starProjection (P a - P b)) -
          Lᗮ.starProjection (P b)‖ := κ.le_opNorm _
    _ ≤ k * (Ξ * ‖a‖ + ‖a - b‖ + ‖Lᗮ.starProjection (P b)‖) := by
      refine mul_le_mul hk ?_ (norm_nonneg _) hk0
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem starProjection_adjustmentMap_of_apply_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (a : H → H)
    (ψ : H → ℝ) (y : H) (hψ : ψ y = 1) :
    Q.starProjection (adjustmentMap Q (fun z => Q.starProjection (a z)) ψ y) =
      Q.starProjection (a (Q.starProjection y)) := by
  have hid : ∀ z, Q.starProjection (Q.starProjection z) = Q.starProjection z := fun z =>
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  rw [adjustmentMap_apply, hψ, one_smul, map_add, map_sub, hid, hid]
  abel

theorem surjective_of_apply_ne_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] ℝ) {v : V} (hv : A v ≠ 0) : Surjective A := fun y =>
  ⟨(y / A v) • v, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩

theorem stageProj_zero (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ
    γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    (actualSlots S).stageProj 0 y = y := by
  have h : (actualSlots S).stageTagsAug 0 = Finset.univ := by
    change (S.stageTags 0).disjSum Finset.univ = Finset.univ
    change (Finset.univ : Finset S.IntTag).disjSum Finset.univ = Finset.univ
    exact Finset.univ_disjSum_univ
  change blockRestrict ((actualSlots S).stageTagsAug 0) y = y
  rw [h, blockRestrict_univ]
  rfl

theorem stageQ_zero_starProjection (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε
    γc βc Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    ((actualSlots S).stageQ 0).starProjection y = y :=
  (DFunLike.congr_fun (stageQ_starProjection (Φ := actualSlots S) 0) y).trans
    (DifferentialGeometry.Geometry.Collapse.stageProj_zero S y)

theorem adjustmentMap_of_one_of_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (Q : Submodule ℝ H) [Q.HasOrthogonalProjection] (a : H → H) (ψ : H → ℝ) (x : H)
    (hQ : ∀ y, Q.starProjection y = y) (hψ : ψ x = 1) :
    adjustmentMap Q (fun y => Q.starProjection (a y)) ψ x = a x := by
  rw [adjustmentMap_apply, hψ, one_smul, hQ, hQ]
  abel

theorem blockVector_stageProj (S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc
    Lmax τ γ δ εr e T V vs ζ Λz θ W g δn n B oM) (st : Fin 3) {t : S.IntTag}
    (ht : t ∈ S.stageTags st)
    (y : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count)) :
    blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) (Sum.inl t)
        ((actualSlots S).stageProj st y) =
      blockVectorCLM (V := fun _ : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count => ℝ²) (Sum.inl t)
        y := by
  have hiff : (Sum.inl t : S.IntTag ⊕ Fin S.boundaryCollar.cusp.count) ∈
      (actualSlots S).stageTagsAug st := Finset.inl_mem_disjSum.mpr ht
  simp only [blockVectorCLM_apply, BoundaryInteriorSlots.stageProj, blockRestrict_apply, hiff,
    ite_true]

namespace BoundaryStageChainWithBounds

variable {S : BoundarySupply K A β βd εN Λ w Δ σs σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs ζ
  Λz θ W g δn n B oM} {Γ Sg eg : Fin 3 → ℝ}
  {DP : BoundaryAugmentedPlaneModel S (actualSlots S) Γ Sg eg} {Kj : ℕ}
  {Ξ c cw : Fin 3 → ℝ} {bcut bder κ cadj : ℝ}
  (C : BoundaryStageChainWithBounds DP Kj Ξ c cw bcut bder κ cadj)

theorem native_zero_eventuallyEq (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    (fun q' : W.pieceInterior ⊤ => C.toChain.nativeStageMap 0 q'.val) =ᶠ[𝓝 q]
      fun q' => (C.toChain.slot 0).map (S.boundaryOriginalMap q'.val) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  filter_upwards [S.circle_plateau_mem_nhds j hq hη] with q' hq'
  have hψ : (actualSlots S).cutoff 0 (S.boundaryOriginalMap q'.val) = 1 :=
    C.toChain.cutoff_bindings.1.2.2.1 q' ⟨j.1, hj, hq'.1, hq'.2⟩
  have e1 : C.toChain.nativeStageMap 0 q'.val = C.toChain.g₁ q'.val := by
    simp only [BoundaryStageChain.nativeStageMap]
    rw [DifferentialGeometry.Geometry.Collapse.stageProj_zero]
    rfl
  have e3 : (actualSlots S).adjust 0 (C.toChain.slot 0).map
      (S.boundaryOriginalMap q'.val) = (C.toChain.slot 0).map (S.boundaryOriginalMap q'.val) :=
    adjustmentMap_of_one_of_top _ _ _ _ (stageQ_zero_starProjection S) hψ
  exact e1.trans ((C.toChain.g₁_apply_of_augmentedPlane q'.val).trans e3)

theorem circle_plateau_mem_core (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) : q ∈ (actualSlots S).stageCore 0 := by
  rw [actualSlots_stageCore]
  exact Set.mem_biUnion (x := (.inl j : S.MarkerIdx)) rfl ⟨hq, hη.le.trans (by norm_num)⟩

include C in
theorem circle_native_deriv_close (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) (v : TangentSpace W.model q.val) :
    ‖S.circleKappa j (fderiv ℝ (C.toChain.slot 0).map (S.boundaryOriginalMap q.val)
        (mvfderiv W.model S.boundaryOriginalMap q.val v)) -
      S.circleKappa j (mvfderiv W.model S.boundaryOriginalMap q.val v)‖ ≤
      (S.rho j.1)⁻¹ * ((Ξ 0 * bder + eg 0) * Real.sqrt (g.inner q.val v v)) := by
  have hcore := circle_plateau_mem_core j hq hη
  have hx : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud 0 := ⟨q, hcore, rfl⟩
  have hΞ := (C.toChain.numbers.1 0).1
  have hsg := (C.toChain.numbers.1 0).2.1
  have hr := (stageRadius_bounds DP hsg.le hcore).1
  have hρq := S.rho_pos q.val
  have h0 : dist (S.boundaryOriginalMap q.val)
      ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val)) = 0 :=
    dist_eq_zero.mpr (DifferentialGeometry.Geometry.Collapse.stageProj_zero S _).symm
  have hball : S.boundaryOriginalMap q.val ∈ ball ((actualSlots S).stageProj 0
      (S.boundaryOriginalMap q.val)) (DP.stageRadius 0 (Sg 0)
        ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))) := by
    rw [mem_ball, h0]
    have : 0 < 3 / 5 * (Sg 0 * S.rho q.val) := by positivity
    linarith
  have hD := (C.toChain.slot 0).map_deriv hx hball
  have hn : ‖(DP.stagePlane 0 ((actualSlots S).stageProj 0
      (S.boundaryOriginalMap q.val)))ᗮ.starProjection
        (mvfderiv W.model S.boundaryOriginalMap q.val v)‖ ≤
      eg 0 * Real.sqrt (g.inner q.val v v) :=
    (congrArg (fun u => ‖(DP.stagePlane 0 ((actualSlots S).stageProj 0
      (S.boundaryOriginalMap q.val)))ᗮ.starProjection u‖)
      (DifferentialGeometry.Geometry.Collapse.stageProj_zero S (mvfderiv W.model S.boundaryOriginalMap q.val v))).symm.trans_le
      (DP.normal 0 _ hx q rfl v)
  have hder := C.deriv_bound q.val v
  have hk := kappa_error (S.circleKappa j)
    (DP.stagePlane 0 ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val)))
    (fderiv ℝ (C.toChain.slot 0).map (S.boundaryOriginalMap q.val))
    (S.norm_circleKappa_le j) hD (mvfderiv W.model S.boundaryOriginalMap q.val v)
  refine hk.trans (mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr (S.rho_pos j.1)).le)
  have h1 := mul_le_mul_of_nonneg_left hder hΞ.le
  calc Ξ 0 * ‖mvfderiv W.model S.boundaryOriginalMap q.val v‖ +
        ‖(DP.stagePlane 0 ((actualSlots S).stageProj 0
          (S.boundaryOriginalMap q.val)))ᗮ.starProjection
          (mvfderiv W.model S.boundaryOriginalMap q.val v)‖
      ≤ Ξ 0 * (bder * Real.sqrt (g.inner q.val v v)) + eg 0 * Real.sqrt (g.inner q.val v v) :=
        add_le_add h1 hn
    _ = (Ξ 0 * bder + eg 0) * Real.sqrt (g.inner q.val v v) := by ring

theorem circle_native_mvfderiv (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) (u : TangentSpace (𝓡 3) q) :
    mvfderiv W.model (fun p => S.circleKappa j (C.toChain.nativeStageMap 0 p)) q.val
        (mfderiv (𝓡 3) W.model Subtype.val q u) =
      S.circleKappa j (fderiv ℝ (C.toChain.slot 0).map (S.boundaryOriginalMap q.val)
        (mvfderiv W.model S.boundaryOriginalMap q.val
          (mfderiv (𝓡 3) W.model Subtype.val q u))) := by
  have hcore := circle_plateau_mem_core j hq hη
  have hx : (actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud 0 := ⟨q, hcore, rfl⟩
  have hsg := (C.toChain.numbers.1 0).2.1
  have hr := (stageRadius_bounds DP hsg.le hcore).1
  have hρq := S.rho_pos q.val
  have h0 : dist (S.boundaryOriginalMap q.val)
      ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val)) = 0 :=
    dist_eq_zero.mpr (DifferentialGeometry.Geometry.Collapse.stageProj_zero S _).symm
  have hball : S.boundaryOriginalMap q.val ∈ ball ((actualSlots S).stageProj 0
      (S.boundaryOriginalMap q.val)) (DP.stageRadius 0 (Sg 0)
        ((actualSlots S).stageProj 0 (S.boundaryOriginalMap q.val))) := by
    rw [mem_ball, h0]
    have : 0 < 3 / 5 * (Sg 0 * S.rho q.val) := by positivity
    linarith
  have hmap : DifferentiableAt ℝ (C.toChain.slot 0).map (S.boundaryOriginalMap q.val) :=
    ((C.toChain.slot 0).map_contDiffAt hx hball).differentiableAt (by simp)
  have hFd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      S.boundaryOriginalMap q.val :=
    ((C.stage_smooth 0) q.val).mdifferentiableAt (by simp)
  have hFv : MDifferentiableAt (𝓡 3)
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (fun q' : W.pieceInterior ⊤ => S.boundaryOriginalMap q'.val) q :=
    hFd.comp q (mdifferentiableAt_val W q)
  have h1d : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (C.toChain.stage 1) q.val :=
    ((C.stage_smooth 1) q.val).mdifferentiableAt (by simp)
  have hhd : MDifferentiableAt W.model 𝓘(ℝ, ℝ²)
      (fun p => S.circleKappa j (C.toChain.nativeStageMap 0 p)) q.val :=
    ((S.circleKappa j).comp ((actualSlots S).stageProj 0)).differentiableAt
      |>.comp_mdifferentiableAt h1d
  have hev : (fun q' : W.pieceInterior ⊤ =>
      S.circleKappa j (C.toChain.nativeStageMap 0 q'.val)) =ᶠ[𝓝 q]
      fun q' => S.circleKappa j ((C.toChain.slot 0).map (S.boundaryOriginalMap q'.val)) :=
    (C.native_zero_eventuallyEq j hq hη).fun_comp (S.circleKappa j)
  have hin : MDifferentiableAt (𝓡 3)
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (fun q' : W.pieceInterior ⊤ => (C.toChain.slot 0).map (S.boundaryOriginalMap q'.val)) q :=
    DifferentiableAt.comp_mdifferentiableAt (g := (C.toChain.slot 0).map)
      (f := fun q' : W.pieceInterior ⊤ => S.boundaryOriginalMap q'.val) hmap hFv
  have e1 := mvfderiv_comp_val W _ q hhd u
  have e2 := mvfderiv_apply_congr_of_eventuallyEq hev u
  have e3 := mvfderiv_clm_comp_BDFB (S.circleKappa j) hin u
  have e4 := mvfderiv_comp_apply_of_differentiableAt hFv hmap u
  have e5 := mvfderiv_comp_val W _ q hFd u
  exact e1.symm.trans (e2.trans (e3.trans (congrArg (S.circleKappa j)
    (e4.trans (congrArg (fderiv ℝ (C.toChain.slot 0).map (S.boundaryOriginalMap q.val)) e5)))))

include C in
theorem circleKappa_mvfderiv_eq (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) (u : TangentSpace (𝓡 3) q) :
    S.circleKappa j (mvfderiv W.model S.boundaryOriginalMap q.val
        (mfderiv (𝓡 3) W.model Subtype.val q u)) =
      (letI := inducedMetricSpace S.completion.metric
       letI := S.completion.complete
       mvfderiv (𝓡 3) (circleCoord S.family.toLocalChartFamilyWithEdgeFamilyOn j.1
        ((Set.Finite.mem_toFinset _).mp j.2)) q u) := by
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hFd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      S.boundaryOriginalMap q.val :=
    ((C.stage_smooth 0) q.val).mdifferentiableAt (by simp)
  have hFv : MDifferentiableAt (𝓡 3)
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (fun q' : W.pieceInterior ⊤ => S.boundaryOriginalMap q'.val) q :=
    hFd.comp q (mdifferentiableAt_val W q)
  have f1 := mvfderiv_comp_val W _ q hFd u
  have f2 := mvfderiv_clm_comp_BDFB (S.circleKappa j) hFv u
  have f3 := mvfderiv_apply_congr_of_eventuallyEq (S.circleKappa_boundaryOriginalMap_eventuallyEq j hq hη) u
  have f4 := congrArg (fun f => mvfderiv (𝓡 3) f q u) (S.circleEta_eq_cgpCircleCoord j)
  exact (congrArg (S.circleKappa j) f1).symm.trans (f2.symm.trans (f3.trans f4))

theorem stage_submersion_circle (hβ2 : β 2 ≤ 1 / 10000000) (hγ : γ ≤ 1 / 2)
    (j : S.CircleIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric; dist q j.1 < 200 * S.rho j.1)
    (hη : ‖S.circleEta j.1 q‖ < 6) :
    Surjective (mfderiv W.model 𝓘(ℝ, ℝ²)
      (fun p => S.circleKappa j (C.toChain.nativeStageMap 0 p)) q.val) := by
  obtain ⟨hΛ, hΔ, hμ, hτ, hΔΛ, hV, hβ1, hb, he, -⟩ := C.std
  let _ := inducedMetricSpace S.completion.metric
  let _ := S.completion.complete
  have hj : j.1 ∈ S.family.circle.centres := (Set.Finite.mem_toFinset _).mp j.2
  have hD4 := S.four_le_distanceToBoundary_of_circle_plateau hΛ hΔ hμ hτ hΔΛ hV hβ1 hb he j
    hq hη
  have heq : ∀ y : W.pieceInterior ⊤, ENNReal.ofReal 4 ≤ distanceToBoundary W g y →
      S.completion.metric.inner y = (pieceInteriorMetric W g ⊤).inner y := fun y hy =>
    S.completion.inner_eq_on_agree y (S.completion.far_subset_agree hy)
  have hN := C.toChain.numbers
  have hΞ := (hN.1 0).1
  have hsg := (hN.1 0).2.1
  have hbcut := C.bcut_nonneg q.val
  have hbder := C.bder_nonneg q.val
  have hnum : Ξ 0 * bder + eg 0 < 1 / 512 := by
    have h1 : 0 ≤ 5 / 3 * Ξ 0 * Sg 0 * bcut * bder := by positivity
    linarith [hN.2.2.1, hN.2.2.2.1]
  have hr := S.rho_pos j.1
  have key : ∀ ξ : ℝ², ‖ξ‖ = 1 → ∃ v, ‖mvfderiv W.model
      (fun p => S.circleKappa j (C.toChain.nativeStageMap 0 p)) q.val v - ξ‖ < 1 := by
    intro ξ hξ
    obtain ⟨u, hu1, hu2⟩ := circleAdapted_gram_lower_local S.family.toLocalChartFamilyWithEdgeFamilyOn hβ2 hj hq ξ hξ
    refine ⟨mfderiv (𝓡 3) W.model Subtype.val q u, ?_⟩
    have hgv := inner_mfderiv_val W g S.completion.metric heq q hD4 u u
    have hI : S.completion.metric.inner q u u = S.rho j.1 ^ 2 := by
      have hu1' : (S.rho j.1)⁻¹ ^ 2 * S.completion.metric.inner q u u = 1 := hu1
      field_simp at hu1'
      linarith
    have hsq : Real.sqrt (g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
        (mfderiv (𝓡 3) W.model Subtype.val q u)) = S.rho j.1 := by
      rw [hgv, hI, Real.sqrt_sq hr.le]
    have hcl := C.circle_native_deriv_close j hq hη (mfderiv (𝓡 3) W.model Subtype.val q u)
    have hcl' := hcl.trans (le_of_eq (show (S.rho j.1)⁻¹ * ((Ξ 0 * bder + eg 0) *
        Real.sqrt (g.inner q.val (mfderiv (𝓡 3) W.model Subtype.val q u)
          (mfderiv (𝓡 3) W.model Subtype.val q u))) = Ξ 0 * bder + eg 0 by
      rw [hsq]; field_simp))
    rw [C.circle_native_mvfderiv j hq hη u]
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (S.circleKappa j
          (mvfderiv W.model S.boundaryOriginalMap q.val
            (mfderiv (𝓡 3) W.model Subtype.val q u))) ξ
      _ < (Ξ 0 * bder + eg 0) + (γ + β 2) := by
        refine add_lt_add_of_le_of_lt hcl' ?_
        rw [C.circleKappa_mvfderiv_eq j hq hη u]
        exact hu2
      _ ≤ 1 := by linarith
  exact surjective_of_unit_approx ((mvfderiv W.model
    (fun p => S.circleKappa j (C.toChain.nativeStageMap 0 p)) q.val :
      TangentSpace W.model q.val →L[ℝ] ℝ²) : TangentSpace W.model q.val →ₗ[ℝ] ℝ²) key

theorem native_eventuallyEq (st : Fin 3) {q : W.pieceInterior ⊤}
    {U : Set (W.pieceInterior ⊤)} (hU : U ∈ 𝓝 q)
    (hψ : ∀ q' ∈ U, (actualSlots S).cutoff st (C.toChain.stage st.castSucc q'.val) = 1) :
    (fun q' : W.pieceInterior ⊤ => C.toChain.nativeStageMap st q'.val) =ᶠ[𝓝 q]
      fun q' => (actualSlots S).stageProj st ((C.toChain.slot st).map
        ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q'.val))) := by
  filter_upwards [hU] with q' hq'
  have hπ : ∀ y, ((actualSlots S).stageQ st).starProjection y =
      (actualSlots S).stageProj st y := fun y =>
    DFunLike.congr_fun (stageQ_starProjection (Φ := actualSlots S) st) y
  have e1 : C.toChain.nativeStageMap st q'.val = (actualSlots S).stageProj st
      ((actualSlots S).adjust st (C.toChain.slot st).map
        (C.toChain.stage st.castSucc q'.val)) :=
    congrArg ((actualSlots S).stageProj st) (C.toChain.stage_succ_eq st q'.val)
  have e2 := starProjection_adjustmentMap_of_apply_eq_one ((actualSlots S).stageQ st)
    (C.toChain.slot st).map ((actualSlots S).cutoff st)
    (C.toChain.stage st.castSucc q'.val) (hψ q' hq')
  exact e1.trans ((hπ _).symm.trans (e2.trans ((hπ _).trans
    (congrArg (fun y => (actualSlots S).stageProj st ((C.toChain.slot st).map y))
      (hπ _)))))

theorem native_mvfderiv (st : Fin 3) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] F)
    (hκ : ∀ y, κ ((actualSlots S).stageProj st y) = κ y) {q : W.pieceInterior ⊤}
    {U : Set (W.pieceInterior ⊤)} (hU : U ∈ 𝓝 q)
    (hψ : ∀ q' ∈ U, (actualSlots S).cutoff st (C.toChain.stage st.castSucc q'.val) = 1)
    (hda : DifferentiableAt ℝ (C.toChain.slot st).map
      ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val)))
    (u : TangentSpace (𝓡 3) q) :
    mvfderiv W.model (fun p => κ (C.toChain.nativeStageMap st p)) q.val
        (mfderiv (𝓡 3) W.model Subtype.val q u) =
      κ (fderiv ℝ (C.toChain.slot st).map
          ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val))
        ((actualSlots S).stageProj st (mvfderiv W.model (C.toChain.stage st.castSucc)
          q.val (mfderiv (𝓡 3) W.model Subtype.val q u)))) := by
  have hgd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (C.toChain.stage st.castSucc) q.val :=
    ((C.stage_smooth st.castSucc) q.val).mdifferentiableAt (by simp)
  have hgv : MDifferentiableAt (𝓡 3)
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (fun q' : W.pieceInterior ⊤ => C.toChain.stage st.castSucc q'.val) q :=
    hgd.comp q (mdifferentiableAt_val W q)
  have hsd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (C.toChain.stage st.succ) q.val :=
    ((C.stage_smooth st.succ) q.val).mdifferentiableAt (by simp)
  have hhd : MDifferentiableAt W.model 𝓘(ℝ, F)
      (fun p => κ (C.toChain.nativeStageMap st p)) q.val :=
    DifferentiableAt.comp_mdifferentiableAt (g := κ.comp ((actualSlots S).stageProj st))
      (f := C.toChain.stage st.succ) (κ.comp _).differentiableAt hsd
  have hev := (C.native_eventuallyEq st hU hψ).fun_comp κ
  have hΨ : HasFDerivAt (fun y => κ ((actualSlots S).stageProj st
      ((C.toChain.slot st).map ((actualSlots S).stageProj st y))))
      ((κ.comp ((actualSlots S).stageProj st)).comp
        ((fderiv ℝ (C.toChain.slot st).map ((actualSlots S).stageProj st
          (C.toChain.stage st.castSucc q.val))).comp ((actualSlots S).stageProj st)))
      (C.toChain.stage st.castSucc q.val) :=
    (κ.comp ((actualSlots S).stageProj st)).hasFDerivAt.comp _
      (hda.hasFDerivAt.comp _ ((actualSlots S).stageProj st).hasFDerivAt)
  have e1 := mvfderiv_comp_val W _ q hhd u
  have e2 := mvfderiv_apply_congr_of_eventuallyEq hev u
  have e3 := mvfderiv_comp_apply_of_differentiableAt hgv hΨ.differentiableAt u
  have e5 := mvfderiv_comp_val W _ q hgd u
  have e4 := hΨ.fderiv
  have e6 : fderiv ℝ (fun y => κ ((actualSlots S).stageProj st
      ((C.toChain.slot st).map ((actualSlots S).stageProj st y))))
      (C.toChain.stage st.castSucc q.val)
      (mvfderiv (𝓡 3) (fun q' : W.pieceInterior ⊤ => C.toChain.stage st.castSucc q'.val) q u) =
      κ ((actualSlots S).stageProj st (fderiv ℝ (C.toChain.slot st).map
          ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val))
        ((actualSlots S).stageProj st (mvfderiv W.model (C.toChain.stage st.castSucc)
          q.val (mfderiv (𝓡 3) W.model Subtype.val q u))))) := by
    rw [e4, e5]
    rfl
  exact e1.symm.trans (e2.trans (e3.trans (e6.trans (hκ _))))

theorem stage_tube (st : Fin 3) {q : W.pieceInterior ⊤}
    (hcore : q ∈ (actualSlots S).stageCore st) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : E ≤ 3 * Sg st / 10)
    (hyv : ‖C.toChain.stage st.castSucc q.val - S.boundaryOriginalMap q.val‖ ≤ E * S.rho q.val) :
    (actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val) ∈
      ball ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
        (DP.stageRadius st (Sg st)
          ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))) := by
  have hΞ := (C.toChain.numbers.1 st).1
  have hsg := (C.toChain.numbers.1 st).2.1
  obtain ⟨-, hball, -⟩ := deriv_step_tube DP hΞ.le hsg (C.toChain.stage st.castSucc q.val)
    q hcore hE0 hE hyv
  have hπ : ((actualSlots S).stageQ st).starProjection
      (C.toChain.stage st.castSucc q.val) =
      (actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val) :=
    DFunLike.congr_fun (stageQ_starProjection (Φ := actualSlots S) st) _
  exact mem_ball.mpr ((congrArg (fun z => dist z ((actualSlots S).stageProj st
    (S.boundaryOriginalMap q.val))) hπ).symm.trans_lt (mem_ball.mp hball))

include C in
theorem stage_deriv_close (st : Fin 3) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (κ : BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count) →L[ℝ] F) {k : ℝ}
    (hk : ‖κ‖ ≤ k) {q : W.pieceInterior ⊤} (hcore : q ∈ (actualSlots S).stageCore st)
    (hball : (actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val) ∈
      ball ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))
        (DP.stageRadius st (Sg st)
          ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val))))
    {H₀ : ℝ} (hH : ∀ v : TangentSpace W.model q.val,
      ‖mvfderiv W.model (C.toChain.stage st.castSucc) q.val v -
        mvfderiv W.model S.boundaryOriginalMap q.val v‖ ≤ H₀ * Real.sqrt (g.inner q.val v v))
    (v : TangentSpace W.model q.val) :
    ‖κ (fderiv ℝ (C.toChain.slot st).map
          ((actualSlots S).stageProj st (C.toChain.stage st.castSucc q.val))
        ((actualSlots S).stageProj st
          (mvfderiv W.model (C.toChain.stage st.castSucc) q.val v))) -
      κ ((actualSlots S).stageProj st (mvfderiv W.model S.boundaryOriginalMap q.val v))‖ ≤
      k * ((Ξ st * (bder + H₀) + H₀ + eg st) * Real.sqrt (g.inner q.val v v)) := by
  have hx : (actualSlots S).stageProj st (S.boundaryOriginalMap q.val) ∈
      (actualSlots S).stageCloud st := ⟨q, hcore, rfl⟩
  have hΞ := (C.toChain.numbers.1 st).1
  have hD := (C.toChain.slot st).map_deriv hx hball
  have hn := DP.normal st _ hx q rfl v
  have hder := C.deriv_bound q.val v
  have hP : ∀ u, ‖(actualSlots S).stageProj st u‖ ≤ ‖u‖ := fun u => by
    have h := norm_stageProj_sub_le (Φ := actualSlots S) st u 0
    simpa using h
  have hgen := kappa_error_gen κ
    (DP.stagePlane st ((actualSlots S).stageProj st (S.boundaryOriginalMap q.val)))
    ((actualSlots S).stageProj st) hP _ hk hD
    (mvfderiv W.model (C.toChain.stage st.castSucc) q.val v)
    (mvfderiv W.model S.boundaryOriginalMap q.val v)
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk
  refine hgen.trans (mul_le_mul_of_nonneg_left ?_ hk0)
  have ha : ‖mvfderiv W.model (C.toChain.stage st.castSucc) q.val v‖ ≤
      (bder + H₀) * Real.sqrt (g.inner q.val v v) := by
    have h1 := norm_le_insert' (mvfderiv W.model (C.toChain.stage st.castSucc) q.val v)
      (mvfderiv W.model S.boundaryOriginalMap q.val v)
    linarith [hH v]
  have h1 := mul_le_mul_of_nonneg_left ha hΞ.le
  calc Ξ st * ‖mvfderiv W.model (C.toChain.stage st.castSucc) q.val v‖ +
        ‖mvfderiv W.model (C.toChain.stage st.castSucc) q.val v -
          mvfderiv W.model S.boundaryOriginalMap q.val v‖ +
        ‖(DP.stagePlane st ((actualSlots S).stageProj st
          (S.boundaryOriginalMap q.val)))ᗮ.starProjection ((actualSlots S).stageProj st
            (mvfderiv W.model S.boundaryOriginalMap q.val v))‖
      ≤ Ξ st * ((bder + H₀) * Real.sqrt (g.inner q.val v v)) +
          H₀ * Real.sqrt (g.inner q.val v v) + eg st * Real.sqrt (g.inner q.val v v) :=
        add_le_add (add_le_add h1 (hH v)) hn
    _ = (Ξ st * (bder + H₀) + H₀ + eg st) * Real.sqrt (g.inner q.val v v) := by ring

theorem slim_plateau_mem_core (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) (hΔ : 0 ≤ Δ) :
    q ∈ (actualSlots S).stageCore 2 := by
  rw [actualSlots_stageCore]
  refine Set.mem_biUnion (x := (.inr (.inl j) : S.MarkerIdx)) rfl ⟨hq, ?_⟩
  have : 6 * (10 ^ 5 * Δ) ≤ 7 * (100000 * Δ) := by nlinarith
  linarith

include C in
theorem slimKappa_mvfderiv_eq (j : S.SlimIdx) {q : W.pieceInterior ⊤}
    (hq : letI := inducedMetricSpace S.completion.metric;
      dist q j.1 < 1000000 * Δ * S.rho j.1)
    (hη : |S.slimEta j.1 q| < 6 * (10 ^ 5 * Δ)) (u : TangentSpace (𝓡 3) q) :
    S.slimKappa j (mvfderiv W.model S.boundaryOriginalMap q.val
        (mfderiv (𝓡 3) W.model Subtype.val q u)) =
      mvfderiv (𝓡 3) (S.slimEta j.1) q u := by
  have hΔ := C.std.2.1
  have hFd : MDifferentiableAt W.model
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      S.boundaryOriginalMap q.val :=
    ((C.stage_smooth 0) q.val).mdifferentiableAt (by simp)
  have hFv : MDifferentiableAt (𝓡 3)
      𝓘(ℝ, BoundaryAmbient S.IntTag (Fin S.boundaryCollar.cusp.count))
      (fun q' : W.pieceInterior ⊤ => S.boundaryOriginalMap q'.val) q :=
    hFd.comp q (mdifferentiableAt_val W q)
  have f1 := mvfderiv_comp_val W _ q hFd u
  have f2 := mvfderiv_clm_comp_BDFB (S.slimKappa j) hFv u
  have f3 := mvfderiv_apply_congr_of_eventuallyEq
    (S.slimKappa_boundaryOriginalMap_eventuallyEq j hq hη hΔ.le) u
  exact (congrArg (S.slimKappa j) f1).symm.trans (f2.symm.trans f3)

end BoundaryStageChainWithBounds

end DifferentialGeometry.Geometry.Collapse
