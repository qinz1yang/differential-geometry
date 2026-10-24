import DifferentialGeometry.Geometry.Collapse.LocalExport.SlimFibreStandardTypeGaf07
import DifferentialGeometry.Geometry.Fibration.StageChainEGaf07Circle
import DifferentialGeometry.Geometry.Fibration.StageChainGaf07LevelSlim
import DifferentialGeometry.Geometry.Fibration.StageChainGaf07FibreTypes
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.LocalExport.SlimFibreStandardTypeGaf07

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] nezero_finrank_euclideanThree_LC87

attribute [local instance] LocalChartPackets.instMetricN LocalChartPackets.instChartedN
  LocalChartPackets.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace Gaf02Chain

variable {P : LocalChartPackets X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem slim_level_standard (C : Gaf02Chain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hK : 5 ≤ K) (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {a : ℝ}
    (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    (∃ f : ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ gaf07SlimY P i ∧ C.gaf07SlimCoord i p = a}) ∨
      (∃ f : Topology.Torus → X, IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ gaf07SlimY P i ∧ C.gaf07SlimCoord i p = a}) := by
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  set cc := P.slim.centre i.1 hj with hcc
  have hri := hρ i.1
  obtain ⟨-, hΔ1, -⟩ := C.std
  have hΔ0 : (0 : ℝ) < Δ := by linarith only [hΔ1]
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ1]
  obtain ⟨H, hH0, hH, hgauge⟩ := C.slim_gauge hc
  have hgsm := (C.slim_smooth i).2
  set Yi := gaf07SlimY P i with hYi
  set gi := C.gaf07SlimCoord i with hgi
  have hval : ∀ y ∈ Yi, |gi y - cc.coord y| < 1 / 800 :=
    fun y hy => C.slim_axis_value hc i hy.1 hy.2
  have hball : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
  have hYmem : ∀ x : X, (ρ i.1)⁻¹ * dist x i.1 < 10 ^ 6 * Δ → |cc.coord x| < 5 * (10 ^ 5 * Δ) →
      x ∈ gaf07SlimY P i := by
    intro x hx hη
    refine ⟨?_, hη⟩
    rw [inv_mul_lt_iff₀ hri] at hx
    change dist x i.1 < 1000000 * Δ * ρ i.1
    linarith only [hx]
  have hYmem' : ∀ x ∈ gaf07SlimY P i, (ρ i.1)⁻¹ * dist x i.1 < 10 ^ 6 * Δ := by
    intro x hx
    have hx' : dist x i.1 < 1000000 * Δ * ρ i.1 := hx.1
    rw [inv_mul_lt_iff₀ hri]
    linarith only [hx']
  have hYball : ∀ x ∈ gaf07SlimY P i, x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) :=
    fun x hx => hball ▸ hx.1
  have hcoordsm := cc.contMDiffOn_coord
  set ηc := cc.coord with hηc
  have hr : 5 * (10 ^ 5 * Δ) ≤ 905 * 10 ^ 3 * Δ := by nlinarith only [hΔ0]
  have key0 := cc.slim_fibre_standard_type hK hΔ1 oM hr
  have hηd : ∀ y ∈ Yi, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ηc y := fun y hy =>
    ((hcoordsm.contMDiffAt (isOpen_ball.mem_nhds (hball ▸ hy.1))).mdifferentiableAt (by simp))
  have hgd : ∀ y, MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) gi y := fun y =>
    (hgsm y).mdifferentiableAt (by simp)
  have hgi : ∀ y ∈ Yi, (∃ R : ℝ →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ηc y).comp R = ContinuousLinearMap.id ℝ ℝ ∧
        ∀ w, Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y (R w) (R w)) ≤ 4 / 3 * ‖w‖) ∧
      ∀ v : E3, ‖(show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) gi y) v -
        (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ηc y) v‖ ≤
        H * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y v v) := fun y hy => hgauge i y hy
  let P' := cc.packet
  let iZ := cc.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ i.1)⁻¹ (inv_pos.mpr hri)
  let bR := radialScaledBundle g (ρ i.1)⁻¹ (inv_pos.mpr hri)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    radialScaledContinuous g (ρ i.1)⁻¹ (inv_pos.mpr hri)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    radialScaledManifold (m := mX) g hmetric (ρ i.1)⁻¹ (inv_pos.mpr hri)
  let kR : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ i.1)⁻¹ (inv_pos.mpr hri)).mpr hMc
  let a' : lineBallOpens (5 * (10 ^ 5 * Δ)) := ⟨a, mem_lineBallOpens_iff.mpr (by linarith only [ha, hΔ0])⟩
  let U : TopologicalSpace.Opens X := realSlabOpens (ball i.1 (10 ^ 6 * Δ)) isOpen_ball P'.coord
    P'.lipschitz.continuous.continuousOn (5 * (10 ^ 5 * Δ))
  have hSl : ∀ y : U, y.1 ∈ Yi := by
    intro y
    have hy := mem_realSlabOpens_iff.mp y.2
    exact hYmem y.1 hy.1 hy.2
  have hηS : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y : U => P'.coord y.1) :=
    hcoordsm.comp_contMDiff (contMDiff_subtype_val (I := 𝓘(ℝ, E3))) (fun y => hYball _ (hSl y))
  have hgS : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (fun y : U => gi y.1) :=
    hgsm.comp (contMDiff_subtype_val (I := 𝓘(ℝ, E3)))
  let h : U × ℝ → ℝ :=
    fun x => (1 - x.2) • P'.coord x.1.1 + x.2 • gi x.1.1
  have hh : ContMDiff (𝓘(ℝ, E3).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞ h := contMDiff_straightLine hηS hgS
  have h0 : ∀ y, h (y, 0) = P'.coord y.1 := fun y => by
    simp only [h, sub_zero, one_smul, zero_smul, add_zero]
  have hcK : H * (4 / 3) < 1 := by linarith only [hH]
  have hDS : ∀ (y : U) (v : E3),
      ‖(show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) gi y.1) v -
        (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) P'.coord y.1) v‖ ≤
        H * Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y.1 v v) := fun y v => (hgi y.1 (hSl y)).2 v
  have hRS : ∀ (y : U), ∃ R : ℝ →L[ℝ] E3,
      (show E3 →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) P'.coord y.1).comp R =
        ContinuousLinearMap.id ℝ ℝ ∧
        ∀ w, Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y.1 (R w) (R w)) ≤ 4 / 3 * ‖w‖ :=
    fun y => (hgi y.1 (hSl y)).1
  have hηdS : ∀ (y : U),
      MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) P'.coord y.1 := fun y => hηd y.1 (hSl y)
  have hreg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a'.1 →
      Surjective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) (fun z => h (z, τ)) y) := fun τ hτ y _ =>
    surjective_mfderiv_straightLine_restrict _ P'.coord gi y hτ (hηdS y) (hgd y.1)
      (fun v => Real.sqrt ((ρ i.1)⁻¹ ^ 2 * g.inner y.1 v v)) hH0 hcK (hRS y) (hDS y)
  have hQ : IsCompact {y : U |
        |P'.coord y.1| ≤ 401 / 100 * (10 ^ 5 * Δ)} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert P'.toSlimChart.isCompact_closedSlab (a := 401 / 100 * (10 ^ 5 * Δ))
      (by nlinarith only [hΔ0]) using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(mem_realSlabOpens_iff.mp y.2).1, hy⟩
    · rintro ⟨hx, hxa⟩
      exact ⟨⟨x, mem_realSlabOpens_iff.mpr ⟨hx, by nlinarith only [hxa, hΔ0]⟩⟩, hxa, rfl⟩
  have hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, h (y, τ) = a'.1 →
      y ∈ {y : U | |P'.coord y.1| ≤ 401 / 100 * (10 ^ 5 * Δ)} := by
    intro τ hτ y hy
    have hv := hval y.1 (hSl y)
    have hl := norm_lt_of_level_of_straight_line (V := ℝ) hτ hℓ
      (by rw [Real.norm_eq_abs]; exact ha) (by rw [Real.norm_eq_abs]; exact hv) hy
    rw [Real.norm_eq_abs] at hl
    exact hl.le
  have key := key0 a' h hh h0 hreg hQ hloc
  have hh1 := contMDiff_familySlice hh 1
  have hreg1 := hreg 1 (right_mem_Icc.mpr zero_le_one)
  let _ := regularFiberChartedSpace (fun y => h (y, 1)) a'.1 hh1 hreg1
  have hinc := contMDiff_regularFiberInclusion (fun y => h (y, 1)) a'.1 hh1 hreg1
  let ι := (Subtype.val : U → X) ∘
    (Subtype.val : {y // h (y, 1) = a'.1} → _)
  have hι : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) 𝓘(ℝ, E3) ∞ ι :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, E3))).comp hinc
  have hemb : Topology.IsEmbedding ι :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hinj : ∀ y : {y // h (y, 1) = a'.1}, Injective (mfderiv
      𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) 𝓘(ℝ, E3) ι y) := by
    intro y
    have hFd := (hinc y).mdifferentiableAt (by simp)
    have h2 := (DifferentialGeometry.hasMFDerivAt_subtype_val (I := 𝓘(ℝ, E3)) _ y.1).comp y
      hFd.hasMFDerivAt
    rw [h2.mfderiv]
    have hi := mfderiv_regularFiberInclusion_injective (fun y => h (y, 1)) a'.1 hh1 hreg1 y
    intro u v huv
    exact hi huv
  have hrange : range ι =
      {p | p ∈ Yi ∧ gi p = a} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨hSl y.1, ?_⟩
      have hy := y.2
      simp only [h, sub_self, zero_smul, one_smul, zero_add] at hy
      exact hy
    · rintro ⟨hx, hxa⟩
      have hxS : x ∈ U := by
        rw [mem_realSlabOpens_iff]
        refine ⟨hYmem' x hx, ?_⟩
        exact hx.2
      refine ⟨⟨⟨x, hxS⟩, ?_⟩, rfl⟩
      simp only [h, sub_self, zero_smul, one_smul, zero_add]
      exact hxa
  rcases key with ⟨⟨d⟩⟩ | ⟨⟨d⟩⟩
  · obtain ⟨h1, h2⟩ := isSmoothEmbedding_comp_diffeomorph_symm _ hι hemb hinj d
    exact Or.inl ⟨_, h1, h2.trans hrange⟩
  · obtain ⟨h1, h2⟩ := isSmoothEmbedding_comp_diffeomorph_symm _ hι hemb hinj d
    exact Or.inr ⟨_, h1, h2.trans hrange⟩

end Gaf02Chain

namespace Gaf02ChainE

variable {vs ζ Λz : ℝ}
  {P : LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

end Gaf02ChainE

theorem slim_level_standard {vs ζ Λz : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : ChartPacketsWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : Gaf02ChainEJA P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {a : ℝ}
    (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    (∃ f : ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ gaf07SlimY P.toLocalChartPackets i ∧
          C.toChain.gaf07SlimCoord i p = a}) ∨
      (∃ f : Topology.Torus → X, IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ gaf07SlimY P.toLocalChartPackets i ∧
          C.toChain.gaf07SlimCoord i p = a}) :=
  C.toChain.slim_level_standard C.c_two_lt hK oM i ha

end DifferentialGeometry.Geometry.Collapse
