module

public import DifferentialGeometry.Geometry.Collapse.Fibration.CircleFibreType
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.LocalExport.SlimCentreFibreClassification

public section

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

attribute [local instance] Collapse.LocalChartAtlas.instMetricN Collapse.LocalChartAtlas.instChartedN
  Collapse.LocalChartAtlas.instMetricC

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}

namespace StageChain

variable {P : Collapse.LocalChartAtlas X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
    T V}
  {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

theorem _root_.DifferentialGeometry.Geometry.Collapse.StageChain.slim_level_standard (C : Collapse.StageChain P Kj Ξ Γ S eg c cw) (hc : c 2 < 1 / 1000)
    (hK : 5 ≤ K) (oM : ManifoldOrientation 𝓘(ℝ, E3) X 3)
    (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {a : ℝ}
    (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    (∃ f : ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ Collapse.slimChartDomain P i ∧ C.slimChartCoord i p = a}) ∨
      (∃ f : Topology.Torus → X, IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ Collapse.slimChartDomain P i ∧ C.slimChartCoord i p = a}) := by
  have hj := (Set.Finite.mem_toFinset _).mp i.2
  set cc := P.slim.centre i.1 hj with hcc
  have hri := hρ i.1
  obtain ⟨-, hΔ1, -⟩ := C.std
  have hΔ0 : (0 : ℝ) < Δ := by linarith only [hΔ1]
  have hℓ : (1 : ℝ) ≤ 10 ^ 5 * Δ := by nlinarith only [hΔ1]
  obtain ⟨H, hH0, hH, hgauge⟩ := C.slim_gauge hc
  have hgsm := (C.slim_smooth i).2
  set Yi := Collapse.slimChartDomain P i with hYi
  set gi := C.slimChartCoord i with hgi
  have hval : ∀ y ∈ Yi, |gi y - cc.coord y| < 1 / 800 :=
    fun y hy => C.slim_axis_value hc i hy.1 hy.2
  have hball : ball i.1 (1000000 * Δ * ρ i.1) = ball i.1 (10 ^ 6 * Δ * ρ i.1) := by norm_num
  have hYmem : ∀ x : X, (ρ i.1)⁻¹ * dist x i.1 < 10 ^ 6 * Δ → |cc.coord x| < 5 * (10 ^ 5 * Δ) →
      x ∈ Collapse.slimChartDomain P i := by
    intro x hx hη
    refine ⟨?_, hη⟩
    rw [inv_mul_lt_iff₀ hri] at hx
    change dist x i.1 < 1000000 * Δ * ρ i.1
    linarith only [hx]
  have hYmem' : ∀ x ∈ Collapse.slimChartDomain P i, (ρ i.1)⁻¹ * dist x i.1 < 10 ^ 6 * Δ := by
    intro x hx
    have hx' : dist x i.1 < 1000000 * Δ * ρ i.1 := hx.1
    rw [inv_mul_lt_iff₀ hri]
    linarith only [hx']
  have hYball : ∀ x ∈ Collapse.slimChartDomain P i, x ∈ ball i.1 (10 ^ 6 * Δ * ρ i.1) :=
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
  let P' := cc.zeroLevelChart
  let iZ := cc.instZ
  let hMc : CompleteSpace X := complete_of_compact
  let mR : MetricSpace X := mX.rescale (ρ i.1)⁻¹ (inv_pos.mpr hri)
  let bR := Collapse.radialScaledBundle g (ρ i.1)⁻¹ (inv_pos.mpr hri)
  let cR : IsContinuousRiemannianBundle E3 (fun x : X => TangentSpace 𝓘(ℝ, E3) x) :=
    Bundle.instIsContinuousRiemannianBundle ((scaleMetric ((ρ i.1)⁻¹ ^ 2) (pow_pos (inv_pos.mpr hri) 2) g).toContinuousRiemannianMetric)
  let iR : IsRiemannianManifold 𝓘(ℝ, E3) X :=
    Collapse.radialScaledManifold (m := mX) g hmetric (ρ i.1)⁻¹ (inv_pos.mpr hri)
  let kR : CompleteSpace X :=
    (mX.rescale_completeSpace_iff (ρ i.1)⁻¹ (inv_pos.mpr hri)).mpr hMc
  let a' : DifferentialGeometry.Topology.FiberBundle.BallTrivialization.normedBallOpens (F := ℝ) (5 * (10 ^ 5 * Δ)) :=
    ⟨a, DifferentialGeometry.Topology.FiberBundle.mem_normedBallOpens_iff.mpr (by rw [Real.norm_eq_abs]; linarith only [ha, hΔ0])⟩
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
  let ι := (Subtype.val : U → X) ∘
    (Subtype.val : {y // h (y, 1) = a'.1} → _)
  have hemb : IsSmoothEmbedding
      𝓘(ℝ, Fin (Module.finrank ℝ E3 - Module.finrank ℝ ℝ) → ℝ) 𝓘(ℝ, E3) ∞ ι :=
    isSmoothEmbedding_regularFiberInclusion U (fun y => h (y, 1)) a'.1 hh1 hreg1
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
  · obtain ⟨h1, h2⟩ := IsSmoothEmbedding.comp_diffeomorph_symm _ hemb.contMDiff hemb.isEmbedding
      (fun y => hemb.isImmersion.mfderiv_injective (by simp) y) d
    exact Or.inl ⟨_, h1, h2.trans hrange⟩
  · obtain ⟨h1, h2⟩ := IsSmoothEmbedding.comp_diffeomorph_symm _ hemb.contMDiff hemb.isEmbedding
      (fun y => hemb.isImmersion.mfderiv_injective (by simp) y) d
    exact Or.inr ⟨_, h1, h2.trans hrange⟩

end StageChain

namespace StageChainWithPlanes

variable {vs ζ Λz : ℝ}
  {P : Collapse.LocalChartFamilyWithZeroCurvatureAndEdgeSections X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T
    V vs ζ Λz} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ}

end StageChainWithPlanes

theorem slim_level_standard {vs ζ Λz : ℝ} {oM : ManifoldOrientation 𝓘(ℝ, E3) X 3}
    {P : Collapse.LocalChartFamilyWithZeroSublevelTypes X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e
      T V vs ζ Λz oM} {Kj : ℕ} {Ξ Γ S eg c cw : Fin 3 → ℝ} {cadj : ℝ}
    (C : Collapse.StageChainWithAdjustmentBound P.toLocalChartFamilyWithWeakEdgeDensity.toLocalChartFamilyWithZeroCurvatureAndEdgeSections Kj Ξ Γ S eg c cw cadj)
    (hK : 5 ≤ K) (i : P.toLocalChartFamily.slim.finite_centres.toFinset) {a : ℝ}
    (ha : |a| < 4 * (10 ^ 5 * Δ)) :
    (∃ f : ClosureSphere.{0} → X, IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ Collapse.slimChartDomain P.toLocalChartAtlas i ∧
          C.toChain.slimChartCoord i p = a}) ∨
      (∃ f : Topology.Torus → X, IsSmoothEmbedding torusModel 𝓘(ℝ, E3) ∞ f ∧
        range f = {p | p ∈ Collapse.slimChartDomain P.toLocalChartAtlas i ∧
          C.toChain.slimChartCoord i p = a}) :=
  C.toChain.slim_level_standard C.c_two_lt hK oM i ha

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Collapse.Fibration
