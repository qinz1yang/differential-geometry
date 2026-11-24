module

public import DifferentialGeometry.Geometry.Comparison.AdaptedStabilityRiemannian
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortBlockBudgets
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPortGlobalBlockMap
public import DifferentialGeometry.Geometry.Fibration.FirstGraphTags
public import DifferentialGeometry.Geometry.Fibration.FirstGraphTagsScalar
public import DifferentialGeometry.Analysis.InnerProductSpace.EuclideanProduct
public import DifferentialGeometry.Analysis.Calculus.Manifold.GermDerivative
public import DifferentialGeometry.Analysis.Calculus.Manifold.CompositionBounds

@[expose] public section

section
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

section Profiles

end Profiles

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN
  LocalChartFamilyWithZeroModelsOn.instChartedN LocalChartFamilyWithZeroModelsOn.instMetricC

theorem norm_mvfderiv_coord_le
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) {x : X} (hx : x ∈ ball i (200 * ρ i))
    (w : TangentSpace 𝓘(ℝ, E3) x) :
    ‖mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w‖ ≤
      2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (circleCoord P i hi) x :=
    ((circleCoord_contMDiffOn P hi).contMDiffAt
      (isOpen_ball.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := DifferentialGeometry.Geometry.Comparison.norm_mvfderiv_le_of_lipschitzOn_riemannianEDistOf
    g hmetric isOpen_ball hx hd (by positivity)
    (circleCoord_lipschitz P hi) w
  have hsq : Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) = (ρ i)⁻¹ * Real.sqrt (g.inner x w w) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hri).le]
  rw [hsq]
  calc _ ≤ 2 / ρ i * Real.sqrt (g.inner x w w) := h
    _ = 2 * ((ρ i)⁻¹ * Real.sqrt (g.inner x w w)) := by ring

theorem globalBlockMap_circleBlock_eq
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (j : P.circle.finite_centres.toFinset) {R : ℝ} (hR : 0 < R) {y : X}
    (hy : P.circle.cutoff j.1 y = circleCutoffBump
      (circleCoord P j.1 ((Set.Finite.mem_toFinset _).mp j.2) y)) :
    globalBlockMap P P.zero y (.inl j) =
      R • scaledCutoffBlock (ρ j.1 / R) (circleCutoffBump : ℝ² → ℝ)
        ((ρ j.1 / R) • circleCoord P j.1
          ((Set.Finite.mem_toFinset _).mp j.2) y) := by
  have hrj := hρ j.1
  set η := circleCoord P j.1 ((Set.Finite.mem_toFinset _).mp j.2) y
    with hη
  have hs : ρ j.1 / R ≠ 0 := (div_pos hrj hR).ne'
  change WithLp.toLp 2 ((ρ j.1 * P.circle.cutoff j.1 y) • η, ρ j.1 * P.circle.cutoff j.1 y) = _
  have hinv : (ρ j.1 / R)⁻¹ • (ρ j.1 / R) • η = η := by
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hR0 : R ≠ 0 := hR.ne'
  have e1 : R * circleCutoffBump η * (ρ j.1 / R) = ρ j.1 * circleCutoffBump η := by
    field_simp
  have e2 : R * (ρ j.1 / R * circleCutoffBump η) = ρ j.1 * circleCutoffBump η := by
    field_simp
  have hsm : ∀ (c : ℝ) (u : ℝ²) (t : ℝ),
      c • (WithLp.toLp 2 (u, t) : WithLp 2 (ℝ² × ℝ)) = WithLp.toLp 2 (c • u, c * t) :=
    fun c u t => rfl
  rw [hy, scaledCutoffBlock, hinv, hsm, smul_smul, smul_smul, e1, e2]

theorem globalBlockMap_circleBlock_close_scaledCutoffBlock
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) {x : X}
    (hxj : x ∈ ball j.1 (200 * ρ j.1)) (hxi : x ∈ ball i (200 * ρ i))
    (hs : ρ j.1 / ρ i ∈ Icc (1 / 2 : ℝ) 2) (A : ℝ² →L[ℝ] ℝ²) (hA : ‖A‖ ≤ 1) (c : ℝ²) {ε₀ : ℝ}
    (hval : ‖(ρ j.1 / ρ i) • circleCoord P j.1
        ((Set.Finite.mem_toFinset _).mp j.2) x - A (circleCoord P i hi x) -
        c‖ ≤ ε₀)
    (hder : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      ‖(ρ j.1 / ρ i) • mvfderiv 𝓘(ℝ, E3) (circleCoord P j.1
          ((Set.Finite.mem_toFinset _).mp j.2)) x w -
        A (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
        ε₀ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :
    ‖(ρ i)⁻¹ • globalBlockMap P P.zero x (.inl j) -
        scaledCutoffBlock (ρ j.1 / ρ i) (circleCutoffBump : ℝ² → ℝ)
          (A (circleCoord P i hi x) + c)‖ ≤
        50 * (tcpProfileBound + 1) * ε₀ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => globalBlockMap P P.zero y (.inl j)) x w -
          fderiv ℝ (fun a => scaledCutoffBlock (ρ j.1 / ρ i) (circleCutoffBump : ℝ² → ℝ)
            (A a + c)) (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w)‖ ≤
          (50 * (tcpProfileBound + 1) + 50 * (tcpProfileBound + 1) * 2) * ε₀ *
            Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hj := (Set.Finite.mem_toFinset _).mp j.2
  set sj := ρ j.1 / ρ i with hsj
  set ηj := circleCoord P j.1 hj with hηj
  set ηi := circleCoord P i hi with hηi
  have hf : (fun y => globalBlockMap P P.zero y (.inl j)) =ᶠ[𝓝 x]
      fun y => ρ i • scaledCutoffBlock sj (circleCutoffBump : ℝ² → ℝ) (sj • ηj y) := by
    filter_upwards [circleFamilyOn_cutoff_eventuallyEq P hj
      hxj] with y hy
    exact globalBlockMap_circleBlock_eq P j hri hy
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) ηj x :=
    ((circleCoord_contMDiffOn P hj).contMDiffAt
      (isOpen_ball.mem_nhds hxj)).mdifferentiableAt (by simp)
  have hV : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) (fun y => sj • ηj y) x := hηd.const_smul sj
  have hdV : ∀ w : TangentSpace 𝓘(ℝ, E3) x,
      mvfderiv 𝓘(ℝ, E3) (fun y => sj • ηj y) x w = sj • mvfderiv 𝓘(ℝ, E3) ηj x w := fun w =>
    DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hηd (sj • ContinuousLinearMap.id ℝ ℝ²).hasFDerivAt w
  have hb := circle_scaledBlock_bounds hs
  refine manifold_comp_c1_scaled_le (I := 𝓘(ℝ, E3))
    (contDiff_scaledCutoffBlock circleCutoffBump.contDiff sj) (fun y => (hb y).1)
    (fun y => (hb y).2) hri.ne' hf hV ηi A c (fun w => Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w))
    ?_ (fun w => ?_) (fun w => ?_)
  · rw [← sub_sub]
    exact hval
  · rw [hdV]
    exact hder w
  · refine (A.le_opNorm _).trans ?_
    have h2 := norm_mvfderiv_coord_le P hi hxi w
    calc ‖A‖ * ‖mvfderiv 𝓘(ℝ, E3) ηi x w‖ ≤ 1 * (2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w)) :=
          mul_le_mul hA h2 (norm_nonneg _) zero_le_one
      _ = 2 * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := one_mul _

theorem globalBlockMap_slimBlock_eq
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (j : P.slim.finite_centres.toFinset) {R : ℝ} (hR : 0 < R) (hΔ : 0 < Δ) {y : X}
    (hy : P.slim.cutoff j.1 y = slimCutoffProfile
      ((P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord y / (10 ^ 5 * Δ))) :
    globalBlockMap P P.zero y (.inr (.inl j)) =
      R • blockLift (sgpModelBlock (10 ^ 5 * Δ) (ρ j.1 / R)
        (ρ j.1 / R * (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord y)) := by
  have hrj := hρ j.1
  set η := (P.slim.centre j.1 ((Set.Finite.mem_toFinset _).mp j.2)).coord y with hη
  have hs : ρ j.1 / R ≠ 0 := (div_pos hrj hR).ne'
  change WithLp.toLp 2 ((ρ j.1 * P.slim.cutoff j.1 y) • planeAxis η,
    ρ j.1 * P.slim.cutoff j.1 y) = _
  have hq : ρ j.1 / R * η / (ρ j.1 / R * (10 ^ 5 * Δ)) = η / (10 ^ 5 * Δ) := by
    field_simp
  rw [hy, sgpModelBlock_apply, hq, scalar_block_eq R _ _ η hR.ne']

theorem globalBlockMap_zeroBlock_eq
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (k : P.zero.finite_centres.toFinset) {R : ℝ} (hR : 0 < R) (y : X) :
    globalBlockMap P P.zero y (.inr (.inr (.inr (.inl k)))) =
      R • blockLift (zeroModelBlock
        ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / R)
        ((P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radius / R *
          (P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2)).radial y)) := by
  set Zb := P.zero.zero k.1 ((Set.Finite.mem_toFinset _).mp k.2) with hZb
  have hr := Zb.radius_pos
  set η := Zb.radial y with hη
  have hs : Zb.radius / R ≠ 0 := (div_pos hr hR).ne'
  change WithLp.toLp 2 ((Zb.radius * annularCutoff cutoffProfile η) • planeAxis η,
    Zb.radius * annularCutoff cutoffProfile η) = _
  have hq : (Zb.radius / R)⁻¹ * (Zb.radius / R * η) = η := by
    field_simp
  rw [zeroModelBlock_apply, hq, scalar_block_eq R _ _ η hR.ne']

end DifferentialGeometry.Geometry.Collapse
end
end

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

section Plateau

end Plateau

section Generic

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc : ℝ}
  {N C : X → Type} [∀ a, MetricSpace (N a)] [∀ a, ChartedSpace E3 (N a)]
  [∀ a, MetricSpace (C a)] {o : ∀ a, C a} {δ εr e T V : ℝ}
  {Lmax τ γ vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

theorem block_eq_zero_of_notMem_tsupport
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) {t : BlockTag L Z} {x :
        X}
    (hx : x ∉ tsupport (blockCutoff L Z t)) :
    globalBlockMap L Z x t = 0 ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x, mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y t) x w =
          0 := by
  refine ⟨?_, fun w => DifferentialGeometry.Geometry.Metric.mvfderiv_blockMap_apply_eq_zero_of_notMem_tsupport hx w⟩
  change blockMap (blockRadius L Z) (blockCutoff L Z) (blockCoord L Z) x t = 0
  rw [blockMap_apply, image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_smul]
  rfl

theorem globalBlockMap_scaleBlock_eq
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (y : X) :
    globalBlockMap L Z y (scaleBlockTag L Z) = WithLp.toLp 2 (0, ρ y) := by
  change WithLp.toLp 2 ((ρ y * 1) • (0 : ℝ²), ρ y * 1) = _
  rw [smul_zero, mul_one]

theorem norm_scale_block_sub_le
    (L : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    (Z : ZeroModelFamilyOn 𝓘(ℝ, E3) X g ρ hρ β N C o δ εr e T V U₁ U₂) (hΛ : 0 ≤ Λ) {i x : X}
    (hx : x ∈ ball i (10 * ρ i)) :
    ‖(ρ i)⁻¹ • globalBlockMap L Z x (scaleBlockTag L Z) - WithLp.toLp 2 (0, 1)‖ ≤ 10 * Λ ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        ‖(ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3) (fun y => globalBlockMap L Z y (scaleBlockTag L Z)) x
            w‖ ≤
          Λ * Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) := by
  have hri := hρ i
  have hlip : ∀ y z : X, |ρ y - ρ z| ≤ Λ * dist y z := by
    intro y z
    have h := L.lipschitz_scale.dist_le_mul y z
    rwa [Real.coe_toNNReal _ hΛ, Real.dist_eq] at h
  have hsm : ∀ (c : ℝ) (t : ℝ),
      c • (WithLp.toLp 2 ((0 : ℝ²), t) : WithLp 2 (ℝ² × ℝ)) = WithLp.toLp 2 (0, c * t) := by
    intro c t
    change WithLp.toLp 2 (c • (0 : ℝ²), c * t) = _
    rw [smul_zero]
  obtain ⟨J, hJ⟩ : ∃ J : ℝ →L[ℝ] WithLp 2 (ℝ² × ℝ), ∀ t, J t = WithLp.toLp 2 (0, t) :=
    ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ² ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ ℝ² ℝ), fun t => rfl⟩
  refine ⟨?_, fun w => ?_⟩
  · rw [globalBlockMap_scaleBlock_eq, hsm]
    have he : (WithLp.toLp 2 ((0 : ℝ²), (ρ i)⁻¹ * ρ x) : WithLp 2 (ℝ² × ℝ)) -
        WithLp.toLp 2 (0, 1) = WithLp.toLp 2 (0, (ρ i)⁻¹ * ρ x - 1) := by
      rw [← WithLp.toLp_sub]
      simp
    rw [he, WithLp.norm_toLp_snd, Real.norm_eq_abs]
    have hq : (ρ i)⁻¹ * ρ x - 1 = (ρ x - ρ i) / ρ i := by field_simp
    rw [hq, abs_div, abs_of_pos hri, div_le_iff₀ hri]
    have hd : dist x i < 10 * ρ i := mem_ball.mp hx
    have := hlip x i
    nlinarith
  · have hρd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ρ x :=
      L.contMDiff_scale.mdifferentiableAt (by simp)
    have hfun : (fun y => globalBlockMap L Z y (scaleBlockTag L Z)) = fun y => J (ρ y) := by
      funext y
      rw [globalBlockMap_scaleBlock_eq, hJ]
    have hd : mvfderiv 𝓘(ℝ, E3) (fun y => J (ρ y)) x w = J (mvfderiv 𝓘(ℝ, E3) ρ x w) :=
      DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hρd J.hasFDerivAt w
    rw [hfun, hd, hJ, hsm, WithLp.norm_toLp_snd, Real.norm_eq_abs, abs_mul,
      abs_of_pos (inv_pos.mpr hri)]
    have hb := Comparison.abs_mvfderiv_le_of_lipschitzOn_riemannianEDistOf g hmetric isOpen_univ (mem_univ x) hρd
      (fun y _ z _ => hlip y z) w
    have hsq : Real.sqrt ((ρ i)⁻¹ ^ 2 * g.inner x w w) = (ρ i)⁻¹ * Real.sqrt (g.inner x w w) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hri).le]
    rw [hsq]
    calc (ρ i)⁻¹ * |mvfderiv 𝓘(ℝ, E3) ρ x w| ≤ (ρ i)⁻¹ * (Λ * Real.sqrt (g.inner x w w)) :=
          mul_le_mul_of_nonneg_left hb (inv_pos.mpr hri).le
      _ = Λ * ((ρ i)⁻¹ * Real.sqrt (g.inner x w w)) := by ring

end Generic

section Own

variable {X : Type} [mX : MetricSpace X] [ChartedSpace E3 X] [IsManifold 𝓘(ℝ, E3) ∞ X]
  [CompleteSpace X] [SigmaCompactSpace X] {g : SmoothRiemannianMetric 𝓘(ℝ, E3) X}
  {hmetric : ∀ a b : X, riemannianEDistOf g a b = ENNReal.ofReal (dist a b)}
  {ρ : X → ℝ} {hρ : ∀ p, 0 < ρ p} {Λ : ℝ} {β : ℕ → ℝ} {Δ σs : ℝ} {K : ℕ}
  {σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V : ℝ}
  {vs ζ Λz : ℝ} {U₁ U₂ Ue₁ Ue₂ : Set X}

attribute [local instance] LocalChartFamilyWithZeroModelsOn.instMetricN
  LocalChartFamilyWithZeroModelsOn.instChartedN LocalChartFamilyWithZeroModelsOn.instMetricC

theorem globalBlockMap_ownCircle_eq
    (P : LocalChartFamilyWithEdgeFamilyOn X g hmetric ρ hρ Λ β Δ σs K σc μ b s b' s' ε γc βc Lmax τ γ δ εr e T V vs
        U₁ U₂ Ue₁ Ue₂)
    {i : X} (hi : i ∈ P.circle.centres) (j : P.circle.finite_centres.toFinset) (hji : j.1 = i)
    {x : X} (hxi : x ∈ ball i (200 * ρ i))
    (h8 : ‖circleCoord P i hi x‖ ≤ 8) :
    (ρ i)⁻¹ • globalBlockMap P P.zero x (.inl j) =
        WithLp.toLp 2 (circleCoord P i hi x, 1) ∧
      ∀ w : TangentSpace 𝓘(ℝ, E3) x,
        (ρ i)⁻¹ • mvfderiv 𝓘(ℝ, E3)
            (fun y => globalBlockMap P P.zero y (.inl j)) x w =
          fderiv ℝ (fun a : ℝ² => (WithLp.toLp 2 (a, (1 : ℝ)) : WithLp 2 (ℝ² × ℝ)))
            (circleCoord P i hi x)
            (mvfderiv 𝓘(ℝ, E3) (circleCoord P i hi) x w) := by
  obtain ⟨j, hjmem⟩ := j
  change j = i at hji
  subst hji
  have hri := hρ j
  set η := circleCoord P j hi with hη
  set G := scaledCutoffBlock 1 (circleCutoffBump : ℝ² → ℝ) with hG
  have hf : (fun y => globalBlockMap P P.zero y (.inl ⟨j, hjmem⟩)) =ᶠ[𝓝 x]
      fun y => ρ j • G (η y) := by
    filter_upwards [circleFamilyOn_cutoff_eventuallyEq P hi
      hxi] with y hy
    have h := globalBlockMap_circleBlock_eq P ⟨j, hjmem⟩ hri hy
    rw [h, div_self hri.ne', one_smul]
  have hηd : MDifferentiableAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ²) η x :=
    ((circleCoord_contMDiffOn P hi).contMDiffAt
      (isOpen_ball.mem_nhds hxi)).mdifferentiableAt (by simp)
  have hGd : Differentiable ℝ G :=
    (contDiff_scaledCutoffBlock (n := 1) circleCutoffBump.contDiff 1).differentiable
      one_ne_zero
  have hφ : HasFDerivAt (fun z => ρ j • G z) (ρ j • fderiv ℝ G (η x)) (η x) :=
    (hGd (η x)).hasFDerivAt.const_smul (ρ j)
  refine ⟨?_, fun w => ?_⟩
  · rw [hf.eq_of_nhds, smul_smul, inv_mul_cancel₀ hri.ne', one_smul, hG]
    exact scaledCutoffBlock_one_eq h8
  · rw [mvfderiv_congr hf w, DifferentialGeometry.Analysis.mvfderiv_comp_hasFDerivAt hηd hφ w]
    change (ρ j)⁻¹ • (ρ j • fderiv ℝ G (η x) (mvfderiv 𝓘(ℝ, E3) η x w)) = _
    rw [smul_smul, inv_mul_cancel₀ hri.ne', one_smul, hG, fderiv_scaledCutoffBlock_one_eq h8]

end Own

end DifferentialGeometry.Geometry.Collapse
