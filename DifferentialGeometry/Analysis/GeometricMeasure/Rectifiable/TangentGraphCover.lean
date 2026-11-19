/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Rescaling
public import DifferentialGeometry.Analysis.GeometricMeasure.HausdorffMeasure.Measure
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal CompactlySupported Pointwise

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold

namespace Varifold

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}

noncomputable def planeVarifoldMeasure (T : Grassmannian n E) : Measure (E × Grassmannian n E) :=
  ((μHE[n] : Measure E).restrict (T.toSubmodule : Set E)).map (fun y ↦ (y, T))

def hasTangentPlane (V : Varifold n U) (x : E) (T : Grassmannian n E) (θ : ℝ) : Prop :=
  x ∈ U ∧ 0 < θ ∧ ∀ f : C_c(E × Grassmannian n E, ℝ),
    Tendsto (fun t : {r : ℝ // 0 < r} ↦ ∫ z, f z ∂(V.rescaledMeasure x t.1 t.2))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (θ * ∫ z, f z ∂(planeVarifoldMeasure T)))

theorem hasTangentPlane_iff {V : Varifold n U} {x : E} {T : Grassmannian n E} {θ : ℝ} :
    V.hasTangentPlane x T θ ↔ x ∈ U ∧ 0 < θ ∧ ∀ f : C_c(E × Grassmannian n E, ℝ),
      Tendsto (fun t : ℝ ↦ ∫ z, f z ∂(ENNReal.ofReal (t⁻¹ ^ n) •
          V.toMeasure.map (rescalePointMap (n := n) x t)))
        (𝓝[>] 0) (𝓝 (θ * ∫ z, f z ∂(planeVarifoldMeasure T))) := by
  have hmap : map Subtype.val (comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (𝓝[>] (0 : ℝ))) =
      𝓝[>] 0 :=
    map_comap_of_mem (by rw [Subtype.range_coe_subtype]; exact self_mem_nhdsWithin)
  have key : ∀ (F : ℝ → ℝ) (l : Filter ℝ),
      Tendsto (F ∘ Subtype.val) (comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (𝓝[>] (0 : ℝ))) l ↔
        Tendsto F (𝓝[>] 0) l := by
    intro F l
    rw [← tendsto_map'_iff, hmap]
  unfold hasTangentPlane
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun f ↦ ?_))
  exact key (fun t ↦ ∫ z, f z ∂(ENNReal.ofReal (t⁻¹ ^ n) •
    V.toMeasure.map (rescalePointMap (n := n) x t))) _

end Varifold

namespace Rectifiable

theorem volume_ball_zero_one_eq_realUnitBallVolume (n : ℕ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : ∀ s : Set (EuclideanSpace ℝ (Fin 0)), (0 : EuclideanSpace ℝ (Fin 0)) ∈ s →
        s = univ := fun s hs ↦ eq_univ_of_forall fun y ↦ Subsingleton.elim 0 y ▸ hs
    rw [huniv _ (mem_ball_self one_pos),
      ← huniv (parallelepiped (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis)
        ⟨0, Set.left_mem_Icc.2 zero_le_one, by simp⟩,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]
    simp [realUnitBallVolume]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul,
      realUnitBallVolume]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1
    ring

theorem tendsto_weight_blowup_of_hasTangentPlane :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ → ∀ g : C_c(EuclideanSpace ℝ (Fin N), ℝ), Tendsto (fun t : ℝ ↦ t⁻¹ ^ n * ∫ y, g (t⁻¹ • (y - x)) ∂V.weight) (𝓝[>] 0) (𝓝 (θ * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))))) := by
  intro N n U V x T θ hT g
  have hf : HasCompactSupport (fun z : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) ↦ g z.1) :=
    HasCompactSupport.intro (g.hasCompactSupport.isCompact.prod isCompact_univ) fun z hz ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hz ⟨h, mem_univ _⟩
  let f : C_c(EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)), ℝ) :=
    ⟨⟨fun z ↦ g z.1, (map_continuous g).comp continuous_fst⟩, hf⟩
  have hfc : Continuous (f : EuclideanSpace ℝ (Fin N) × Grassmannian n (EuclideanSpace ℝ (Fin N)) → ℝ) := map_continuous f
  have hlim := (hasTangentPlane_iff.1 hT).2.2 f
  have hplane : ∫ z, f z ∂(Varifold.planeVarifoldMeasure T) =
      ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    rw [Varifold.planeVarifoldMeasure, integral_map (φ := fun y : EuclideanSpace ℝ (Fin N) ↦ (y, T)) (by fun_prop)
      hfc.aestronglyMeasurable]
    rfl
  rw [hplane] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) ≤ t⁻¹ ^ n := pow_nonneg (inv_nonneg.2 (le_of_lt ht)) n
  have hg : Continuous fun y : EuclideanSpace ℝ (Fin N) ↦ g (t⁻¹ • (y - x)) := by fun_prop
  rw [integral_smul_measure,
    integral_map (φ := rescalePointMap (n := n) x t)
      (by unfold rescalePointMap; fun_prop) hfc.aestronglyMeasurable, ENNReal.toReal_ofReal ht', smul_eq_mul,
    Varifold.weight, integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable]
  rfl

theorem plane_measure_closedBall :
    ∀ (N n : ℕ) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (r : ℝ), 0 ≤ r → (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ((T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n := by
  intro N n T r hr
  let b : OrthonormalBasis (Fin n) ℝ T.toSubmodule :=
    (stdOrthonormalBasis ℝ T.toSubmodule).reindex (finCongr T.finrank_eq)
  let J : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    T.toSubmodule.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  have himg : J '' closedBall 0 r = (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 r := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(b.repr.symm u).2, ?_⟩
      rw [mem_closedBall_zero_iff, J.norm_map]
      exact mem_closedBall_zero_iff.mp hu
    · rintro ⟨hy, hyr⟩
      exact ⟨b.repr ⟨y, hy⟩, by simpa using hyr, by simp [J]⟩
  rw [← himg, J.isometry.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, Measure.addHaar_closedBall _ _ hr,
    finrank_euclideanSpace_fin, volume_ball_zero_one_eq_realUnitBallVolume n, ENNReal.ofReal_pow hr, mul_comm]

private theorem eventually_mul_pow_le_weight_closedBall :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ → ∀ c : ℝ≥0∞, c < ENNReal.ofReal θ * realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) → ∀ᶠ t in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal t ^ n ≤ V.weight (closedBall x t) := by
  intro N n U V x T θ hT c hc
  have hθ : 0 < θ := hT.2.1
  have hω : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ ∞ :=
    realUnitBallVolume_ne_top _ _
  have hc_top : c ≠ ∞ := ne_top_of_lt hc
  have hcr : c.toReal < θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal := by
    have h := (ENNReal.toReal_lt_toReal hc_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)).2 hc
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ.le] at h
  have hcont : Tendsto (fun κ : ℝ ↦ θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n) (𝓝[<] 1)
      (𝓝 (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)) := by
    have h := ((continuous_pow n).tendsto (1 : ℝ)).const_mul (θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal)
    rw [one_pow, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hκ01 : ∀ᶠ κ in 𝓝[<] (1 : ℝ), κ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨κ, hκc, hκ0, hκ1⟩ := ((hcont.eventually (eventually_gt_nhds hcr)).and hκ01).exists
  have h1κ : 0 < 1 - κ := sub_pos.2 hκ1
  have hcut : ∀ v : EuclideanSpace ℝ (Fin N), 1 ≤ ‖v‖ → min 1 (max 0 ((1 - ‖v‖) / (1 - κ))) = 0 :=
    fun v hv ↦ by
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h1κ.le),
        min_eq_right zero_le_one]
  have hout : ∀ v : EuclideanSpace ℝ (Fin N), v ∉ closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 → 1 ≤ ‖v‖ := fun v hv ↦
    (not_le.1 (mt mem_closedBall_zero_iff.2 hv)).le
  let g : C_c(EuclideanSpace ℝ (Fin N), ℝ) :=
    ⟨⟨fun v ↦ min 1 (max 0 ((1 - ‖v‖) / (1 - κ))), by fun_prop⟩,
      HasCompactSupport.intro (isCompact_closedBall 0 1) fun v hv ↦ hcut v (hout v hv)⟩
  have hg : ∀ v, g v = min 1 (max 0 ((1 - ‖v‖) / (1 - κ))) := fun _ ↦ rfl
  have hg_nonneg : ∀ v, 0 ≤ g v := fun _ ↦ le_min zero_le_one (le_max_left _ _)
  have hg_le : ∀ v, g v ≤ 1 := fun _ ↦ min_le_left _ _
  have hg_one : ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ≤ κ → g v = 1 := fun v hv ↦ by
    have h : 1 ≤ (1 - ‖v‖) / (1 - κ) := (one_le_div h1κ).2 (by linarith)
    rw [hg, max_eq_right (zero_le_one.trans h), min_eq_left h]
  set ν := (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) with hν
  have hνB : ∀ r : ℝ, 0 ≤ r → ν (closedBall 0 r) = realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) * ENNReal.ofReal r ^ n :=
    fun r hr ↦ by
      rw [hν, Measure.restrict_apply measurableSet_closedBall, inter_comm]
      exact plane_measure_closedBall N n T r hr
  have hνB_ne : ∀ r : ℝ, 0 ≤ r → ν (closedBall 0 r) ≠ ∞ := fun r hr ↦ by
    rw [hνB r hr]
    exact ENNReal.mul_ne_top hω (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hg_int : Integrable g ν :=
    (integrableOn_iff_integrable_of_support_subset fun v hv ↦
        by_contra fun hv' ↦ hv ((hg v).trans (hcut v (hout v hv')))).1
      (Measure.integrableOn_of_bounded (M := 1) (hνB_ne 1 zero_le_one)
        (map_continuous g).aestronglyMeasurable
        (ae_of_all _ fun v ↦ (Real.norm_of_nonneg (hg_nonneg v)).trans_le (hg_le v)))
  have hκ_int : Integrable ((closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator fun _ ↦ (1 : ℝ)) ν :=
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (hνB_ne κ hκ0.le))
  have hκ_le : (closedBall (0 : EuclideanSpace ℝ (Fin N)) κ).indicator (fun _ ↦ (1 : ℝ)) ≤ g := fun v ↦ by
    by_cases hv : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) κ
    · rw [indicator_of_mem hv, hg_one v (mem_closedBall_zero_iff.1 hv)]
    · rw [indicator_of_notMem hv]
      exact hg_nonneg v
  have hint : (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n ≤
      ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) := by
    have h := integral_mono hκ_int hg_int hκ_le
    rwa [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
      measureReal_def, hνB κ hκ0.le, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hκ0.le] at h
  have hℓ : c.toReal <
      θ * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) :=
    calc c.toReal < θ * (realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n := hκc
      _ = θ * ((realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n)).toReal * κ ^ n) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hint hθ.le
  filter_upwards [(tendsto_weight_blowup_of_hasTangentPlane N n U V x T θ hT g).eventually
    (eventually_gt_nhds hℓ), self_mem_nhdsWithin] with t ht ht0
  replace ht0 : 0 < t := ht0
  rcases eq_or_ne (V.weight (closedBall x t)) ∞ with hB | hB
  · rw [hB]
    exact le_top
  have hle : ∀ y, g (t⁻¹ • (y - x)) ≤ (closedBall x t).indicator (fun _ ↦ (1 : ℝ)) y := by
    intro y
    by_cases hy : y ∈ closedBall x t
    · rw [indicator_of_mem hy]
      exact hg_le _
    · rw [mem_closedBall, not_le] at hy
      have h : 1 ≤ ‖t⁻¹ • (y - x)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), inv_mul_eq_div,
          one_le_div ht0, ← dist_eq_norm]
        exact hy.le
      rw [indicator_of_notMem (by rwa [mem_closedBall, not_le]), hg, hcut _ h]
  have hcmp : ∫ y, g (t⁻¹ • (y - x)) ∂V.weight ≤ (V.weight (closedBall x t)).toReal := by
    have h : ∫ y, g (t⁻¹ • (y - x)) ∂V.weight ≤
        ∫ y, (closedBall x t).indicator (fun _ ↦ (1 : ℝ)) y ∂V.weight :=
      integral_mono_of_nonneg (ae_of_all _ fun y ↦ hg_nonneg _)
        ((integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const hB))
        (ae_of_all _ hle)
    rwa [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
      measureReal_def] at h
  have htn : 0 ≤ t⁻¹ ^ n := pow_nonneg (inv_nonneg.2 ht0.le) n
  have hlt : c < ENNReal.ofReal (t⁻¹ ^ n) * V.weight (closedBall x t) := by
    have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2
      (ht.trans_le (mul_le_mul_of_nonneg_left hcmp htn))
    rwa [ENNReal.ofReal_toReal hc_top, ENNReal.ofReal_mul htn, ENNReal.ofReal_toReal hB] at h
  calc c * ENNReal.ofReal t ^ n
      ≤ ENNReal.ofReal (t⁻¹ ^ n) * V.weight (closedBall x t) * ENNReal.ofReal t ^ n :=
        mul_le_mul_left hlt.le _
    _ = V.weight (closedBall x t) := by
        rw [mul_right_comm, ← ENNReal.ofReal_pow ht0.le, ← ENNReal.ofReal_mul htn, ← mul_pow,
          inv_mul_cancel₀ ht0.ne', one_pow, ENNReal.ofReal_one, one_mul]

private theorem eventually_weight_cone_le :
    ∀ (N n : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U) (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), 0 < n → V.hasTangentPlane x T θ → ∀ β : ℝ, 0 < β → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), V.weight {y | y ∈ closedBall x t ∧ β * ‖y - x‖ ≤ ‖(y - x) - T.starProjection (y - x)‖} ≤ ε * ENNReal.ofReal t ^ n := by
  intro N n U V x T θ hn hT β hβ ε hε
  have hblow := tendsto_weight_blowup_of_hasTangentPlane N n U V x T θ hT
  have hplane := plane_measure_closedBall N n T
  by_cases hεtop : ε = ∞
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [hεtop, ENNReal.top_mul (pow_ne_zero _ (ENNReal.ofReal_pos.2 ht).ne')]
    exact le_top
  obtain ⟨e, he, rfl⟩ : ∃ e : ℝ, 0 < e ∧ ε = ENNReal.ofReal e :=
    ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hεtop, (ENNReal.ofReal_toReal hεtop).symm⟩
  obtain ⟨hxU, hθ, -⟩ := hT
  set ν : Measure (EuclideanSpace ℝ (Fin N)) :=
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) with hν
  have hp_cont : Continuous (T).starProjection :=
    T.starProjection.continuous
  have hp_smul : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin N)),
      T.starProjection (c • v) = c • T.starProjection v :=
    fun c v ↦ T.starProjection.map_smul c v
  set C : Set (EuclideanSpace ℝ (Fin N)) := {w | ‖w‖ ≤ 1 ∧ β * ‖w‖ ≤ ‖w - T.starProjection w‖}
  have hC_closed : IsClosed C :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (continuous_const.mul continuous_norm) (continuous_id.sub hp_cont).norm)
  have hC_ball : C ⊆ closedBall 0 1 := fun w hw ↦ by simpa using hw.1
  have hC0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ C := by
    refine ⟨by simp, ?_⟩
    rw [norm_zero, mul_zero]
    exact norm_nonneg _
  have hC_scale : ∀ t : ℝ, 0 < t → ∀ y : EuclideanSpace ℝ (Fin N), y ∈ closedBall x t →
      β * ‖y - x‖ ≤ ‖(y - x) - T.starProjection (y - x)‖ → t⁻¹ • (y - x) ∈ C := by
    intro t ht y hyB hyβ
    have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
    have hyx : ‖y - x‖ ≤ t := by rw [← dist_eq_norm]; exact mem_closedBall.1 hyB
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hti]
      calc t⁻¹ * ‖y - x‖ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hyx hti
        _ = 1 := inv_mul_cancel₀ ht.ne'
    · rw [hp_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hti]
      calc β * (t⁻¹ * ‖y - x‖) = t⁻¹ * (β * ‖y - x‖) := by ring
        _ ≤ t⁻¹ * ‖(y - x) - T.starProjection (y - x)‖ :=
          mul_le_mul_of_nonneg_left hyβ hti
  have hνC : ν C = 0 := by
    rw [hν, Measure.restrict_apply hC_closed.measurableSet]
    refine measure_mono_null (t := (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))) ∩ closedBall 0 0) ?_ ?_
    · rintro w ⟨hwC, hwT⟩
      have hpw : T.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hwT
      have h0 : β * ‖w‖ ≤ β * 0 := by
        have := hwC.2
        rwa [hpw, sub_self, norm_zero, ← mul_zero β] at this
      refine ⟨hwT, mem_closedBall.2 ?_⟩
      rw [dist_zero_right]
      exact le_of_mul_le_mul_left h0 hβ
    · rw [hplane 0 le_rfl, ENNReal.ofReal_zero, zero_pow hn.ne', mul_zero]
  have hthick : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → cthickening r C ⊆ closedBall 0 2 := by
    intro r hr0 hr1
    calc cthickening r C ⊆ cthickening r (closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
          cthickening_subset_of_subset r hC_ball
      _ = closedBall 0 (r + 1) := cthickening_closedBall hr0 zero_le_one 0
      _ ⊆ closedBall 0 2 := closedBall_subset_closedBall (by linarith)
  have hν2 : ν (closedBall 0 2) ≠ ∞ := by
    rw [hν, Measure.restrict_apply measurableSet_closedBall, inter_comm, hplane 2 zero_le_two]
    exact ENNReal.mul_ne_top (realUnitBallVolume_ne_top _ _) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hν1 : ν (cthickening 1 C) ≠ ∞ :=
    ne_top_of_le_ne_top hν2 (measure_mono (hthick 1 zero_le_one le_rfl))
  have htend : Tendsto (fun r ↦ ν (cthickening r C)) (𝓝 0) (𝓝 0) := by
    rw [← hνC]
    exact tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, hν1⟩ hC_closed
  have heθ : 0 < e / θ := div_pos he hθ
  obtain ⟨δ, hδ, hδν⟩ :=
    Metric.eventually_nhds_iff.1 (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 heθ)))
  set κ : ℝ := min (δ / 2) 1
  have hκ0 : 0 < κ := lt_min (half_pos hδ) one_pos
  have hκ1 : κ ≤ 1 := min_le_right _ _
  have hκν : ν (cthickening κ C) < ENNReal.ofReal (e / θ) := by
    refine hδν ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hκ0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hκfin : ν (cthickening κ C) ≠ ∞ := (hκν.trans ENNReal.ofReal_lt_top).ne
  have hκreal : (ν (cthickening κ C)).toReal < e / θ := by
    have := (ENNReal.toReal_lt_toReal hκfin ENNReal.ofReal_ne_top).2 hκν
    rwa [ENNReal.toReal_ofReal heθ.le] at this
  set g₀ : EuclideanSpace ℝ (Fin N) → ℝ := fun v ↦ max 0 (1 - infDist v C / κ)
  have hg₀_cont : Continuous g₀ :=
    continuous_const.max (continuous_const.sub ((continuous_infDist_pt C).div_const κ))
  have hg₀_nonneg : ∀ v, 0 ≤ g₀ v := fun v ↦ le_max_left _ _
  have hg₀_le_one : ∀ v, g₀ v ≤ 1 := fun v ↦
    max_le zero_le_one (sub_le_self _ (div_nonneg infDist_nonneg hκ0.le))
  have hg₀_one : ∀ v ∈ C, g₀ v = 1 := fun v hv ↦ by
    simp only [g₀, infDist_zero_of_mem hv, zero_div, sub_zero]
    exact max_eq_right zero_le_one
  have hg₀_zero : ∀ v, v ∉ cthickening κ C → g₀ v = 0 := by
    intro v hv
    have hge : κ ≤ infDist v C := by
      by_contra hlt
      obtain ⟨w, hwC, hvw⟩ := (infDist_lt_iff ⟨0, hC0⟩).1 (not_le.1 hlt)
      exact hv (mem_cthickening_of_dist_le v w κ C hwC hvw.le)
    refine max_eq_left ?_
    rw [sub_nonpos, le_div_iff₀ hκ0, one_mul]
    exact hge
  have hg₀_supp : HasCompactSupport g₀ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin N)) 2) fun v hv ↦
      hg₀_zero v fun h ↦ hv (hthick κ hκ0.le hκ1 h)
  let g : C_c(EuclideanSpace ℝ (Fin N), ℝ) := ⟨⟨g₀, hg₀_cont⟩, hg₀_supp⟩
  have hint_le : ∫ v, g v ∂ν ≤ (ν (cthickening κ C)).toReal := by
    have hmeas : MeasurableSet (cthickening κ C) := isClosed_cthickening.measurableSet
    calc ∫ v, g v ∂ν ≤ ∫ v, (cthickening κ C).indicator (fun _ ↦ (1 : ℝ)) v ∂ν := by
          refine integral_mono_of_nonneg (ae_of_all _ fun v ↦ hg₀_nonneg v)
            ((integrable_indicator_iff hmeas).2 (integrableOn_const hκfin))
            (ae_of_all _ fun v ↦ ?_)
          by_cases hv : v ∈ cthickening κ C
          · rw [indicator_of_mem hv]
            exact hg₀_le_one v
          · rw [indicator_of_notMem hv]
            exact (hg₀_zero v hv).le
      _ = (ν (cthickening κ C)).toReal := by
          rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, measureReal_def]
  have hℓ : θ * ∫ y in (T.toSubmodule : Set (EuclideanSpace ℝ (Fin N))), g y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) < e :=
    calc θ * ∫ v, g v ∂ν ≤ θ * (ν (cthickening κ C)).toReal :=
          mul_le_mul_of_nonneg_left hint_le hθ.le
      _ < θ * (e / θ) := mul_lt_mul_of_pos_left hκreal hθ
      _ = e := by field_simp
  have hev := (hblow g).eventually (gt_mem_nhds hℓ)
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hxU
  have hμR : V.weight (closedBall x (R / 2)) ≠ ∞ :=
    V.weight_finite_on_compact _ (isCompact_closedBall x _)
      ((closedBall_subset_ball (half_lt_self hR)).trans hRU)
  filter_upwards [hev, Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < R / 4)] with t hFt ht
  obtain ⟨ht0, htR⟩ := ht
  set S : Set (EuclideanSpace ℝ (Fin N)) :=
    {y | y ∈ closedBall x t ∧ β * ‖y - x‖ ≤ ‖(y - x) - T.starProjection (y - x)‖}
  set k : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ g₀ (t⁻¹ • (y - x))
  have hk_cont : Continuous k := hg₀_cont.comp (by fun_prop)
  have hk_supp : Function.support k ⊆ closedBall x (R / 2) := by
    intro y hy
    have hmem : t⁻¹ • (y - x) ∈ cthickening κ C := by
      by_contra hn'
      exact hy (hg₀_zero _ hn')
    have hnorm : ‖t⁻¹ • (y - x)‖ ≤ 2 := by
      simpa using hthick κ hκ0.le hκ1 hmem
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le), inv_mul_le_iff₀ ht0] at hnorm
    rw [mem_closedBall, dist_eq_norm]
    linarith
  have hk_int : Integrable k V.weight := by
    refine (integrableOn_iff_integrable_of_support_subset hk_supp).1 ?_
    refine Measure.integrableOn_of_bounded (M := 1) hμR hk_cont.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hg₀_nonneg _)]
    exact hg₀_le_one _
  have hS_meas : MeasurableSet S :=
    (isClosed_closedBall.inter (isClosed_le (continuous_const.mul (continuous_id.sub
      continuous_const).norm) ((continuous_id.sub continuous_const).sub
        (hp_cont.comp (continuous_id.sub continuous_const))).norm)).measurableSet
  have hmass : V.weight S ≤ ENNReal.ofReal (∫ y, k y ∂V.weight) := by
    rw [← lintegral_indicator_one hS_meas,
      ofReal_integral_eq_lintegral_ofReal hk_int (ae_of_all _ fun y ↦ hg₀_nonneg _)]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ S
    · have hky : k y = 1 := hg₀_one _ (hC_scale t ht0 y hy.1 hy.2)
      rw [indicator_of_mem hy, Pi.one_apply, hky, ENNReal.ofReal_one]
    · rw [indicator_of_notMem hy]
      exact zero_le
  have hFt' : t⁻¹ ^ n * ∫ y, k y ∂V.weight < e := hFt
  have hI : ∫ y, k y ∂V.weight ≤ t ^ n * e := by
    have htn : ∫ y, k y ∂V.weight = t ^ n * (t⁻¹ ^ n * ∫ y, k y ∂V.weight) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
    rw [htn]
    exact mul_le_mul_of_nonneg_left hFt'.le (pow_nonneg ht0.le n)
  refine hmass.trans ((ENNReal.ofReal_le_ofReal hI).trans_eq ?_)
  rw [ENNReal.ofReal_mul (pow_nonneg ht0.le n), ENNReal.ofReal_pow ht0.le, mul_comm]

private theorem countable_setOf_hasTangentPlane_zero :
    ∀ (N : ℕ) (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold 0 U),
      {x : EuclideanSpace ℝ (Fin N) | ∃ (T : Grassmannian 0 (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ}.Countable := by
  intro N U V
  refine (Measure.countable_meas_pos_of_disjoint_iUnion (μ := V.weight)
    (As := fun y : EuclideanSpace ℝ (Fin N) ↦ ({y} : Set (EuclideanSpace ℝ (Fin N)))) (fun y ↦ measurableSet_singleton y)
    fun y z hyz ↦ Set.disjoint_singleton.2 hyz).mono ?_
  rintro x ⟨T, θ, hx⟩
  change 0 < V.weight {x}
  have hω : realUnitBallVolume ((0 : ℕ) : ℝ) (Nat.cast_nonneg 0) ≠ 0 :=
    (realUnitBallVolume_pos _).ne'
  obtain ⟨c, hc0, hc⟩ := exists_between (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hx.2.1).ne' hω)
  have hlow : ∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ V.weight (closedBall x t) := by
    filter_upwards [eventually_mul_pow_le_weight_closedBall N 0 U V x T θ hx c hc] with t ht
    rwa [pow_zero, mul_one] at ht
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 V.isOpen_domain x hx.1
  have hfin : ∃ r > 0, V.weight (cthickening r {x}) ≠ ∞ := by
    refine ⟨R / 2, half_pos hR, ?_⟩
    rw [cthickening_singleton x (half_pos hR).le]
    exact V.weight_finite_on_compact _ (isCompact_closedBall x _)
      ((closedBall_subset_ball (half_lt_self hR)).trans hRU)
  have hlim : Tendsto (fun t : ℝ ↦ V.weight (closedBall x t)) (𝓝[>] 0) (𝓝 (V.weight {x})) := by
    refine ((tendsto_measure_cthickening_of_isClosed hfin isClosed_singleton).mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [cthickening_singleton x (mem_Ioi.1 ht).le]
  exact hc0.trans_le (ge_of_tendsto hlim hlow)

private theorem exists_closed_cover_of_local_graph :
    ∀ (N n : ℕ) (L r : ℝ) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (E : Set (EuclideanSpace ℝ (Fin N))), 0 < r → (∀ y ∈ E, ∀ z ∈ E, ‖y - z‖ ≤ r → ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) → ∃ Γ : ℕ → Set (EuclideanSpace ℝ (Fin N)), (∀ i, IsClosed (Γ i)) ∧ (∀ i, ∀ y ∈ Γ i, ∀ z ∈ Γ i, ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) ∧ ∀ x ∈ E, ∃ i, x ∈ Γ i := by
  intro N n L r P E hr hE
  obtain ⟨d, hd⟩ : ∃ d : ℕ → EuclideanSpace ℝ (Fin N), DenseRange d :=
    ⟨_, TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ (Fin N))⟩
  have hp : Continuous (P).starProjection :=
    P.starProjection.continuous
  have hsub : Continuous fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦ q.1 - q.2 :=
    continuous_fst.sub continuous_snd
  have hF : IsClosed {q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
      ‖(q.1 - q.2) - P.starProjection (q.1 - q.2)‖ ≤
        L * ‖P.starProjection (q.1 - q.2)‖} :=
    isClosed_le (hsub.sub (hp.comp hsub)).norm (continuous_const.mul (hp.comp hsub).norm)
  refine ⟨fun j ↦ closure (E ∩ closedBall (d j) (r / 2)), fun j ↦ isClosed_closure, ?_, ?_⟩
  · intro j y hy z hz
    have hSF : (E ∩ closedBall (d j) (r / 2)) ×ˢ (E ∩ closedBall (d j) (r / 2)) ⊆
        {q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) |
          ‖(q.1 - q.2) - P.starProjection (q.1 - q.2)‖ ≤
            L * ‖P.starProjection (q.1 - q.2)‖} := by
      rintro ⟨a, b⟩ ⟨⟨haE, ha⟩, hbE, hb⟩
      rw [mem_closedBall, dist_eq_norm] at ha hb
      refine hE a haE b hbE ?_
      calc ‖a - b‖ = ‖(a - d j) - (b - d j)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖a - d j‖ + ‖b - d j‖ := norm_sub_le _ _
        _ ≤ r / 2 + r / 2 := add_le_add ha hb
        _ = r := by ring
    have hyz : (y, z) ∈
        closure ((E ∩ closedBall (d j) (r / 2)) ×ˢ (E ∩ closedBall (d j) (r / 2))) := by
      rw [closure_prod_eq]
      exact ⟨hy, hz⟩
    have hmem := closure_minimal hSF hF hyz
    exact hmem
  · intro x hx
    obtain ⟨j, hj⟩ := hd.exists_dist_lt x (half_pos hr)
    exact ⟨j, subset_closure ⟨hx, mem_closedBall.2 hj.le⟩⟩

private theorem exists_uniform_density_bounds :
    ∀ (n : ℕ) (β : ℝ) (F G : ℝ → ℝ≥0∞), 0 < β → (∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal t ^ n ≤ F t) → (∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), G t ≤ ε * ENNReal.ofReal t ^ n) → ∃ m k : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 / ((k : ℝ) + 1) → ENNReal.ofReal (1 / ((m : ℝ) + 1) * t ^ n) ≤ F t ∧ G t ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1) * β * t ^ n) := by
  rintro n β F G hβ ⟨c, hc, hF⟩ hG
  obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt hc.ne'
  have ha : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have hac : ENNReal.ofReal (1 / ((m : ℝ) + 1)) ≤ c := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact (ENNReal.inv_le_inv.mpr le_self_add).trans hm.le
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hF.and (hG (ENNReal.ofReal (1 / ((m : ℝ) + 1) * β)) (ENNReal.ofReal_pos.mpr (mul_pos ha hβ))))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ from hδ)
  refine ⟨m, k, fun t ht htk ↦ ?_⟩
  obtain ⟨hFt, hGt⟩ := hsub ⟨ht, htk.trans_lt hk⟩
  constructor
  · rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_pow ht.le]
    exact (mul_le_mul_left hac _).trans hFt
  · rwa [ENNReal.ofReal_mul (mul_pos ha hβ).le, ENNReal.ofReal_pow ht.le]

private theorem mem_cone_of_tilted :
    ∀ (N n : ℕ) (L : ℝ) (P T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (v w : EuclideanSpace ℝ (Fin N)), 0 < L → L ≤ 1 → (∀ u : EuclideanSpace ℝ (Fin N), ‖T.starProjection u - P.starProjection u‖ ≤ L / 4 * ‖u‖) → L * ‖P.starProjection v‖ < ‖v - P.starProjection v‖ → ‖w - v‖ ≤ L / 8 * ‖v‖ → L / 16 * ‖w‖ ≤ ‖w - T.starProjection w‖ ∧ ‖w‖ ≤ 2 * ‖v‖ := by
  intro N n L P T v w hL0 hL1 htilt hv hw
  have pythagoras : ∀ (S : Grassmannian n (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N)),
      ‖u‖ ^ 2 = ‖S.starProjection u‖ ^ 2 + ‖u - S.starProjection u‖ ^ 2 := by
    intro S u
    have horth : inner ℝ (S.starProjection u) (u - S.starProjection u) = 0 := by
      rw [real_inner_comm]
      exact S.toSubmodule.starProjection_inner_eq_zero u _
        (S.toSubmodule.starProjection_apply_mem u)
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
    rw [add_sub_cancel] at h
    linarith
  have contraction : ∀ (S : Grassmannian n (EuclideanSpace ℝ (Fin N))) (u : EuclideanSpace ℝ (Fin N)),
      ‖u - S.starProjection u‖ ≤ ‖u‖ := by
    intro S u
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    linarith [pythagoras S u, sq_nonneg ‖S.starProjection u‖]
  have step1 : L / 2 * ‖v‖ < ‖v - P.starProjection v‖ := by
    have hpyth := pythagoras P v
    have h1 : (L * ‖P.starProjection v‖) ^ 2 < ‖v - P.starProjection v‖ ^ 2 :=
      pow_lt_pow_left₀ hv (mul_nonneg hL0.le (norm_nonneg _)) two_ne_zero
    have h2 : L ^ 2 * ‖v - P.starProjection v‖ ^ 2 ≤ ‖v - P.starProjection v‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hL0.le hL1)
    have h3 : L ^ 2 * ‖v‖ ^ 2 =
        L ^ 2 * ‖P.starProjection v‖ ^ 2 + L ^ 2 * ‖v - P.starProjection v‖ ^ 2 := by
      rw [hpyth]
      ring
    have h4 : (L * ‖v‖) ^ 2 < (2 * ‖v - P.starProjection v‖) ^ 2 := by
      nlinarith [sq_nonneg ‖v - P.starProjection v‖]
    have h5 := (sq_lt_sq₀ (mul_nonneg hL0.le (norm_nonneg v)) (by positivity)).1 h4
    linarith
  have step2 : L / 4 * ‖v‖ < ‖v - T.starProjection v‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub v (T.starProjection v)
      (P.starProjection v)
    linarith [htilt v]
  have step3 : ‖w‖ ≤ 2 * ‖v‖ := by
    have h1 := norm_le_norm_add_norm_sub' w v
    have h2 : L / 8 * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) (by linarith)
    linarith
  refine ⟨?_, step3⟩
  have hlin : v - T.starProjection v =
      (w - T.starProjection w) - ((w - v) - T.starProjection (w - v)) := by
    have hmap : T.starProjection (w - v) =
        T.starProjection w - T.starProjection v :=
      map_sub T.starProjection w v
    rw [hmap]
    abel
  have h1 : ‖v - T.starProjection v‖ ≤
      ‖w - T.starProjection w‖ + ‖(w - v) - T.starProjection (w - v)‖ := by
    rw [hlin]
    exact norm_sub_le _ _
  have h2 := contraction T (w - v)
  have h3 : L / 16 * ‖w‖ ≤ L / 16 * (2 * ‖v‖) := mul_le_mul_of_nonneg_left step3 (by positivity)
  linarith

theorem exists_closed_lipschitz_graph_cover :
    ∀ (N n : ℕ) (L : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin N))) (P : Grassmannian n (EuclideanSpace ℝ (Fin N))) (A : Set (EuclideanSpace ℝ (Fin N))), 0 < L → L ≤ 1 → (∀ x ∈ A, ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)), (∀ v : EuclideanSpace ℝ (Fin N), ‖T.starProjection v - P.starProjection v‖ ≤ L / 4 * ‖v‖) ∧ (∃ c : ℝ≥0∞, 0 < c ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), c * ENNReal.ofReal t ^ n ≤ μ (closedBall x t)) ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ t in 𝓝[>] (0 : ℝ), μ {y | y ∈ closedBall x t ∧ L / 16 * ‖y - x‖ ≤ ‖(y - x) - T.starProjection (y - x)‖} ≤ ε * ENNReal.ofReal t ^ n) → ∃ Γ : ℕ → Set (EuclideanSpace ℝ (Fin N)), (∀ i, IsClosed (Γ i)) ∧ (∀ i, ∀ y ∈ Γ i, ∀ z ∈ Γ i, ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) ∧ ∀ x ∈ A, ∃ i, x ∈ Γ i := by
  intro N n L μ P A hL0 hL1 hA
  have hβ : 0 < (L / 16) ^ n / 2 := by positivity
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin N)), ∀ m k x, x ∈ E m k ↔
      ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin N)),
        (∀ v : EuclideanSpace ℝ (Fin N), ‖T.starProjection v - P.starProjection v‖ ≤ L / 4 * ‖v‖) ∧
        ∀ t : ℝ, 0 < t → t ≤ 1 / ((k : ℝ) + 1) →
          ENNReal.ofReal (1 / ((m : ℝ) + 1) * t ^ n) ≤ μ (closedBall x t) ∧
          μ {y | y ∈ closedBall x t ∧
              L / 16 * ‖y - x‖ ≤ ‖(y - x) - T.starProjection (y - x)‖} ≤
            ENNReal.ofReal (1 / ((m : ℝ) + 1) * ((L / 16) ^ n / 2) * t ^ n) :=
    ⟨fun m k ↦ {x | _}, fun _ _ _ ↦ Iff.rfl⟩
  have hcover : ∀ x ∈ A, ∃ m k : ℕ, x ∈ E m k := by
    intro x hx
    obtain ⟨T, htilt, hlow, hcone⟩ := hA x hx
    obtain ⟨m, k, hmk⟩ := exists_uniform_density_bounds n ((L / 16) ^ n / 2)
      (fun t ↦ μ (closedBall x t))
      (fun t ↦ μ {y | y ∈ closedBall x t ∧
        L / 16 * ‖y - x‖ ≤ ‖(y - x) - T.starProjection (y - x)‖}) hβ hlow hcone
    exact ⟨m, k, (hE m k x).2 ⟨T, htilt, hmk⟩⟩
  have hgraph : ∀ m k : ℕ, ∀ y ∈ E m k, ∀ z ∈ E m k, ‖y - z‖ ≤ 1 / ((k : ℝ) + 1) / 2 →
      ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖ := by
    intro m k y hy z hz hyz
    by_contra hcon
    have hcon := not_le.1 hcon
    obtain ⟨_, -, hy⟩ := (hE m k y).1 hy
    obtain ⟨T, htilt, hz⟩ := (hE m k z).1 hz
    have hs : 0 < ‖y - z‖ := by
      refine norm_pos_iff.2 fun h ↦ ?_
      have h0 : P.starProjection 0 = 0 := map_zero P.starProjection
      rw [h, h0, sub_zero, norm_zero, mul_zero] at hcon
      exact lt_irrefl 0 hcon
    have hsub : closedBall y (L / 8 * ‖y - z‖) ⊆ {w | w ∈ closedBall z (2 * ‖y - z‖) ∧
        L / 16 * ‖w - z‖ ≤ ‖(w - z) - T.starProjection (w - z)‖} := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      have hwv : ‖(w - z) - (y - z)‖ ≤ L / 8 * ‖y - z‖ := by
        rwa [sub_sub_sub_cancel_right]
      obtain ⟨hwcone, hwnorm⟩ :=
        mem_cone_of_tilted N n L P T (y - z) (w - z) hL0 hL1 htilt hcon hwv
      exact ⟨by rwa [mem_closedBall, dist_eq_norm], hwcone⟩
    have h2s : 2 * ‖y - z‖ ≤ 1 / ((k : ℝ) + 1) := by linarith
    have hγs : L / 8 * ‖y - z‖ ≤ 1 / ((k : ℝ) + 1) :=
      (mul_le_mul_of_nonneg_right (by linarith) hs.le).trans h2s
    have hchain := ((hy (L / 8 * ‖y - z‖) (by positivity) hγs).1.trans
      (measure_mono (μ := μ) hsub)).trans (hz (2 * ‖y - z‖) (by positivity) h2s).2
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hchain
    have h16 : (L / 16) ^ n * (2 * ‖y - z‖) ^ n = (L / 8 * ‖y - z‖) ^ n := by
      rw [← mul_pow]
      ring
    have heq : 1 / ((m : ℝ) + 1) * ((L / 16) ^ n / 2) * (2 * ‖y - z‖) ^ n =
        1 / ((m : ℝ) + 1) * (L / 8 * ‖y - z‖) ^ n / 2 := by
      rw [← h16]
      ring
    have hpos : 0 < 1 / ((m : ℝ) + 1) * (L / 8 * ‖y - z‖) ^ n := by positivity
    linarith
  choose Γ hΓclosed hΓgraph hΓcover using fun m k : ℕ ↦
    exists_closed_cover_of_local_graph N n L (1 / ((k : ℝ) + 1) / 2) P (E m k)
      (by positivity) (hgraph m k)
  refine ⟨fun i ↦ Γ i.unpair.1 i.unpair.2.unpair.1 i.unpair.2.unpair.2, fun i ↦ hΓclosed _ _ _,
    fun i ↦ hΓgraph _ _ _, fun x hx ↦ ?_⟩
  obtain ⟨m, k, hmk⟩ := hcover x hx
  obtain ⟨j, hj⟩ := hΓcover m k x hmk
  refine ⟨Nat.pair m (Nat.pair k j), ?_⟩
  simpa only [Nat.unpair_pair] using hj

theorem tangent_points_lipschitz_graph_cover :
    ∀ (N n : ℕ) (L : ℝ), 0 < L → L ≤ 1 → ∀ (U : Set (EuclideanSpace ℝ (Fin N))) (V : Varifold n U)
      (P : Grassmannian n (EuclideanSpace ℝ (Fin N))), ∃ Γ : ℕ → Set (EuclideanSpace ℝ (Fin N)), (∀ i, IsClosed (Γ i)) ∧
        (∀ i, ∀ y ∈ Γ i, ∀ z ∈ Γ i,
          ‖(y - z) - P.starProjection (y - z)‖ ≤ L * ‖P.starProjection (y - z)‖) ∧
        ∀ (x : EuclideanSpace ℝ (Fin N)) (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ →
          (∀ v : EuclideanSpace ℝ (Fin N),
            ‖T.starProjection v - P.starProjection v‖ ≤ L / 4 * ‖v‖) →
          ∃ i, x ∈ Γ i := by
  intro N n L hL0 hL1 U V P
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1
      (countable_setOf_hasTangentPlane_zero N U V)
    refine ⟨fun i ↦ {f i}, fun i ↦ isClosed_singleton, ?_, fun x T θ hx _ ↦ ?_⟩
    · intro i y hy z hz
      rw [Set.mem_singleton_iff.1 hy, Set.mem_singleton_iff.1 hz, sub_self]
      simp
    · obtain ⟨i, hi⟩ := hf ⟨T, θ, hx⟩
      exact ⟨i, hi.symm⟩
  · refine (exists_closed_lipschitz_graph_cover N n L V.weight P
      {x | ∃ (T : Grassmannian n (EuclideanSpace ℝ (Fin N))) (θ : ℝ), V.hasTangentPlane x T θ ∧
        ∀ v : EuclideanSpace ℝ (Fin N), ‖T.starProjection v - P.starProjection v‖ ≤ L / 4 * ‖v‖}
      hL0 hL1 ?_).imp fun Γ ⟨hΓ, hgraph, hcover⟩ ↦
        ⟨hΓ, hgraph, fun x T θ hx hTP ↦ hcover x ⟨T, θ, hx, hTP⟩⟩
    rintro x ⟨T, θ, hx, hTP⟩
    have hω : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) ≠ 0 :=
      (realUnitBallVolume_pos _).ne'
    obtain ⟨c, hc0, hc⟩ := exists_between (ENNReal.mul_pos (ENNReal.ofReal_pos.2 hx.2.1).ne' hω)
    exact ⟨T, hTP, ⟨c, hc0, eventually_mul_pow_le_weight_closedBall N n U V x T θ hx c hc⟩,
      fun ε hε ↦ eventually_weight_cone_le N n U V x T θ hn hx (L / 16)
        (by positivity) ε hε⟩

end Rectifiable

end DifferentialGeometry.Analysis.GeometricMeasure
