/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.MeanCurvature
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.StationaryCutoff

@[expose] public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace Varifold

theorem RectifiableVarifold.hasGeneralizedMeanCurvatureIn_zero_of_stationaryOn
    {V : RectifiableVarifold (E := E) n} {U : Set E} (hV : V.toVarifold.stationaryOn U) :
    V.toVarifold.hasGeneralizedMeanCurvatureIn U 0 := by
  refine ⟨locallyIntegrableOn_zero, fun X ↦ ?_⟩
  have h := hV ⟨X.toFun, X.contDiff, X.compactSupport, subset_univ _⟩ X.support_subset
  simp only [meanCurvaturePairing, Pi.zero_apply, inner_zero_right, integral_zero, neg_zero]
  exact h

theorem RectifiableVarifold.stationary_density_formula
    (V : RectifiableVarifold (E := E) n) {M : Set E} {P : E → Grassmannian n E}
    (hP : V.HasAETangentPlane M P) {U : Set E} {ξ : E} {R : ℝ}
    (hU : IsOpen U) (hV : V.toVarifold.stationaryOn U) (hball : closedBall ξ R ⊆ U)
    (hR : 0 < R) :
    MonotoneOn (fun ρ ↦ V.weight.real (closedBall ξ ρ) / ρ ^ n) (Ioo 0 R) ∧
    ∃ θ : ℝ, Tendsto (fun ρ ↦ V.weight.real (closedBall ξ ρ) /
        (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 θ) ∧
      ∀ ρ ∈ Ioo 0 R,
        IntegrableOn (fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 /
          ‖x - ξ‖ ^ n) (closedBall ξ ρ) V.weight ∧
        V.weight.real (closedBall ξ ρ) / (euclideanUnitBallVolume n * ρ ^ n) - θ =
          (euclideanUnitBallVolume n)⁻¹ * ∫ x in closedBall ξ ρ,
            ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n ∂V.weight := by
  have hH0 : V.toVarifold.hasGeneralizedMeanCurvatureIn U 0 :=
    RectifiableVarifold.hasGeneralizedMeanCurvatureIn_zero_of_stationaryOn hV
  set w : E → ℝ := fun x ↦ ‖(P x).normalProjection (x - ξ)‖ ^ 2 / ‖x - ξ‖ ^ 2 / ‖x - ξ‖ ^ n
    with hw
  have hid : ∀ σ ρ : ℝ, 0 < σ → σ ≤ ρ → ρ < R →
      IntegrableOn w (closedBall ξ ρ \ closedBall ξ σ) V.weight ∧
      V.weight.real (closedBall ξ ρ) / ρ ^ n - V.weight.real (closedBall ξ σ) / σ ^ n =
        ∫ x in closedBall ξ ρ \ closedBall ξ σ, w x ∂V.weight := by
    intro σ ρ hσ hσρ hρR
    obtain ⟨-, hint, heq⟩ := V.monotonicity_identity hP hU hH0
      ((closedBall_subset_closedBall hρR.le).trans hball) hσ hσρ
    simp only [Pi.zero_apply, inner_zero_right, integral_zero, zero_div, add_zero] at heq
    exact ⟨hint, heq⟩
  set μ := V.weight
  set a : ℝ → ℝ := fun ρ ↦ μ.real (closedBall ξ ρ) / ρ ^ n with ha
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ by positivity
  have hwξ : w ξ = 0 := by simp [hw]
  have ha0 : ∀ ρ, 0 < ρ → 0 ≤ a ρ := fun ρ hρ ↦
    div_nonneg measureReal_nonneg (pow_nonneg hρ.le _)
  have hQ : ∀ ρ, μ.real (closedBall ξ ρ) / (euclideanUnitBallVolume n * ρ ^ n) =
      (euclideanUnitBallVolume n)⁻¹ * a ρ := by
    intro ρ
    simp only [ha, div_eq_mul_inv, mul_inv]
    ring
  have hmono : MonotoneOn a (Ioo 0 R) := by
    intro σ hσ ρ hρ hσρ
    have h := (hid σ ρ hσ.1 hσρ hρ.2).2
    have hnn : 0 ≤ ∫ x in closedBall ξ ρ \ closedBall ξ σ, w x ∂μ :=
      setIntegral_nonneg (measurableSet_closedBall.diff measurableSet_closedBall)
        fun x _ ↦ hw0 x
    change a ρ - a σ = _ at h
    linarith
  set L := sInf (a '' Ioo 0 R)
  have hbdd : BddBelow (a '' Ioo 0 R) := ⟨0, by
    rintro _ ⟨ρ, hρ, rfl⟩
    exact ha0 ρ hρ.1⟩
  have hLle : ∀ s ∈ Ioo 0 R, L ≤ a s := fun s hs ↦ csInf_le hbdd (mem_image_of_mem _ hs)
  have hT : Tendsto a (𝓝[>] 0) (𝓝 L) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right ⟨R / 2, by positivity, by linarith⟩ hmono hbdd
  have hT' : Tendsto (fun ρ ↦ μ.real (closedBall ξ ρ) / (euclideanUnitBallVolume n * ρ ^ n))
      (𝓝[>] 0) (𝓝 ((euclideanUnitBallVolume n)⁻¹ * L)) := by
    simp_rw [hQ]
    exact hT.const_mul _
  refine ⟨hmono, (euclideanUnitBallVolume n)⁻¹ * L, hT', fun ρ hρ' ↦ ?_⟩
  obtain ⟨hρ, hρR⟩ := hρ'
  set s : ℕ → ℝ := fun k ↦ ρ / (k + 1) with hs
  have hs0 : ∀ k, 0 < s k := fun k ↦ by positivity
  have hsρ : ∀ k, s k ≤ ρ := fun k ↦ div_le_self hρ.le (by norm_cast; omega)
  have hsanti : Antitone s := fun i j hij ↦ by
    simp only [hs]
    gcongr
  have hts : Tendsto s atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ρ
    rw [mul_zero] at this
    refine this.congr fun k ↦ ?_
    simp only [hs]
    ring
  have hsT : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hts, Eventually.of_forall hs0⟩
  set A : ℕ → Set (E) := fun k ↦ closedBall ξ ρ \ closedBall ξ (s k) with hA
  have hAmono : Monotone A := fun i j hij ↦
    sdiff_subset_sdiff_right (closedBall_subset_closedBall (hsanti hij))
  have hAmeas : ∀ k, MeasurableSet (A k) := fun k ↦
    measurableSet_closedBall.diff measurableSet_closedBall
  have hAint : ∀ k, IntegrableOn w (A k) μ := fun k ↦ (hid (s k) ρ (hs0 k) (hsρ k) hρR).1
  have hAeq : ∀ k, ∫ x in A k, w x ∂μ = a ρ - a (s k) := fun k ↦
    (hid (s k) ρ (hs0 k) (hsρ k) hρR).2.symm
  have hUnion : (⋃ k, A k) = closedBall ξ ρ \ {ξ} := by
    ext x
    simp only [hA, mem_iUnion, Set.mem_sdiff, mem_closedBall, mem_singleton_iff, not_le]
    constructor
    · rintro ⟨k, hxρ, hxk⟩
      refine ⟨hxρ, fun hx ↦ ?_⟩
      rw [hx, dist_self] at hxk
      exact lt_irrefl _ ((hs0 k).trans hxk)
    · rintro ⟨hxρ, hxξ⟩
      obtain ⟨k, hk⟩ := (hts.eventually (gt_mem_nhds (dist_pos.2 hxξ))).exists
      exact ⟨k, hxρ, hk⟩
  have hlin : ∀ k, ∫⁻ x in A k, ENNReal.ofReal (w x) ∂μ = ENNReal.ofReal (a ρ - a (s k)) := by
    intro k
    rw [← hAeq k, ofReal_integral_eq_lintegral_ofReal (hAint k)
      (Eventually.of_forall fun x ↦ hw0 x)]
  have hlinU : ∫⁻ x in ⋃ k, A k, ENNReal.ofReal (w x) ∂μ ≤ ENNReal.ofReal (a ρ - L) := by
    rw [setLIntegral_iUnion_of_directed _ hAmono.directed_le]
    refine iSup_le fun k ↦ ?_
    rw [hlin k]
    exact ENNReal.ofReal_le_ofReal (by linarith [hLle (s k) ⟨hs0 k, (hsρ k).trans_lt hρR⟩])
  have hintU : IntegrableOn w (⋃ k, A k) μ := by
    refine ⟨aestronglyMeasurable_iUnion_iff.2 fun k ↦ (hAint k).1, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ hw0 x)]
    exact hlinU.trans_lt ENNReal.ofReal_lt_top
  have hintξ : IntegrableOn w {ξ} μ :=
    (integrableOn_singleton_iff (hfx := enorm_ne_top)).2 (Or.inl (by rw [hwξ, enorm_zero]))
  have hballρ : closedBall ξ ρ = (⋃ k, A k) ∪ {ξ} := by
    rw [hUnion, sdiff_union_self, union_eq_left.2 (singleton_subset_iff.2
      (mem_closedBall_self hρ.le))]
  have hint : IntegrableOn w (closedBall ξ ρ) μ := by
    rw [hballρ]
    exact hintU.union hintξ
  have hvalU : ∫ x in ⋃ k, A k, w x ∂μ = a ρ - L := by
    refine tendsto_nhds_unique (tendsto_setIntegral_of_monotone hAmeas hAmono hintU) ?_
    simp_rw [hAeq]
    exact tendsto_const_nhds.sub (hT.comp hsT)
  have hvalξ : ∫ x in ({ξ} : Set (E)), w x ∂μ = 0 := by
    rw [setIntegral_congr_fun (measurableSet_singleton ξ) (g := fun _ ↦ (0 : ℝ))
      (fun x hx ↦ by rw [mem_singleton_iff.1 hx]; exact hwξ)]
    simp
  have hdisj : Disjoint (⋃ k, A k) {ξ} := by
    rw [hUnion]
    exact disjoint_sdiff_left
  have hval : ∫ x in closedBall ξ ρ, w x ∂μ = a ρ - L := by
    rw [hballρ, setIntegral_union hdisj (measurableSet_singleton ξ) hintU hintξ, hvalU, hvalξ,
      add_zero]
  refine ⟨hint, ?_⟩
  rw [hQ, hval]
  ring

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
