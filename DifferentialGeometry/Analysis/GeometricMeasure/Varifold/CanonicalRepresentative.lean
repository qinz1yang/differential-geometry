/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.MeanCurvature
public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.StationaryCutoff
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.TangentSpace
public import DifferentialGeometry.Analysis.GeometricMeasure.Varifold.Density
public import Mathlib.MeasureTheory.Covering.Vitali

@[expose] public section

section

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

end

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

noncomputable section

variable {n ℓ : ℕ}

private theorem hausdorff_null_of_measure_null_density_ge :
    ∀ (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (A : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (t : ℝ), IsFiniteMeasureOnCompacts μ → 0 < t → μ A = 0 →
    (∀ x ∈ A, ∃ s : ℝ, t ≤ s ∧ Tendsto (fun ρ ↦ μ.real (closedBall x ρ) /
      (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 s)) →
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) A = 0 := by
  intro μ A t hμ ht hA hdens
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨c, hc, hct⟩ : ∃ c : ℝ, 0 < c ∧ c = t / 2 * euclideanUnitBallVolume n := ⟨_, by positivity, rfl⟩
  obtain ⟨K, hK, hKc⟩ : ∃ K : ℝ, 0 < K ∧ K * c = 10 ^ n :=
    ⟨10 ^ n / c, by positivity, div_mul_cancel₀ _ hc.ne'⟩
  have hlow : ∀ x ∈ A, ∀ η > 0, ∃ ρ, 0 < ρ ∧ ρ < η ∧
      ENNReal.ofReal (c * ρ ^ n) ≤ μ (closedBall x ρ) := by
    intro x hx η hη
    obtain ⟨s, hts, hs⟩ := hdens x hx
    obtain ⟨ρ, hρq, hρ⟩ :=
      ((hs.eventually (lt_mem_nhds (by linarith : t / 2 < s))).and (Ioo_mem_nhdsGT hη)).exists
    refine ⟨ρ, hρ.1, hρ.2, ?_⟩
    rw [lt_div_iff₀ (mul_pos hω (pow_pos hρ.1 n))] at hρq
    rw [← ofReal_measureReal (measure_closedBall_lt_top (μ := μ)).ne, hct, mul_assoc]
    exact ENNReal.ofReal_le_ofReal hρq.le
  suffices h : (μH[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) A = 0 by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, h, smul_zero]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
  have hεK : μ A < ε / ENNReal.ofReal K := hA ▸ ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
  obtain ⟨O, hAO, hO, hμO⟩ := Set.exists_isOpen_lt_of_lt A _ hεK
  have hcover : ∀ δ : ℝ, 0 < δ → ∃ U : Set (EuclideanSpace ℝ (Fin (n + ℓ))), U.Countable ∧
      ∃ R : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ, (∀ b ∈ U, 0 < R b ∧ R b ≤ δ) ∧
        A ⊆ ⋃ b ∈ U, closedBall b (5 * R b) ∧
        ∑' b : U, ediam (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (5 * R b)) ^ (n : ℝ) ≤ ε := by
    intro δ hδ
    have hex : ∀ x, ∃ ρ, x ∈ A → 0 < ρ ∧ ρ ≤ δ ∧ closedBall x ρ ⊆ O ∧
        ENNReal.ofReal (c * ρ ^ n) ≤ μ (closedBall x ρ) := by
      intro x
      by_cases hx : x ∈ A
      · obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.mp hO x (hAO hx)
        obtain ⟨ρ, hρ0, hρη, hρμ⟩ := hlow x hx (min δ η) (lt_min hδ hη)
        exact ⟨ρ, fun _ ↦ ⟨hρ0, hρη.le.trans (min_le_left _ _),
          (closedBall_subset_ball (hρη.trans_le (min_le_right _ _))).trans hηO, hρμ⟩⟩
      · exact ⟨0, fun h ↦ absurd h hx⟩
    choose R hR using hex
    obtain ⟨u, huA, hudisj, hucov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall A id R δ
        (fun a ha ↦ (hR a ha).2.1) 5 (by norm_num)
    have hucount : u.Countable := hudisj.countable_of_nonempty_interior fun b hb ↦
      ⟨b, mem_interior.2 ⟨ball b (R b), ball_subset_closedBall, isOpen_ball,
        mem_ball_self (hR b (huA hb)).1⟩⟩
    refine ⟨u, hucount, R, fun b hb ↦ ⟨(hR b (huA hb)).1, (hR b (huA hb)).2.1⟩, ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hbu, hab⟩ := hucov a ha
      exact mem_biUnion hbu (hab (mem_closedBall_self (hR a ha).1.le))
    · calc ∑' b : u, ediam (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (5 * R b)) ^ (n : ℝ)
          ≤ ∑' b : u, ENNReal.ofReal K * μ (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (R b)) := by
            refine ENNReal.tsum_le_tsum fun b ↦ ?_
            obtain ⟨hb0, -, -, hbμ⟩ := hR b (huA b.2)
            have hdiam : ediam (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (5 * R b)) ≤
                ENNReal.ofReal (10 * R b) := by
              refine Metric.ediam_le_of_forall_dist_le fun y hy z hz ↦ ?_
              have := dist_triangle_right y z b
              rw [mem_closedBall] at hy hz
              linarith
            calc ediam (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (5 * R b)) ^ (n : ℝ)
                ≤ ENNReal.ofReal (10 * R b) ^ (n : ℝ) :=
                  ENNReal.rpow_le_rpow hdiam (Nat.cast_nonneg n)
              _ = ENNReal.ofReal (K * (c * R b ^ n)) := by
                rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc, hKc,
                  mul_pow]
              _ = ENNReal.ofReal K * ENNReal.ofReal (c * R b ^ n) := ENNReal.ofReal_mul hK.le
              _ ≤ ENNReal.ofReal K * μ (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (R b)) := by gcongr
        _ = ENNReal.ofReal K * ∑' b : u, μ (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (R b)) :=
            ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal K * μ O := by
            gcongr
            calc ∑' b : u, μ (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (R b))
                ≤ μ (⋃ b : u, closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (R b)) :=
                  tsum_meas_le_meas_iUnion_of_disjoint μ (fun b ↦ measurableSet_closedBall)
                    ((pairwise_subtype_iff_pairwise_set u _).2 hudisj)
              _ ≤ μ O := measure_mono (iUnion_subset fun b ↦ (hR b (huA b.2)).2.2.1)
        _ ≤ ENNReal.ofReal K * (ε / ENNReal.ofReal K) := by gcongr
        _ = ε := ENNReal.mul_div_cancel (by simp [hK]) ENNReal.ofReal_ne_top
  choose U hUc R hR hUcov hUsum using fun m : ℕ ↦ hcover (1 / (m + 1)) Nat.one_div_pos_of_nat
  have : ∀ m, Countable (U m) := fun m ↦ (hUc m).to_subtype
  calc (μH[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) A
      ≤ liminf (fun m ↦ ∑' b : U m,
          ediam (closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (5 * R m b)) ^ (n : ℝ)) atTop := by
        refine Measure.hausdorffMeasure_le_liminf_tsum _ A
          (fun m : ℕ ↦ ENNReal.ofReal (10 * (1 / (m + 1)))) ?_
          (fun m (b : U m) ↦ closedBall (b : EuclideanSpace ℝ (Fin (n + ℓ))) (5 * R m b)) ?_ ?_
        · simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 10)
        · refine Eventually.of_forall fun m b ↦ ?_
          refine Metric.ediam_le_of_forall_dist_le fun y hy z hz ↦ ?_
          have := dist_triangle_right y z b
          have hb := (hR m b b.2).2
          rw [mem_closedBall] at hy hz
          linarith
        · refine Eventually.of_forall fun m a ha ↦ ?_
          obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hUcov m ha)
          exact mem_iUnion.2 ⟨⟨b, hb⟩, hab⟩
    _ ≤ ε := liminf_le_of_frequently_le' (Frequently.of_forall fun m ↦ hUsum m)

namespace Varifold

theorem RectifiableVarifold.canonicalCarrier_restrictOpen
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hU : IsOpen U)
    {Θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hΘ : ∀ ξ ∈ U, Tendsto (fun ρ ↦ V.weight.real (closedBall ξ ρ) /
      (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 (Θ ξ))) :
    (V.restrictOpen hU).canonicalCarrier = {x | x ∈ U ∧ 0 < Θ x} := by
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hw : ∀ ξ ∈ U,
      dimensionalDensityQuotient (V.restrictOpen hU).weight.toOuterMeasure (n : ℝ)
          (Nat.cast_nonneg n) univ ξ =ᶠ[𝓝[>] (0 : ℝ)]
        dimensionalDensityQuotient V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ ξ := by
    intro ξ hξ
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU ξ hξ
    filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ
    have hB : closedBall ξ ρ ⊆ U := (closedBall_subset_ball hρ.2).trans hεU
    have hmeas : MeasurableSet (Prod.fst ⁻¹' closedBall ξ ρ : Set (EuclideanSpace ℝ (Fin (n + ℓ)) ×
        Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))) :=
      measurable_fst measurableSet_closedBall
    have hmass : (V.restrictOpen hU).weight (closedBall ξ ρ) = V.weight (closedBall ξ ρ) := by
      rw [Varifold.weight, RectifiableVarifold.weight,
        Measure.map_apply measurable_fst measurableSet_closedBall,
        Measure.map_apply measurable_fst measurableSet_closedBall]
      change (V.toMeasure.restrict (U ×ˢ univ)) _ = _
      rw [Measure.restrict_apply hmeas]
      congr 1
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, and_true]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hB h⟩⟩
    simp only [dimensionalDensityQuotient, univ_inter, Measure.toOuterMeasure_apply, hmass]
  have hdens : ∀ x ∈ U, HasDimensionalDensityAt (V.restrictOpen hU).weight.toOuterMeasure
      (n : ℝ) (Nat.cast_nonneg n) univ x (ENNReal.ofReal (Θ x)) := by
    intro x hxU
    have hΘ0 : 0 ≤ Θ x := ge_of_tendsto (hΘ x hxU) (by
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      exact div_nonneg measureReal_nonneg (mul_pos hω (pow_pos hρ n)).le)
    have h1 := (tendsto_ballMassQuotient_iff_hasDimensionalDensityAt V.weight x hΘ0).1 (hΘ x hxU)
    rw [HasDimensionalDensityAt] at h1 ⊢
    exact h1.congr' (hw x hxU).symm
  ext x
  constructor
  · rintro ⟨hxU, θ, hθ0, -, hθ⟩
    refine ⟨hxU, ?_⟩
    have h1 := hdens x hxU
    rw [HasDimensionalDensityAt] at h1 hθ
    rw [tendsto_nhds_unique hθ h1] at hθ0
    exact ENNReal.ofReal_pos.1 hθ0
  · rintro ⟨hxU, hpos⟩
    exact ⟨hxU, ENNReal.ofReal (Θ x), ENNReal.ofReal_pos.2 hpos, ENNReal.ofReal_ne_top,
      hdens x hxU⟩

theorem RectifiableVarifold.canonical_representative
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hU : IsOpen U)
    {Θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hΘ : ∀ ξ ∈ U, Tendsto (fun ρ ↦ V.weight.real (closedBall ξ ρ) /
      (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 (Θ ξ))) :
    CountablyRectifiable n (V.restrictOpen hU).canonicalCarrier ∧
    IsLocallyIntegrableMultiplicity n (V.restrictOpen hU).canonicalCarrier Θ ∧
    ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
      (V.restrictOpen hU).canonicalCarrier).withDensity (fun x ↦ ENNReal.ofReal (Θ x)) =
      V.weight.restrict U := by
  rw [V.canonicalCarrier_restrictOpen hU hΘ]
  have hfin : IsFiniteMeasureOnCompacts V.weight := inferInstance
  obtain ⟨M, θ, P, hrect, hθ, hPm, hPt, hV⟩ := V.isRectifiable
  have hEq : V = ofTangentField hrect hθ hPm hPt := RectifiableVarifold.ext hV
  have hw : V.weight = ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).withDensity
      (fun x ↦ ENNReal.ofReal (θ x)) := by
    rw [hEq, ofTangentField_weight]
  have hlim : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      Tendsto (fun r ↦ V.weight.real (closedBall x r) / (euclideanUnitBallVolume n * r ^ n))
        (𝓝[>] 0) (𝓝 (θ x)) := by
    rw [hEq]
    exact RectifiableVarifold.weight_tendsto_density hrect hθ hPm hPt hn
  have hmeas : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := hθ.1
  have hpos : ∀ x ∈ M, 0 < θ x := hθ.2.1
  have hint : ∀ K, IsCompact K → IntegrableOn θ (M ∩ K) μHE[n] := hθ.2.2.2
  have hMU : NullMeasurableSet (M ∩ U) (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
    hmeas.inter hU.measurableSet.nullMeasurableSet
  have hN : ∀ S ⊆ M ∩ U,
      Θ =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S] θ := by
    intro S hS
    refine EventuallyEq.filter_mono ?_ (ae_mono (Measure.restrict_mono hS le_rfl))
    have h2 : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U),
        Tendsto (fun r ↦ V.weight.real (closedBall x r) / (euclideanUnitBallVolume n * r ^ n))
          (𝓝[>] 0) (𝓝 (θ x)) :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hlim
    filter_upwards [ae_restrict_mem₀ hMU, h2] with x hx hx2
    exact tendsto_nhds_unique (hΘ x hx.2) hx2
  have hMc : V.weight Mᶜ = 0 := by
    rw [hw]
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply₀' hmeas, compl_inter_self, measure_empty]
  have hVM : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
      ({x | x ∈ U ∧ 0 < Θ x} \ M) = 0 := by
    have hsub : {x | x ∈ U ∧ 0 < Θ x} \ M ⊆
        ⋃ k : ℕ, {x | x ∈ U ∧ x ∉ M ∧ 1 / ((k : ℝ) + 1) ≤ Θ x} := by
      rintro x ⟨⟨hxU, hx⟩, hxM⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx
      exact mem_iUnion.2 ⟨k, hxU, hxM, hk.le⟩
    refine measure_mono_null hsub (measure_iUnion_null fun k ↦ ?_)
    refine hausdorff_null_of_measure_null_density_ge _ _ (1 / ((k : ℝ) + 1))
      hfin (by positivity) (measure_mono_null (fun x hx ↦ hx.2.1) hMc) ?_
    rintro x ⟨hxU, -, hx⟩
    exact ⟨_, hx, hΘ x hxU⟩
  have hMV : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
      ((M ∩ U) \ {x | x ∈ U ∧ 0 < Θ x}) = 0 := by
    have h : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U),
        0 < Θ x := by
      filter_upwards [hN (M ∩ U) subset_rfl, ae_restrict_mem₀ hMU] with x hx hxM
      rw [hx]
      exact hpos x hxM.1
    rw [ae_iff, Measure.restrict_apply₀' hMU] at h
    refine measure_mono_null ?_ h
    rintro x ⟨⟨hxM, hxU⟩, hx⟩
    exact ⟨fun h ↦ hx ⟨hxU, h⟩, hxM, hxU⟩
  have hae : {x | x ∈ U ∧ 0 < Θ x} =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))]
      M ∩ U := by
    refine ae_eq_set.2 ⟨measure_mono_null ?_ hVM, hMV⟩
    rintro x ⟨hx, hxMU⟩
    exact ⟨hx, fun hxM ↦ hxMU ⟨hxM, hx.1⟩⟩
  refine ⟨?_, ⟨hMU.congr hae.symm, fun x hx ↦ hx.2, ?_, fun K hK ↦ ?_⟩, ?_⟩
  · obtain ⟨M₀, hM₀, F, hF, hcover⟩ := hrect
    refine ⟨M₀ ∪ ({x | x ∈ U ∧ 0 < Θ x} \ M), measure_union_null hM₀ hVM, F, hF,
      fun x hx ↦ ?_⟩
    by_cases hxM : x ∈ M
    · rcases hcover hxM with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hx, hxM⟩)
  · rw [Measure.restrict_congr_set hae]
    exact (hθ.2.2.1.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)).congr
      (hN (M ∩ U) subset_rfl).symm
  · have h : IntegrableOn θ (M ∩ U ∩ K) μHE[n] :=
      (hint K hK).mono_set fun x hx ↦ ⟨hx.1.1, hx.2⟩
    exact (h.congr_fun_ae (hN _ fun x hx ↦ hx.1).symm).congr_set_ae (hae.inter .rfl)
  · rw [hw, Measure.restrict_congr_set hae, restrict_withDensity hU.measurableSet,
      Measure.restrict_restrict hU.measurableSet, inter_comm U M]
    refine withDensity_congr_ae ?_
    filter_upwards [hN (M ∩ U) subset_rfl] with x hx
    rw [hx]

theorem RectifiableVarifold.exists_representation_of_hasMultiplicityGE
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hU : IsOpen U) {α : ℝ}
    (h : (V.restrictOpen hU).hasMultiplicityGE α) :
    ∃ (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)
      (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))
      (hM : CountablyRectifiable n M) (hθ : IsLocallyIntegrableMultiplicity n M θ)
      (hPm : AEMeasurable P ((μHE[n].restrict M).withDensity (fun x ↦ ENNReal.ofReal (θ x))))
      (hPt : ∀ᵐ x ∂(μHE[n].restrict M), HasApproximateTangentSpaceAt n M x (P x).toSubmodule),
      V = RectifiableVarifold.ofTangentField hM hθ hPm hPt ∧
        ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U), α ≤ θ x := by
  obtain ⟨M, θ, P, hM, hθ, hPm, hPt, hV⟩ := V.isRectifiable
  have hEq : V = RectifiableVarifold.ofTangentField hM hθ hPm hPt := RectifiableVarifold.ext hV
  refine ⟨M, θ, P, hM, hθ, hPm, hPt, hEq, ?_⟩
  obtain ⟨M', θ', ⟨-, hloc', P', hP'm, -, hV'⟩, hα⟩ := h
  have hMU : NullMeasurableSet (M ∩ U) (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
    hθ.1.inter hU.measurableSet.nullMeasurableSet
  have hWrest : (V.restrictOpen hU).weight = V.weight.restrict U := by
    change (V.toMeasure.restrict (U ×ˢ univ)).map Prod.fst = (V.toMeasure.map Prod.fst).restrict U
    rw [Measure.restrict_map measurable_fst hU.measurableSet, Set.prod_univ]
  have hW' : (V.restrictOpen hU).weight =
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M').withDensity
        (fun x ↦ ENNReal.ofReal (θ' x)) := by
    have hm : AEMeasurable (fun x ↦ (x, P' x))
        (((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M').withDensity
          (fun x ↦ ENNReal.ofReal (θ' x))) :=
      measurable_id.aemeasurable.prodMk hP'm
    change ((V.restrictOpen hU).toMeasure).map Prod.fst = _
    rw [hV', AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm,
      show (Prod.fst ∘ fun x ↦ (x, P' x)) = id from rfl, Measure.map_id]
  have hW : V.weight.restrict U =
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U)).withDensity
        (fun x ↦ ENNReal.ofReal (θ x)) := by
    rw [hEq, RectifiableVarifold.ofTangentField_weight, restrict_withDensity hU.measurableSet,
      Measure.restrict_restrict hU.measurableSet, inter_comm U M]
  have hD : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U)).withDensity
        (fun x ↦ ENNReal.ofReal (θ x)) =
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M').withDensity
        (fun x ↦ ENNReal.ofReal (θ' x)) := hW.symm.trans (hWrest.symm.trans hW')
  have hfm : AEMeasurable (fun x ↦ ENNReal.ofReal (θ x))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hθ.2.2.1.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
  have hf'm : AEMeasurable (fun x ↦ ENNReal.ofReal (θ' x))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M') :=
    ENNReal.measurable_ofReal.comp_aemeasurable hloc'.2.2.2.1
  have hfpos : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U),
      ENNReal.ofReal (θ x) ≠ 0 := by
    filter_upwards [ae_restrict_mem₀ hMU] with x hx
    exact (ENNReal.ofReal_pos.2 (hθ.2.1 x hx.1)).ne'
  have hf'pos : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M',
      ENNReal.ofReal (θ' x) ≠ 0 := by
    filter_upwards [ae_restrict_mem₀ hloc'.2.1] with x hx
    exact (ENNReal.ofReal_pos.2 (hloc'.2.2.1 x hx)).ne'
  have hνν' : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U) ≪
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M' :=
    (withDensity_absolutelyContinuous' hfm hfpos).trans
      (by rw [hD]; exact withDensity_absolutelyContinuous _ _)
  have hν'ν : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M' ≪
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U) :=
    (withDensity_absolutelyContinuous' hf'm hf'pos).trans
      (by rw [← hD]; exact withDensity_absolutelyContinuous _ _)
  have hsame : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M' =
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U) := by
    have h1 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M' =
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M').restrict (M ∩ U) :=
      (Measure.restrict_eq_self_of_ae_mem (hν'ν.ae_le (ae_restrict_mem₀ hMU))).symm
    have h2 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U) =
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U)).restrict M' :=
      (Measure.restrict_eq_self_of_ae_mem (hνν'.ae_le (ae_restrict_mem₀ hloc'.2.1))).symm
    rw [h1, h2, Measure.restrict_restrict₀ (hMU.mono Measure.restrict_le_self),
      Measure.restrict_restrict₀ (hloc'.2.1.mono Measure.restrict_le_self), inter_comm]
  rw [hsame] at hD hα hf'm
  have hff' : (fun x ↦ ENNReal.ofReal (θ x)) =ᵐ[(μHE[n] :
      Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U)]
      fun x ↦ ENNReal.ofReal (θ' x) := by
    have hcover : (⋃ k : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) k) = univ :=
      iUnion_eq_univ_iff.2 fun x ↦ ⟨⌈‖x‖⌉₊, mem_closedBall_zero_iff.2 (Nat.le_ceil _)⟩
    rw [EventuallyEq, ← Measure.restrict_univ (μ := (μHE[n] :
      Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U)), ← hcover,
      ae_restrict_iUnion_iff]
    intro k
    have hK : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) k) :=
      measurableSet_closedBall
    have hfin : ∫⁻ x, ENNReal.ofReal (θ x) ∂(((μHE[n] :
        Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U)).restrict
          (closedBall 0 k)) ≠ ⊤ := by
      rw [← withDensity_apply _ hK, ← hW, Measure.restrict_apply hK]
      exact ne_top_of_le_ne_top
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) k).measure_lt_top
          (μ := V.weight)).ne (measure_mono inter_subset_left)
    refine (withDensity_eq_iff hfm.restrict hf'm.restrict hfin).1 ?_
    rw [← restrict_withDensity hK, ← restrict_withDensity hK, hD]
  have hαν : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (M ∩ U),
      α ≤ θ' x := hα
  filter_upwards [hff', hαν, ae_restrict_mem₀ hMU] with x h1 h2 h3
  have h4 : ENNReal.ofReal α ≤ ENNReal.ofReal (θ x) := by
    rw [h1]
    exact ENNReal.ofReal_le_ofReal h2
  exact (ENNReal.ofReal_le_ofReal_iff (hθ.2.1 x h3.1).le).1 h4

theorem RectifiableVarifold.canonicalCarrier_eq_support_inter
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hU : IsOpen U)
    {Θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hΘ : ∀ ξ ∈ U, Tendsto (fun ρ ↦ V.weight.real (closedBall ξ ρ) /
      (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 (Θ ξ)))
    (hUSC : UpperSemicontinuousOn Θ U) {α : ℝ} (hα : 0 < α)
    (hmult : (V.restrictOpen hU).hasMultiplicityGE α) :
    (V.restrictOpen hU).canonicalCarrier = V.support ∩ U ∧
      ∀ x ∈ (V.restrictOpen hU).canonicalCarrier, α ≤ Θ x := by
  obtain ⟨M, θ, P, hM, hθ', hPm, hPt, hVeq, hθ⟩ :=
    V.exists_representation_of_hasMultiplicityGE hU hmult
  rw [V.canonicalCarrier_restrictOpen hU hΘ]
  have hae : ∀ᵐ x ∂V.weight, x ∈ U → α ≤ Θ x := by
    have hθU : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
        x ∈ U → α ≤ θ x := by
      rw [← ae_restrict_iff' hU.measurableSet, Measure.restrict_restrict hU.measurableSet,
        Set.inter_comm]
      exact hθ
    have hac : V.weight ≪ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M := by
      rw [hVeq, ofTangentField_weight]
      exact withDensity_absolutelyContinuous _ _
    refine hac.ae_le ?_
    filter_upwards [RectifiableVarifold.weight_tendsto_density hM hθ' hPm hPt hn, hθU]
      with x hx hxθ hxU
    rw [← hVeq] at hx
    rw [tendsto_nhds_unique (hΘ x hxU) hx]
    exact hxθ hxU
  have hsupp : ∀ x ∈ V.support ∩ U, α ≤ Θ x := by
    rintro x ⟨hx, hxU⟩
    by_contra hlt
    rw [not_le] at hlt
    have hev := upperSemicontinuousWithinAt_iff.1 (upperSemicontinuousOn_iff.1 hUSC x hxU) α hlt
    rw [hU.nhdsWithin_eq hxU] at hev
    have hpos :=
      (Measure.mem_support_iff_forall x).1 hx _ (Filter.inter_mem (hU.mem_nhds hxU) hev)
    refine hpos.ne' (measure_mono_null ?_ (ae_iff.1 hae))
    rintro y ⟨hyU, hy⟩ h
    exact (not_le.2 hy) (h hyU)
  have hcarrier : ∀ x ∈ {x | x ∈ U ∧ 0 < Θ x}, x ∈ V.support := by
    rintro x ⟨hxU, hx⟩
    refine (Metric.nhds_basis_closedBall.mem_measureSupport (μ := V.weight)).2 fun r hr ↦ ?_
    obtain ⟨ρ, hρq, hρr⟩ := ((Filter.Tendsto.eventually (hΘ x hxU) (lt_mem_nhds hx)).and
      (Ioo_mem_nhdsGT hr)).exists
    have hρ : V.weight (closedBall x ρ) ≠ 0 := by
      intro h
      rw [Measure.real, h, ENNReal.toReal_zero, zero_div] at hρq
      exact lt_irrefl _ hρq
    exact (pos_iff_ne_zero.2 hρ).trans_le (measure_mono (closedBall_subset_closedBall hρr.2.le))
  exact ⟨Set.Subset.antisymm (fun x hx ↦ ⟨hcarrier x hx, hx.1⟩)
    fun x hx ↦ ⟨hx.2, hα.trans_le (hsupp x hx)⟩, fun x hx ↦ hsupp x ⟨hcarrier x hx, hx.1⟩⟩

theorem RectifiableVarifold.lp_support_representation
    (V : RectifiableVarifold (E := EuclideanSpace ℝ (Fin (n + ℓ))) n) (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {H : EuclideanSpace ℝ (Fin (n + ℓ)) →
      EuclideanSpace ℝ (Fin (n + ℓ))} {p : ℝ}
    (hU : IsOpen U) (hH : V.toVarifold.hasGeneralizedMeanCurvatureIn U H) (hp : (n : ℝ) < p)
    (hLp : ∀ K, IsCompact K → K ⊆ U → MemLp H (ENNReal.ofReal p) (V.weight.restrict K))
    (hmult : (V.restrictOpen hU).hasMultiplicityGE 1) :
    ∃ Θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ,
      (∀ ξ ∈ U, Tendsto (fun ρ ↦ V.weight.real (closedBall ξ ρ) /
        (euclideanUnitBallVolume n * ρ ^ n)) (𝓝[>] 0) (𝓝 (Θ ξ))) ∧
      UpperSemicontinuousOn Θ U ∧ (∀ x ∈ V.support ∩ U, 1 ≤ Θ x) ∧
      CountablyRectifiable n (V.support ∩ U) ∧ IsLocallyIntegrableMultiplicity n (V.support ∩ U) Θ ∧
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (V.support ∩ U)).withDensity
        (fun x ↦ ENNReal.ofReal (Θ x)) = V.weight.restrict U := by
  obtain ⟨M, θ, P, hM, hθ', hPm, hPt, hVeq, -⟩ :=
    V.exists_representation_of_hasMultiplicityGE hU hmult
  have hP : V.HasAETangentPlane M P := by
    rw [hVeq]
    exact ofTangentField_hasAETangentPlane hM hθ' hPm hPt
  obtain ⟨Θ, hΘ, hUSC⟩ := V.exists_density_of_lp hP hn hU hH hp hLp
  obtain ⟨hPair, hInt, hWeight⟩ := V.canonical_representative hn hU hΘ
  obtain ⟨hCarrier, hOne⟩ := V.canonicalCarrier_eq_support_inter hn hU hΘ hUSC one_pos hmult
  rw [hCarrier] at hPair hInt hWeight hOne
  exact ⟨Θ, hΘ, hUSC, hOne, hPair, hInt, hWeight⟩

end Varifold

end

end DifferentialGeometry.Analysis.GeometricMeasure
