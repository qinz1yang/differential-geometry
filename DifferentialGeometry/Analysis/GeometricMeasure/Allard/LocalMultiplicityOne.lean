/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Monotonicity.LpMonotonicity
public import Mathlib.MeasureTheory.Covering.Besicovitch

@[expose] public section

open MeasureTheory Metric Set Filter Topology EuclideanSpace
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure

open DifferentialGeometry.Analysis.GeometricMeasure.Varifold
open DifferentialGeometry.Analysis.GeometricMeasure.Rectifiable
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

section Translation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem Rectifiable.hasWeightedApproximateTangentSpaceAt_preimage_add_iff {n : ℕ} {M : Set E}
    {θ : E → ℝ} {x c : E} {P : Submodule ℝ E} :
    HasWeightedApproximateTangentSpaceAt n ((fun y => y + c) ⁻¹' M) (fun y => θ (y + c)) x P ↔
      HasWeightedApproximateTangentSpaceAt n M θ (x + c) P := by
  have hset : ∀ r : ℝ, blowUp x r '' ((fun y => y + c) ⁻¹' M) = blowUp (x + c) r '' M := by
    intro r
    ext w
    simp only [mem_image, mem_preimage, blowUp]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y + c, hy, by rw [add_sub_add_right_eq_sub]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y - c, by rwa [sub_add_cancel], by rw [sub_sub, add_comm c x]⟩
  unfold HasWeightedApproximateTangentSpaceAt
  refine and_congr_right fun _ => forall_congr' fun f => tendsto_congr fun r => ?_
  simp only [hset r, add_right_comm x _ c]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Rectifiable.CountablyRectifiable.preimage_add {n : ℕ} {M : Set E}
    (hM : CountablyRectifiable n M) (c : E) : CountablyRectifiable n ((fun y => y + c) ⁻¹' M) := by
  have hτ : MeasurePreserving (fun y : E => y + c) μHE[n] μHE[n] :=
    (IsometryEquiv.addRight c).measurePreserving_euclideanHausdorffMeasure n
  obtain ⟨M₀, hM₀, F, hF, hcover⟩ := hM
  refine ⟨(fun y => y + c) ⁻¹' M₀, ?_, fun j z => F j z - c, fun j => ?_, fun y hy => ?_⟩
  · rw [hτ.measure_preimage_emb (measurableEmbedding_addRight c)]
    exact hM₀
  · obtain ⟨K, hK⟩ := hF j
    exact ⟨K + 0, hK.sub (LipschitzWith.const c)⟩
  · rcases hcover hy with h | h
    · exact Or.inl h
    · obtain ⟨j, z, hz⟩ := mem_iUnion.1 h
      exact Or.inr (mem_iUnion.2 ⟨j, z, by simp [hz]⟩)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Varifold.isLocallyIntegrableMultiplicityOn.preimage_add {n : ℕ} {U M : Set E}
    {θ : E → ℝ} (h : isLocallyIntegrableMultiplicityOn n U M θ) (c : E) :
    isLocallyIntegrableMultiplicityOn n ((fun y => y + c) ⁻¹' U) ((fun y => y + c) ⁻¹' M)
      (fun y => θ (y + c)) := by
  have hτ : MeasurePreserving (fun y : E => y + c) μHE[n] μHE[n] :=
    (IsometryEquiv.addRight c).measurePreserving_euclideanHausdorffMeasure n
  have hτe : MeasurableEmbedding (fun y : E => y + c) := measurableEmbedding_addRight c
  obtain ⟨hMU, hM, hpos, hθm, hint⟩ := h
  refine ⟨preimage_mono hMU, hM.preimage hτ.quasiMeasurePreserving, fun y hy => hpos (y + c) hy,
    ((hτ.restrict_preimage_emb hτe M).aemeasurable_comp_iff hτe).2 hθm, fun K hK hKU => ?_⟩
  have h := (hτ.integrableOn_comp_preimage hτe).2 (hint ((fun y => y + c) '' K)
    (hK.image (continuous_add_const c)) (by rintro _ ⟨k, hk, rfl⟩; exact hKU hk))
  rwa [preimage_inter, hτe.injective.preimage_image] at h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem hasDimensionalDensityAt_of_tendsto_measure_closedBall_div {n : ℕ}
    {μ : Measure E} {x : E}
    {t : ℝ≥0∞} (h : Tendsto (fun r : ℝ ↦ μ (closedBall x r) /
      ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 t)) :
    HasDimensionalDensityAt μ.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ x t := by
  have hvol : realUnitBallVolume (n : ℝ) (Nat.cast_nonneg n) =
      ENNReal.ofReal (euclideanUnitBallVolume n) := by
    rw [realUnitBallVolume_eq, euclideanUnitBallVolume]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 2
    ring
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [dimensionalDensityQuotient, univ_inter, hvol, ENNReal.rpow_natCast,
    ← ENNReal.ofReal_pow (le_of_lt hr), ← ENNReal.ofReal_mul (euclideanUnitBallVolume_pos n).le]
  rfl

end Translation

namespace Allard

variable {n ℓ : ℕ}

private theorem finAddEquivProd_symm_eq (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin ℓ)) :
    finAddEquivProd.symm (x, y) = WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y)) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i <;> simp

theorem norm_finAddEquivProd_symm_sq (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin ℓ)) :
    ‖(finAddEquivProd.symm (x, y) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  simp

theorem norm_le_norm_finAddEquivProd_symm (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin ℓ)) :
    ‖x‖ ≤ ‖(finAddEquivProd.symm (x, y) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [norm_finAddEquivProd_symm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem euclideanHausdorffMeasure_restrict_submodule_closedBall (hn : 1 ≤ n)
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (hP : Module.finrank ℝ P = n) {s : ℝ}
    (hs : 0 ≤ s) :
    ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
      (P : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) (closedBall 0 s) =
      ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n) := by
  have : Nontrivial P := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hrange : range (P.subtypeₗᵢ : P → EuclideanSpace ℝ (Fin (n + ℓ))) =
      (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
    ext x
    simp
  rw [← hrange, ← P.subtypeₗᵢ.isometry.map_euclideanHausdorffMeasure,
    Measure.map_apply P.subtypeₗᵢ.continuous.measurable measurableSet_closedBall]
  have hpre : (P.subtypeₗᵢ : P → EuclideanSpace ℝ (Fin (n + ℓ))) ⁻¹'
      closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) s = closedBall (0 : P) s := by
    ext x
    simp [mem_closedBall, dist_eq_norm]
  have hvol : (μHE[n] : Measure P) = volume := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := P)
    rwa [hP] at h
  rw [hpre, hvol, InnerProductSpace.volume_closedBall, hP, ← ENNReal.ofReal_pow hs,
    ← ENNReal.ofReal_mul (by positivity), euclideanUnitBallVolume, mul_comm]

private theorem uniform_first_order_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 1 u U) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ closedBall x₀ η ⊆ U ∧ ∀ x ∈ closedBall x₀ η, ∀ y ∈ closedBall x₀ η,
      ‖u x - u y - fderiv ℝ u x₀ (x - y)‖ ≤ ε * ‖x - y‖ := by
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ u z := fun z hz =>
    (hu.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  have hca : ContinuousAt (fderiv ℝ u) x₀ :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds hx₀)
  obtain ⟨η₁, hη₁, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  obtain ⟨η₂, hη₂, hclose⟩ := Metric.continuousAt_iff.1 hca ε hε
  have hη : min η₁ η₂ / 2 < min η₁ η₂ := half_lt_self (lt_min hη₁ hη₂)
  have hsub : closedBall x₀ (min η₁ η₂ / 2) ⊆ U := fun z hz =>
    hball (mem_ball.2 ((mem_closedBall.1 hz).trans_lt (hη.trans_le (min_le_left η₁ η₂))))
  refine ⟨min η₁ η₂ / 2, half_pos (lt_min hη₁ hη₂), hsub, fun x hx y hy => ?_⟩
  refine (convex_closedBall x₀ _).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hdiff z (hsub hz)).hasFDerivAt.hasFDerivWithinAt) (fun z hz => ?_) hy hx
  rw [← dist_eq_norm]
  exact (hclose ((mem_closedBall.1 hz).trans_lt (hη.trans_le (min_le_right η₁ η₂)))).le

private theorem graph_measure_closedBall_pinching (hn : 1 ≤ n) {R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    (hu : ContDiffOn ℝ 1 u (ball 0 R)) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r ≤ η →
      ENNReal.ofReal ((1 - ε) ^ n / (1 + ε) ^ n * (euclideanUnitBallVolume n * r ^ n)) ≤
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
            (graphOver u (ball 0 R) ∩ closedBall (finAddEquivProd.symm (x₀, u x₀)) r) ∧
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
          (graphOver u (ball 0 R) ∩ closedBall (finAddEquivProd.symm (x₀, u x₀)) r) ≤
        ENNReal.ofReal ((1 + ε) ^ n / (1 - ε) ^ n * (euclideanUnitBallVolume n * r ^ n)) := by
  set P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) := fderiv ℝ u x₀ with hP
  have h1ε : 0 < 1 - ε := by linarith
  have gp_sub : ∀ (x x' : EuclideanSpace ℝ (Fin n)) (y y' : EuclideanSpace ℝ (Fin ℓ)),
      (finAddEquivProd.symm (x, y) : EuclideanSpace ℝ (Fin (n + ℓ))) -
          finAddEquivProd.symm (x', y') = finAddEquivProd.symm (x - x', y - y') :=
      fun x x' y y' => by
    rw [← map_sub, Prod.mk_sub_mk]
  have gp_add : ∀ (x x' : EuclideanSpace ℝ (Fin n)) (y y' : EuclideanSpace ℝ (Fin ℓ)),
      (finAddEquivProd.symm (x + x', y + y') : EuclideanSpace ℝ (Fin (n + ℓ))) =
        finAddEquivProd.symm (x, y) + finAddEquivProd.symm (x', y') := fun x x' y y' => by
    rw [← map_add, Prod.mk_add_mk]
  have gp_smul : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)),
      (finAddEquivProd.symm (c • x, c • y) : EuclideanSpace ℝ (Fin (n + ℓ))) =
        c • finAddEquivProd.symm (x, y) := fun c x y => by
    rw [← map_smul, Prod.smul_mk]
  have gp_norm : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)),
      ‖(finAddEquivProd.symm (x, y) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
    norm_finAddEquivProd_symm_sq
  have gp_le : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)),
      ‖x‖ ≤ ‖(finAddEquivProd.symm (x, y) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ :=
    norm_le_norm_finAddEquivProd_symm
  have gp_zero : ∀ y : EuclideanSpace ℝ (Fin ℓ),
      ‖(finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), y) :
          EuclideanSpace ℝ (Fin (n + ℓ)))‖ = ‖y‖ := by
    intro y
    have h := gp_norm 0 y
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  let π : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin n) := fun w => WithLp.toLp 2
      (fun i : Fin n => w (Fin.castAdd ℓ i))
  have hπ : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), π
      (finAddEquivProd.symm (x, y)) = x := by
    intro x y
    ext i
    simp [π]
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)) :=
    { toFun := fun v => finAddEquivProd.symm (v, P v)
      map_add' := fun v w => by
        simp only [map_add]
        exact gp_add v w (P v) (P w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply]
        exact gp_smul c v (P v) }
  have hL : ∀ v, L v = finAddEquivProd.symm (v, P v) := fun v => rfl
  have hLle : ∀ v, ‖v‖ ≤ ‖L v‖ := fun v => gp_le v (P v)
  have hLinj : Function.Injective L := by
    intro v w h
    have := hLle (v - w)
    rw [map_sub, h, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hπL : ∀ v, π (L v) = v := fun v => hπ v (P v)
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)) := fun x =>
    finAddEquivProd.symm (x, u x)
  have hπG : ∀ x, π (G x) = x := fun x => hπ x (u x)
  have hGsub : ∀ x x', G x - G x' = finAddEquivProd.symm (x - x', u x - u x') :=
    fun x x' => gp_sub _ _ _ _
  have hGdist : ∀ x x', ‖x - x'‖ ≤ ‖G x - G x'‖ := by
    intro x x'
    rw [hGsub]
    exact gp_le _ _
  obtain ⟨η₀, hη₀, hB, hest⟩ :=
    uniform_first_order_of_contDiffOn isOpen_ball hu hx₀ hε
  have hGL : ∀ x ∈ closedBall x₀ η₀, ∀ x' ∈ closedBall x₀ η₀,
      ‖G x - G x' - L (x - x')‖ ≤ ε * ‖L (x - x')‖ := by
    intro x hx x' hx'
    have h1 : G x - G x' - L (x - x') = finAddEquivProd.symm (0, u x - u x' - P (x - x')) := by
      rw [hGsub, hL, gp_sub, sub_self]
    rw [h1, gp_zero]
    exact (hest x hx x' hx').trans (mul_le_mul_of_nonneg_left (hLle _) hε.le)
  have hup : ∀ x ∈ closedBall x₀ η₀, ∀ x' ∈ closedBall x₀ η₀,
      ‖G x - G x'‖ ≤ (1 + ε) * ‖L (x - x')‖ := by
    intro x hx x' hx'
    calc ‖G x - G x'‖ = ‖(G x - G x' - L (x - x')) + L (x - x')‖ := by rw [sub_add_cancel]
      _ ≤ ‖G x - G x' - L (x - x')‖ + ‖L (x - x')‖ := norm_add_le _ _
      _ ≤ ε * ‖L (x - x')‖ + ‖L (x - x')‖ := by gcongr; exact hGL x hx x' hx'
      _ = (1 + ε) * ‖L (x - x')‖ := by ring
  have hlow : ∀ x ∈ closedBall x₀ η₀, ∀ x' ∈ closedBall x₀ η₀,
      (1 - ε) * ‖L (x - x')‖ ≤ ‖G x - G x'‖ := by
    intro x hx x' hx'
    have : ‖L (x - x')‖ ≤ ‖G x - G x'‖ + ‖G x - G x' - L (x - x')‖ := by
      calc ‖L (x - x')‖ = ‖(G x - G x') - (G x - G x' - L (x - x'))‖ := by rw [sub_sub_cancel]
        _ ≤ _ := norm_sub_le _ _
    nlinarith [hGL x hx x' hx']
  refine ⟨(1 - ε) * η₀, mul_pos h1ε hη₀, ?_⟩
  intro r hr hrη
  have hrη₀ : r / (1 - ε) ≤ η₀ := by rw [div_le_iff₀ h1ε]; linarith
  have hrη₀' : r / (1 + ε) ≤ η₀ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  let D : Set (EuclideanSpace ℝ (Fin n)) := ball 0 R ∩ G ⁻¹' closedBall (G x₀) r
  have hΓ : graphOver u (ball 0 R) ∩ closedBall (finAddEquivProd.symm (x₀, u x₀)) r = G '' D := by
    rw [graphOver, ← Set.image_inter_preimage]
  let E : ℝ → Set (EuclideanSpace ℝ (Fin n)) := fun t => {v | ‖L v‖ ≤ t}
  have hEB : ∀ t, t ≤ η₀ → ∀ v ∈ E t, x₀ + v ∈ closedBall x₀ η₀ := by
    intro t ht v hv
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (hLle v).trans (le_trans hv ht)
  have hx₀B : x₀ ∈ closedBall x₀ η₀ := mem_closedBall_self hη₀.le
  have hDB : D ⊆ closedBall x₀ η₀ := by
    rintro x ⟨-, hx⟩
    rw [mem_preimage, mem_closedBall, dist_eq_norm] at hx
    rw [mem_closedBall, dist_eq_norm]
    have : r ≤ η₀ := by nlinarith
    linarith [hGdist x x₀]
  have hED : ∀ v ∈ E (r / (1 + ε)), x₀ + v ∈ D := by
    intro v hv
    have hxB := hEB _ hrη₀' v hv
    refine ⟨hB hxB, ?_⟩
    rw [mem_preimage, mem_closedBall, dist_eq_norm]
    have h := hup (x₀ + v) hxB x₀ hx₀B
    rw [add_sub_cancel_left] at h
    have hv' : ‖L v‖ ≤ r / (1 + ε) := hv
    calc ‖G (x₀ + v) - G x₀‖ ≤ (1 + ε) * ‖L v‖ := h
      _ ≤ (1 + ε) * (r / (1 + ε)) := by gcongr
      _ = r := by field_simp
  have hDE : ∀ x ∈ D, x - x₀ ∈ E (r / (1 - ε)) := by
    intro x hx
    have hxB := hDB hx
    have hx2 : ‖G x - G x₀‖ ≤ r := by
      have := hx.2
      rwa [mem_preimage, mem_closedBall, dist_eq_norm] at this
    change ‖L (x - x₀)‖ ≤ r / (1 - ε)
    rw [le_div_iff₀ h1ε]
    linarith [hlow x hxB x₀ hx₀B]
  have hrank : Module.finrank ℝ (LinearMap.range L) = n := by
    rw [LinearMap.finrank_range_of_inj hLinj, finrank_euclideanSpace_fin]
  have hplane : ∀ t, 0 ≤ t →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (L '' E t) = ENNReal.ofReal
          (euclideanUnitBallVolume n * t ^ n) := by
    intro t ht
    have hset : L '' E t = closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) t ∩
        ((LinearMap.range L : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) : Set
            (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨mem_closedBall_zero_iff.2 hv, LinearMap.mem_range_self L v⟩
      · rintro ⟨hy, ⟨v, rfl⟩⟩
        exact ⟨v, mem_closedBall_zero_iff.1 hy, rfl⟩
    rw [hset, ← Measure.restrict_apply measurableSet_closedBall]
    exact euclideanHausdorffMeasure_restrict_submodule_closedBall hn (LinearMap.range L) hrank ht
  have hlip : ∀ (K : ℝ≥0) (f : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
      (s : Set (EuclideanSpace ℝ (Fin (n + ℓ)))), LipschitzOnWith K f s →
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (f '' s) ≤ (K : ℝ≥0∞) ^ n *
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) s := by
    intro K f s hf
    have h := hf.hausdorffMeasure_image_le (d := (n : ℝ)) (Nat.cast_nonneg n)
    rw [ENNReal.rpow_natCast] at h
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, Measure.smul_apply,
      ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
    calc _ ≤ _ * ((K : ℝ≥0∞) ^ n * μH[(n : ℝ)] s) := by gcongr
      _ = _ := by ring
  have hpow : ∀ c : ℝ, 0 ≤ c → ((Real.toNNReal c : ℝ≥0) : ℝ≥0∞) ^ n = ENNReal.ofReal (c ^ n) :=
    fun c hc => (ENNReal.ofReal_pow hc n).symm
  have hω : 0 ≤ euclideanUnitBallVolume n := (euclideanUnitBallVolume_pos n).le
  rw [hΓ]
  constructor
  · let Ψ : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) := fun z => L (π z - x₀)
    have hΨlip : LipschitzOnWith (Real.toNNReal (1 - ε)⁻¹) Ψ (G '' D) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
      simp only [Ψ, hπG]
      rw [dist_eq_norm, dist_eq_norm, ← map_sub L, sub_sub_sub_cancel_right,
        Real.coe_toNNReal _ (inv_nonneg.2 h1ε.le)]
      rw [inv_mul_eq_div, le_div_iff₀ h1ε, mul_comm]
      exact hlow x (hDB hx) x' (hDB hx')
    have himg : L '' E (r / (1 + ε)) ⊆ Ψ '' (G '' D) := by
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨G (x₀ + v), ⟨x₀ + v, hED v hv, rfl⟩, ?_⟩
      simp only [Ψ, hπG, add_sub_cancel_left]
    have h1 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (L '' E (r / (1 + ε))) ≤
        ((Real.toNNReal (1 - ε)⁻¹ : ℝ≥0) : ℝ≥0∞) ^ n *
            (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (G '' D) :=
      (measure_mono himg).trans (hlip _ _ _ hΨlip)
    rw [hplane _ (by positivity), hpow _ (inv_nonneg.2 h1ε.le)] at h1
    have key : ENNReal.ofReal ((1 - ε) ^ n / (1 + ε) ^ n * (euclideanUnitBallVolume n * r ^ n)) =
        ENNReal.ofReal ((1 - ε) ^ n) * ENNReal.ofReal
            (euclideanUnitBallVolume n * (r / (1 + ε)) ^ n) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow]
      field_simp
    rw [key]
    calc ENNReal.ofReal ((1 - ε) ^ n) *
          ENNReal.ofReal (euclideanUnitBallVolume n * (r / (1 + ε)) ^ n)
        ≤ ENNReal.ofReal ((1 - ε) ^ n) *
            (ENNReal.ofReal ((1 - ε)⁻¹ ^ n) * (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
                (G '' D)) := by
          gcongr
      _ = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (G '' D) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
            mul_inv_cancel₀ h1ε.ne', one_pow, ENNReal.ofReal_one, one_mul]
  · let Φ : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)) := fun w => G (x₀ + π w)
    have hΦlip : LipschitzOnWith (Real.toNNReal (1 + ε)) Φ (L '' E (r / (1 - ε))) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩
      simp only [Φ, hπL]
      rw [dist_eq_norm, dist_eq_norm, ← map_sub L, Real.coe_toNNReal _ (by linarith)]
      have h := hup (x₀ + v) (hEB _ hrη₀ v hv) (x₀ + v') (hEB _ hrη₀ v' hv')
      rwa [add_sub_add_left_eq_sub] at h
    have himg : G '' D ⊆ Φ '' (L '' E (r / (1 - ε))) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨L (x - x₀), ⟨x - x₀, hDE x hx, rfl⟩, ?_⟩
      simp only [Φ, hπL, add_sub_cancel]
    have h1 : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (G '' D) ≤
        ((Real.toNNReal (1 + ε) : ℝ≥0) : ℝ≥0∞) ^ n *
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (L '' E (r / (1 - ε))) :=
      (measure_mono himg).trans (hlip _ _ _ hΦlip)
    rw [hplane _ (by positivity), hpow _ (by linarith)] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp

private theorem tendsto_ratio_one_of_pinching {f : ℝ → ℝ≥0∞} {g : ℝ → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < g r ∧ ENNReal.ofReal ((1 - δ) * g r) ≤ f r ∧
      f r ≤ ENNReal.ofReal ((1 + δ) * g r)) :
    Tendsto (fun r => f r / ENNReal.ofReal (g r)) (𝓝[>] 0) (𝓝 1) := by
  have key : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (1 - δ) ≤ f r / ENNReal.ofReal (g r) ∧
        f r / ENNReal.ofReal (g r) ≤ ENNReal.ofReal (1 + δ) := by
    intro δ hδ
    filter_upwards [h δ hδ] with r ⟨hg, hlo, hhi⟩
    have hg0 : ENNReal.ofReal (g r) ≠ 0 := (ENNReal.ofReal_pos.2 hg).ne'
    have hgt : ENNReal.ofReal (g r) ≠ ∞ := ENNReal.ofReal_ne_top
    constructor
    · rcases le_or_gt (1 - δ) 0 with hd | hd
      · rw [ENNReal.ofReal_of_nonpos hd]
        exact zero_le
      · rw [ENNReal.le_div_iff_mul_le (Or.inl hg0) (Or.inl hgt), ← ENNReal.ofReal_mul hd.le]
        exact hlo
    · rw [ENNReal.div_le_iff hg0 hgt, ← ENNReal.ofReal_mul (by linarith)]
      exact hhi
  rw [tendsto_order]
  constructor
  · intro a ha
    have hat : a ≠ ∞ := ne_top_of_lt ha
    have ha' : a.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hat ENNReal.one_ne_top).2 ha
    have ha0 : 0 ≤ a.toReal := ENNReal.toReal_nonneg
    have hδ : 0 < (1 - a.toReal) / 2 := by linarith
    filter_upwards [key _ hδ] with r ⟨hlo, _⟩
    refine lt_of_lt_of_le ?_ hlo
    calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal hat).symm
      _ < ENNReal.ofReal (1 - (1 - a.toReal) / 2) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  · intro b hb
    rcases eq_or_ne b ∞ with rfl | hbt
    · filter_upwards [key 1 one_pos] with r ⟨_, hhi⟩
      exact lt_of_le_of_lt hhi ENNReal.ofReal_lt_top
    · have hb' : 1 < b.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hbt).2 hb
      have hδ : 0 < (b.toReal - 1) / 2 := by linarith
      filter_upwards [key _ hδ] with r ⟨_, hhi⟩
      refine lt_of_le_of_lt hhi ?_
      calc ENNReal.ofReal (1 + (b.toReal - 1) / 2) < ENNReal.ofReal b.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
        _ = b := ENNReal.ofReal_toReal hbt

private theorem tendsto_graph_measure_closedBall_div (hn : 1 ≤ n) {R : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)}
    (hu : ContDiffOn ℝ 1 u (ball 0 R)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R) :
    Tendsto (fun r : ℝ => (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
      (graphOver u (ball 0 R) ∩ closedBall (finAddEquivProd.symm (x, u x)) r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 1) := by
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  refine tendsto_ratio_one_of_pinching
    (f := fun r => (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
      (graphOver u (ball 0 R) ∩ closedBall (finAddEquivProd.symm (x, u x)) r))
    (g := fun r => euclideanUnitBallVolume n * r ^ n) fun δ hδ => ?_
  have hcont : ContinuousAt (fun ε : ℝ => (1 + ε) ^ n / (1 - ε) ^ n) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 + ε) ^ n / (1 - ε) ^ n < 1 + δ ∧ ε < 1 ∧ 0 < ε :=
    ((hcont.tendsto.eventually (gt_mem_nhds (a := 1 + δ) (by simp [hδ]))).filter_mono
      nhdsWithin_le_nhds).and (((gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨ε, hεδ, hε1, hε0⟩ := hev.exists
  have hlower : 1 - δ ≤ (1 - ε) ^ n / (1 + ε) ^ n := by
    have h1e : 0 < 1 - ε := by linarith
    have h1 : (1 + δ)⁻¹ ≤ (1 - ε) ^ n / (1 + ε) ^ n := by
      rw [← inv_div]
      exact inv_anti₀ (by positivity) hεδ.le
    have h2 : 1 - δ ≤ (1 + δ)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]
      nlinarith
    linarith
  obtain ⟨η, hη, hb⟩ := graph_measure_closedBall_pinching (ℓ := ℓ) hn hu hx hε0 hε1
  filter_upwards [Ioc_mem_nhdsGT hη] with r ⟨hr0, hrη⟩
  have hg : 0 < euclideanUnitBallVolume n * r ^ n := mul_pos hω (pow_pos hr0 n)
  obtain ⟨hlo, hhi⟩ := hb r hr0 hrη
  exact ⟨hg, (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hlower hg.le)).trans hlo,
    hhi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hεδ.le hg.le))⟩

private theorem measure_lt_top_and_density_one_of_eq_graph
    {S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {ξ : EuclideanSpace ℝ (Fin (n + ℓ))} {R : ℝ}
    {Q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} (hu : ContDiffOn ℝ 1 u (ball 0 R))
    (hgraph : Q '' ((fun x => x - ξ) '' S) ∩ ball 0 R = graphOver u (ball 0 R) ∩ ball 0 R)
    (hdens : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, Tendsto
    (fun r : ℝ => (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
      (graphOver u (ball 0 R) ∩ closedBall (finAddEquivProd.symm (x, u x)) r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 1)) :
    (∀ ρ : ℝ, ρ < R → (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (S ∩ ball ξ ρ) < ⊤) ∧
      ∀ y ∈ S ∩ ball ξ R, Tendsto
          (fun r : ℝ => (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (S ∩ closedBall y r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 1) := by
  have hT : ∀ X : Set (EuclideanSpace ℝ (Fin (n + ℓ))),
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (Q '' ((fun x => x - ξ) '' X)) = μHE[n]
          X := fun X => by
    rw [Q.isometry.euclideanHausdorffMeasure_image,
      (Isometry.of_dist_eq fun x y => dist_sub_right x y ξ).euclideanHausdorffMeasure_image]
  have hSΓ : ∀ z ∈ S, ‖z - ξ‖ < R → ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      finAddEquivProd.symm (x, u x) = Q (z - ξ) := by
    intro z hz hzR
    have hmem : Q (z - ξ) ∈ Q '' ((fun x => x - ξ) '' S) ∩ ball 0 R :=
      ⟨⟨z - ξ, ⟨z, hz, rfl⟩, rfl⟩, by rwa [mem_ball_zero_iff, Q.norm_map]⟩
    rw [hgraph] at hmem
    exact hmem.1
  have hΓS : ∀ w ∈ graphOver u (ball 0 R), ‖w‖ < R → ∃ z ∈ S, Q (z - ξ) = w := by
    intro w hw hwR
    have hmem : w ∈ graphOver u (ball 0 R) ∩ ball 0 R := ⟨hw, mem_ball_zero_iff.2 hwR⟩
    rw [← hgraph] at hmem
    obtain ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, -⟩ := hmem
    exact ⟨z, hz, rfl⟩
  refine ⟨fun ρ hρ => ?_, fun y hy => ?_⟩
  · have hKR : closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆ ball 0 R := closedBall_subset_ball hρ
    have hnorm : ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)),
        ‖a‖ ≤ ‖(finAddEquivProd.symm (a, b) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ :=
      norm_le_norm_finAddEquivProd_symm
    have hGc : ContinuousOn
        (fun x => (finAddEquivProd.symm (x, u x) : EuclideanSpace ℝ (Fin (n + ℓ))))
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) :=
      finAddEquivProd.symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk (hu.continuousOn.mono hKR))
    have hfin : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
        ((fun x => finAddEquivProd.symm (x, u x)) ''
          closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ) < ⊤ := by
      refine ((isCompact_closedBall 0 ρ).image_of_continuousOn hGc).measure_lt_top_of_nhdsWithin ?_
      rintro _ ⟨x, hxK, rfl⟩
      obtain ⟨r, hr2, hr0⟩ := (((hdens x (hKR hxK)).eventually_lt_const
        ENNReal.one_lt_two).and self_mem_nhdsWithin).exists
      refine ⟨graphOver u (ball 0 R) ∩ closedBall (finAddEquivProd.symm (x, u x)) r, ?_, ?_⟩
      · refine mem_nhdsWithin.2
          ⟨ball (finAddEquivProd.symm (x, u x)) r, isOpen_ball, mem_ball_self hr0, ?_⟩
        rintro _ ⟨hw, ⟨x', hx', rfl⟩⟩
        exact ⟨⟨x', hKR hx', rfl⟩, ball_subset_closedBall hw⟩
      · refine lt_top_iff_ne_top.2 fun htop => ?_
        rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hr2
        exact not_top_lt hr2
    refine lt_of_le_of_lt ?_ hfin
    rw [← hT (S ∩ ball ξ ρ)]
    refine measure_mono ?_
    rintro _ ⟨_, ⟨z, ⟨hz, hzB⟩, rfl⟩, rfl⟩
    have hzρ : ‖z - ξ‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hzB
    obtain ⟨x, -, hxe⟩ := hSΓ z hz (hzρ.trans hρ)
    refine ⟨x, mem_closedBall_zero_iff.2 ?_, hxe⟩
    calc ‖x‖ ≤ ‖finAddEquivProd.symm (x, u x)‖ := hnorm x (u x)
      _ = ‖z - ξ‖ := by rw [hxe, Q.norm_map]
      _ ≤ ρ := hzρ.le
  · obtain ⟨hyS, hyB⟩ := hy
    have hyR : ‖y - ξ‖ < R := by rwa [mem_ball, dist_eq_norm] at hyB
    obtain ⟨x, hx, hxy⟩ := hSΓ y hyS hyR
    refine (hdens x hx).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hyR)] with r hr
    have hset : graphOver u (ball 0 R) ∩ closedBall (finAddEquivProd.symm (x, u x)) r =
        Q '' ((fun x => x - ξ) '' (S ∩ closedBall y r)) := by
      ext w
      constructor
      · rintro ⟨hwΓ, hwB⟩
        rw [mem_closedBall, hxy] at hwB
        have hwR : ‖w‖ < R := by
          calc ‖w‖ = dist w 0 := (dist_zero_right w).symm
            _ ≤ dist w (Q (y - ξ)) + dist (Q (y - ξ)) 0 := dist_triangle _ _ _
            _ = dist w (Q (y - ξ)) + ‖y - ξ‖ := by rw [dist_zero_right, Q.norm_map]
            _ < R := by linarith [hr.2]
        obtain ⟨z, hz, rfl⟩ := hΓS w hwΓ hwR
        refine ⟨z - ξ, ⟨z, ⟨hz, ?_⟩, rfl⟩, rfl⟩
        rw [mem_closedBall, ← dist_sub_right z y ξ, ← Q.dist_map]
        exact hwB
      · rintro ⟨_, ⟨z, ⟨hz, hzB⟩, rfl⟩, rfl⟩
        rw [mem_closedBall] at hzB
        have hzR : ‖z - ξ‖ < R := by
          calc ‖z - ξ‖ = dist z ξ := (dist_eq_norm z ξ).symm
            _ ≤ dist z y + dist y ξ := dist_triangle _ _ _
            _ = dist z y + ‖y - ξ‖ := by rw [dist_eq_norm y ξ]
            _ < R := by linarith [hr.2]
        obtain ⟨x', hx', hx'e⟩ := hSΓ z hz hzR
        refine ⟨⟨x', hx', hx'e⟩, ?_⟩
        change Q (z - ξ) ∈ closedBall (finAddEquivProd.symm (x, u x)) r
        rw [mem_closedBall, hxy, Q.dist_map, dist_sub_right]
        exact hzB
    rw [hset, hT]

private theorem weight_restrict_eq_withDensity_indicator {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {V : Varifold n U} {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hV : V.isVarifoldOf M θ)
    {O : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hO : MeasurableSet O) (hOU : O ⊆ U) :
    V.weight.restrict O =
        ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
        (V.supportInDomain ∩ O)).withDensity
      (fun x => ENNReal.ofReal (M.indicator θ x)) := by
  have hA : V.supportInDomain ∩ O = V.weight.support ∩ O := by
    ext x
    exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨hOU hx.2, hx.1⟩, hx.2⟩⟩
  have hAm : MeasurableSet (V.supportInDomain ∩ O) := by
    rw [hA]
    exact V.weight.isClosed_support.measurableSet.inter hO
  ext S hS
  have hSA : MeasurableSet (S ∩ (V.supportInDomain ∩ O)) := hS.inter hAm
  rw [Measure.restrict_apply hS, withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hSO : V.weight (S ∩ O) = V.weight (S ∩ (V.supportInDomain ∩ O)) := by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ inter_subset_right))
    calc V.weight (S ∩ O)
        ≤ V.weight (S ∩ (V.supportInDomain ∩ O) ∪ V.weight.supportᶜ) := by
          refine measure_mono fun x hx => ?_
          by_cases hx' : x ∈ V.weight.support
          · exact Or.inl ⟨hx.1, hA ▸ ⟨hx', hx.2⟩⟩
          · exact Or.inr hx'
      _ ≤ V.weight (S ∩ (V.supportInDomain ∩ O)) + V.weight V.weight.supportᶜ :=
          measure_union_le _ _
      _ = V.weight (S ∩ (V.supportInDomain ∩ O)) := by rw [Measure.measure_compl_support, add_zero]
  rw [hSO, hV.weight_eq, withDensity_apply _ hSA, Measure.restrict_restrict hSA]
  have hf : (fun x => ENNReal.ofReal (M.indicator θ x)) =
      M.indicator (fun x => ENNReal.ofReal (θ x)) := by
    funext x
    by_cases hx : x ∈ M <;> simp [hx]
  have hM : NullMeasurableSet M
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
          (S ∩ (V.supportInDomain ∩ O))) :=
    hV.2.1.2.1.mono Measure.restrict_le_self
  rw [hf, lintegral_indicator₀ hM, Measure.restrict_restrict₀ hM, inter_comm]

private theorem ae_density_eq_mult {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hV : V.isVarifoldOf M θ)
    {y₀ : EuclideanSpace ℝ (Fin (n + ℓ))} {r₀ : ℝ} (hBU : closedBall y₀ r₀ ⊆ U)
    (hfin : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
      (V.supportInDomain ∩ ball y₀ r₀) < ⊤)
    (hdens : ∀ y ∈ V.supportInDomain ∩ ball y₀ r₀, Tendsto (fun r : ℝ =>
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (V.supportInDomain ∩ closedBall y r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 1)) :
    (∀ᵐ y ∂V.weight, y ∈ ball y₀ r₀ → Tendsto (fun r : ℝ => V.weight (closedBall y r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (θ y)))) ∧
      ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
          (V.supportInDomain ∩ ball y₀ r₀)), y ∉ M →
        Tendsto (fun r : ℝ => V.weight (closedBall y r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)) := by
  set O : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := ball y₀ r₀
  set ν : Measure (EuclideanSpace ℝ (Fin (n + ℓ))) :=
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (V.supportInDomain ∩ O)
    with hν_def
  set f : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞ := fun x => ENNReal.ofReal (M.indicator θ x)
  have hOm : MeasurableSet O := measurableSet_ball
  have hOU : O ⊆ U := ball_subset_closedBall.trans hBU
  have hrestr : V.weight.restrict O = ν.withDensity f :=
    weight_restrict_eq_withDensity_indicator hV hOm hOU
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hfin.ne
  have hBfin : V.weight (closedBall y₀ r₀) < ⊤ := by
    rw [hV.weight_eq]
    rw [withDensity_apply _ measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall, Set.inter_comm]
    exact (hV.2.1.2.2.2.2 _ (isCompact_closedBall _ _) hBU).lintegral_lt_top
  have : IsFiniteMeasure (ν.withDensity f) := by
    rw [← hrestr]
    exact isFiniteMeasure_restrict.mpr
      (lt_of_le_of_lt (measure_mono ball_subset_closedBall) hBfin).ne
  have hfm : AEMeasurable f ν :=
    (((aemeasurable_indicator_iff₀ hV.2.1.2.1).mpr
      hV.2.1.2.2.2.1).mono_measure Measure.restrict_le_self).ennreal_ofReal
  have hAm : MeasurableSet (V.supportInDomain ∩ O) := by
    have hA : V.supportInDomain ∩ O = V.weight.support ∩ O := by
      ext x
      simp only [Varifold.supportInDomain, mem_inter_iff]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hOU h.2, h.1⟩, h.2⟩⟩
    rw [hA]
    exact Measure.isClosed_support.measurableSet.inter hOm
  have hmain : ∀ᵐ y ∂ν, Tendsto
      (fun r : ℝ => V.weight (closedBall y r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (M.indicator θ y))) := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (ν.withDensity f) ν,
        Measure.rnDeriv_withDensity₀ ν hfm,
        (ae_restrict_mem hAm : ∀ᵐ y ∂ν, y ∈ V.supportInDomain ∩ O)] with y hy hfy hyA
    rw [hfy] at hy
    have hδ : 0 < r₀ - dist y y₀ := sub_pos.mpr (mem_ball.mp hyA.2)
    have hsub : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall y r ⊆ O := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      exact closedBall_subset_ball' (by linarith [hr.2])
    have hν1 : Tendsto
        (fun r : ℝ => ν (closedBall y r) / ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n))
        (𝓝[>] 0) (𝓝 1) := by
      refine (hdens y hyA).congr' ?_
      filter_upwards [hsub] with r hr
      have hBr : closedBall y r ∩ (V.supportInDomain ∩ O) = V.supportInDomain ∩ closedBall y r := by
        ext x
        simp only [mem_inter_iff]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hr h.2⟩⟩
      rw [hν_def, Measure.restrict_apply measurableSet_closedBall, hBr]
    have hlim := ENNReal.Tendsto.mul hy (Or.inr ENNReal.one_ne_top) hν1 (Or.inl one_ne_zero)
    rw [mul_one] at hlim
    have h1 : Tendsto (fun r : ℝ => (ν.withDensity f) (closedBall y r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (f y)) := by
      refine hlim.congr' ?_
      filter_upwards [hν1.eventually (lt_mem_nhds zero_lt_one)] with r hr
      exact ENNReal.div_mul_div_cancel (ENNReal.div_pos_iff.1 hr).1 measure_closedBall_lt_top.ne
    refine h1.congr' ?_
    filter_upwards [hsub] with r hr
    rw [← hrestr, Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hr]
  refine ⟨?_, ?_⟩
  · have hM : ∀ᵐ y ∂V.weight, y ∈ M := hV.ae_of_ae_restrict (ae_restrict_mem₀ hV.2.1.2.1)
    have hO : ∀ᵐ y ∂V.weight.restrict O, Tendsto
        (fun r : ℝ => V.weight (closedBall y r) / ENNReal.ofReal
        (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (M.indicator θ y))) := by
      rw [hrestr]
      exact (withDensity_absolutelyContinuous ν f).ae_le hmain
    filter_upwards [(ae_restrict_iff' hOm).mp hO, hM] with y hy hyM hyO
    have h := hy hyO
    rwa [Set.indicator_of_mem hyM] at h
  · filter_upwards [hmain] with y hy hyM
    rwa [Set.indicator_of_notMem hyM] at hy

private theorem euclideanHausdorffMeasure_eq_zero_of_weight_eq_zero
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hV : V.isVarifoldOf M θ)
    {A : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} (hA : A ⊆ M) (hw : V.weight A = 0) :
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) A = 0 := by
  rw [hV.weight_eq] at hw
  have h0 : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M)
      ({x | ENNReal.ofReal (θ x) ≠ 0} ∩ A) = 0 :=
    (withDensity_apply_eq_zero' hV.2.1.2.2.2.1.ennreal_ofReal).mp hw
  have hsub : A ⊆ ({x | ENNReal.ofReal (θ x) ≠ 0} ∩ A) ∩ M := fun x hx =>
    ⟨⟨(ENNReal.ofReal_pos.mpr (hV.2.1.2.2.1 x (hA hx))).ne', hx⟩, hA hx⟩
  exact measure_mono_null hsub (nonpos_iff_eq_zero.mp ((Measure.le_restrict_apply _ _).trans h0.le))

private theorem measure_symmDiff_carrier_supportInDomain_eq_zero
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hV : V.isVarifoldOf M θ)
    (O : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (hO : MeasurableSet O) (hOU : O ⊆ U)
    (hzero : ∀ᵐ y
    ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (V.supportInDomain ∩ O)), y ∉ M →
      Tendsto (fun r : ℝ => V.weight (closedBall y r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0)))
    (hdens : ∀ y ∈ V.supportInDomain ∩ O, ∃ Θ : ℝ, 1 ≤ Θ ∧
      Tendsto (fun r : ℝ => V.weight (closedBall y r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal Θ))) :
    (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
      (symmDiff (M ∩ O) (V.supportInDomain ∩ O)) = 0 := by
  rw [Set.symmDiff_def]
  refine measure_union_null ?_ ?_
  · refine euclideanHausdorffMeasure_eq_zero_of_weight_eq_zero hV (fun x hx => hx.1.1)
      (measure_mono_null ?_ (Measure.measure_compl_support (μ := V.weight)))
    rintro x ⟨⟨-, hxO⟩, hxS⟩ hxμ
    exact hxS ⟨⟨hOU hxO, hxμ⟩, hxO⟩
  · have hmeas : MeasurableSet (V.supportInDomain ∩ O) := by
      have h : V.supportInDomain ∩ O = V.weight.support ∩ O := by
        ext x
        exact ⟨fun ⟨⟨_, hx⟩, hxO⟩ => ⟨hx, hxO⟩, fun ⟨hx, hxO⟩ => ⟨⟨hOU hxO, hx⟩, hxO⟩⟩
      rw [h]
      exact (Measure.isClosed_support (μ := V.weight)).measurableSet.inter hO
    have hae : ∀ᵐ y ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
        (V.supportInDomain ∩ O)), y ∈ M := by
      filter_upwards [ae_restrict_mem hmeas, hzero] with y hy hy0
      by_contra hyM
      obtain ⟨Θ, hΘ, hyΘ⟩ := hdens y hy
      have h := tendsto_nhds_unique (hy0 hyM) hyΘ
      rw [ENNReal.ofReal_zero, eq_comm, ENNReal.ofReal_eq_zero] at h
      linarith
    refine measure_mono_null (t := Mᶜ ∩ (V.supportInDomain ∩ O)) ?_ ?_
    · rintro x ⟨hx, hxM⟩
      exact ⟨fun h => hxM ⟨h, hx.2⟩, hx⟩
    · exact nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply _ _).trans (ae_iff.1 hae).le)

private theorem weight_restrict_eq_euclideanHausdorffMeasure_restrict
    {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {V : Varifold n U}
    {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hV : V.isVarifoldOf M θ)
    (O : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (hO : MeasurableSet O)
    (hθ : ∀ᵐ x ∂V.weight, x ∈ O → θ x = 1)
    (hsd : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
    (symmDiff (M ∩ O) (V.supportInDomain ∩ O)) = 0) :
    V.weight.restrict O = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
        (V.supportInDomain ∩ O) := by
  have hNw : V.weight {x | x ∈ M ∩ O ∧ θ x ≠ 1} = 0 := by
    have hθ' := ae_iff.1 hθ
    refine measure_mono_null ?_ hθ'
    intro x hx
    change ¬(x ∈ O → θ x = 1)
    exact fun h' => hx.2 (h' hx.1.2)
  have hNH : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) {x | x ∈ M ∩ O ∧ θ x ≠ 1} = 0 :=
    euclideanHausdorffMeasure_eq_zero_of_weight_eq_zero hV (fun x hx => hx.1.1) hNw
  ext S hS
  have hSO : MeasurableSet (S ∩ O) := hS.inter hO
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS, hV.weight_eq,
    withDensity_apply _ hSO, Measure.restrict_restrict hSO]
  have hX : NullMeasurableSet (S ∩ O ∩ M) (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
    hSO.nullMeasurableSet.inter hV.2.1.2.1
  have h1 : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict (S ∩ O ∩ M),
      ENNReal.ofReal (θ x) = 1 := by
    filter_upwards [ae_restrict_mem₀ hX,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hNH)] with x hxX hxN
    have hx1 : θ x = 1 := by
      by_contra h
      exact hxN ⟨⟨hxX.2, hxX.1.2⟩, h⟩
    rw [hx1, ENNReal.ofReal_one]
  rw [lintegral_congr_ae h1, setLIntegral_one]
  have h2 : S ∩ (M ∩ O) =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))] S ∩
      (V.supportInDomain ∩ O) :=
    EventuallyEqSet.rfl.inter (measure_symmDiff_eq_zero_iff.1 hsd)
  rw [inter_assoc, inter_comm O]
  exact measure_congr h2

private theorem measure_symmDiff_rotated_carrier_graph_eq_zero
    (M S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) {ξ : EuclideanSpace ℝ (Fin (n + ℓ))}
    {R s : ℝ} {Q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} (hsR : s ≤ R)
    (hgraph : Q '' ((fun x => x - ξ) '' S) ∩ ball 0 R = graphOver u (ball 0 R) ∩ ball 0 R)
    (hnull : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
    (symmDiff (M ∩ ball ξ s) (S ∩ ball ξ s)) = 0) :
    ∀ ρ : ℝ, ρ ≤ s → (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
        (symmDiff (Q '' ((fun x => x - ξ) '' M) ∩ ball 0 ρ)
      (graphOver u {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ ∧
        ‖(finAddEquivProd.symm (x, u x) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ < ρ})) = 0 := by
  intro ρ hρs
  have hnorm : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)), ‖x‖ ≤
      ‖finAddEquivProd.symm (x, y)‖ := by
    intro x y
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_add]
    simp only [finAddEquivProd_symm_eq, PiLp.toLp_apply, Fin.append_left, Fin.append_right]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hQ : ∀ z : EuclideanSpace ℝ (Fin (n + ℓ)), ‖Q (z - ξ)‖ = ‖z - ξ‖ := fun z => Q.norm_map _
  have hsub : symmDiff (Q '' ((fun x => x - ξ) '' M) ∩ ball 0 ρ)
      (graphOver u
          {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ ∧ ‖finAddEquivProd.symm (x, u x)‖ < ρ}) ⊆
      Q '' ((fun x => x - ξ) '' symmDiff (M ∩ ball ξ s) (S ∩ ball ξ s)) := by
    intro w hw
    rcases mem_symmDiff.mp hw with ⟨⟨⟨_, ⟨z, hzM, rfl⟩, rfl⟩, hwρ⟩, hwG⟩ | ⟨⟨x, hxW, rfl⟩, hwM⟩
    · rw [mem_ball_zero_iff, hQ] at hwρ
      refine ⟨z - ξ, ⟨z, mem_symmDiff.mpr (Or.inl ⟨⟨hzM, ?_⟩, ?_⟩), rfl⟩, rfl⟩
      · exact mem_ball_iff_norm.mpr (hwρ.trans_le hρs)
      · rintro ⟨hzS, -⟩
        have hw : Q (z - ξ) ∈ Q '' ((fun x => x - ξ) '' S) ∩ ball 0 R :=
          ⟨⟨z - ξ, ⟨z, hzS, rfl⟩, rfl⟩,
            mem_ball_zero_iff.mpr ((hQ z).trans_lt (hwρ.trans_le (hρs.trans hsR)))⟩
        rw [hgraph] at hw
        obtain ⟨⟨x, -, hx⟩, -⟩ := hw
        have hxρ : ‖finAddEquivProd.symm (x, u x)‖ < ρ := by
          rw [show finAddEquivProd.symm (x, u x) = Q (z - ξ) from hx, hQ]; exact hwρ
        exact hwG ⟨x, ⟨mem_ball_zero_iff.mpr ((hnorm x (u x)).trans_lt hxρ), hxρ⟩, hx⟩
    · obtain ⟨hxρ, hGρ⟩ := hxW
      have hw : finAddEquivProd.symm (x, u x) ∈ graphOver u (ball 0 R) ∩ ball 0 R :=
        ⟨⟨x, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hxρ).trans_le (hρs.trans hsR)), rfl⟩,
          mem_ball_zero_iff.mpr (hGρ.trans_le (hρs.trans hsR))⟩
      rw [← hgraph] at hw
      obtain ⟨⟨_, ⟨z, hzS, rfl⟩, hz⟩, -⟩ := hw
      have hzρ : ‖z - ξ‖ < ρ := by rw [← hQ, hz]; exact hGρ
      refine ⟨z - ξ, ⟨z, mem_symmDiff.mpr (Or.inr ⟨⟨hzS, ?_⟩, ?_⟩), rfl⟩, hz⟩
      · exact mem_ball_iff_norm.mpr (hzρ.trans_le hρs)
      · rintro ⟨hzM, -⟩
        exact hwM ⟨⟨z - ξ, ⟨z, hzM, rfl⟩, hz⟩, mem_ball_zero_iff.mpr hGρ⟩
  have hτ : Isometry (fun x : EuclideanSpace ℝ (Fin (n + ℓ)) => x - ξ) :=
    Isometry.of_dist_eq fun a b => dist_sub_right a b ξ
  refine measure_mono_null hsub ?_
  rw [Q.isometry.euclideanHausdorffMeasure_image, hτ.euclideanHausdorffMeasure_image]
  exact hnull

private theorem exists_monotone_ratio_and_density {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} {V : Varifold n U} {P : E → Grassmannian n E} (hPm : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x ↦ (x, P x))) {H : E → E} (hH : V.hasMeanCurvature H)
    (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) {y : E} {R S Λ : ℝ} (hR : 0 < R) (hRS : R < S)
    (hΛ : 0 < Λ) (hΛ1 : Λ ≤ 1) (hBS : closedBall y S ⊆ U)
    (hHp : ∫⁻ x in closedBall y S, ‖H x‖ₑ ^ p ∂V.weight < ⊤)
    (hK : V.scaledLpNorm H p y R ≤ ENNReal.ofReal ((p - n) / (4 * p) * Λ)) :
    ∃ F : ℝ → ℝ, (∀ r ∈ Ioc 0 R, |F r - 1| ≤ Λ ∧ F r ≤ Real.exp Λ) ∧
      (∀ s r : ℝ, 0 < s → s ≤ r → r ≤ R →
        F s * (s ^ n)⁻¹ * (V.weight (closedBall y s)).toReal + F s - 1 ≤
          F r * (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal + F r - 1) ∧
      ∃ t : ℝ, 0 ≤ t ∧
        Tendsto (fun r : ℝ => V.weight (closedBall y r) /
          ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal t)) ∧
        Tendsto (fun r => F r * (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal + F r - 1)
          (𝓝[>] 0) (𝓝 (euclideanUnitBallVolume n * t)) := by
  obtain ⟨F, hFb, hmono⟩ := Varifold.lp_monotonicity_le hPm hVP hH hn hp hR hRS hΛ hBS hHp hK
  have hω := euclideanUnitBallVolume_pos n
  have hp0 : 0 < p := (Nat.cast_nonneg n).trans_lt hp
  have hβ : 0 < 1 - (n : ℝ) / p := by
    rw [sub_pos, div_lt_one hp0]
    exact hp
  have e : ∀ a b c : ℝ, a * (b / c) + (a - 1) = a * c⁻¹ * b + a - 1 := fun a b c => by ring
  set g : ℝ → ℝ := fun r => F r * (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal + F r - 1
    with hg
  have hgm : ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ R → g s ≤ g r := by
    intro s r hs hsr hrR
    have h := hmono s r hs hsr hrR
    rw [e, e] at h
    exact h
  have hF1 : ∀ r ∈ Ioc 0 R, |F r - 1| ≤ Λ := fun r hr =>
    ((hFb r hr.1 hr.2).2.2.2 hΛ1).trans (mul_le_of_le_one_right hΛ.le
      (Real.rpow_le_one (div_nonneg hr.1.le hR.le) ((div_le_one hR).2 hr.2) hβ.le))
  have hFpos : ∀ r ∈ Ioc 0 R, 0 < F r := fun r hr =>
    (Real.exp_pos _).trans_le (hFb r hr.1 hr.2).1
  have hFlim : Tendsto F (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun r : ℝ => Λ * (r / R) ^ (1 - (n : ℝ) / p)) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun r : ℝ => Λ * (r / R) ^ (1 - (n : ℝ) / p)) (𝓝 0)
          (𝓝 (Λ * (0 / R) ^ (1 - (n : ℝ) / p))) :=
        ((((continuous_id.div_const R).tendsto 0)).rpow_const (Or.inr hβ.le)).const_mul Λ
      rw [zero_div, Real.zero_rpow hβ.ne', mul_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' ?_ ?_ hlim)
    · exact Eventually.of_forall fun r => norm_nonneg _
    · filter_upwards [Ioc_mem_nhdsGT hR] with r hr
      exact (hFb r hr.1 hr.2).2.2.2 hΛ1
  have hmass_nonneg : ∀ r, 0 ≤ (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal := fun r => by
    rcases le_or_gt 0 r with hr | hr
    · exact mul_nonneg (inv_nonneg.2 (pow_nonneg hr n)) ENNReal.toReal_nonneg
    · have : (V.weight (closedBall y r)) = 0 := by
        rw [closedBall_eq_empty.2 hr, measure_empty]
      rw [this, ENNReal.toReal_zero, mul_zero]
  have hbdd : BddBelow (g '' Ioo 0 R) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have h1 := hF1 r ⟨hr.1, hr.2.le⟩
    have h2 := mul_nonneg (hFpos r ⟨hr.1, hr.2.le⟩).le (hmass_nonneg r)
    have h3 := neg_abs_le (F r - 1)
    simp only [hg, mul_assoc] at h2 ⊢
    linarith
  have hglim := MonotoneOn.tendsto_nhdsWithin_Ioo_right ⟨R / 2, half_pos hR, half_lt_self hR⟩
    (fun s hs r hr hsr => hgm s r hs.1 hsr hr.2.le) hbdd
  set L := sInf (g '' Ioo 0 R)
  have hmlim : Tendsto (fun r => (r ^ n)⁻¹ * (V.weight (closedBall y r)).toReal) (𝓝[>] 0)
      (𝓝 L) := by
    have h := (hglim.add (tendsto_const_nhds (x := (1 : ℝ))) |>.sub hFlim).div hFlim one_ne_zero
    rw [add_sub_cancel_right, div_one] at h
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hR] with r hr
    rw [Pi.div_apply, div_eq_iff (hFpos r hr).ne']
    simp only [hg]
    ring
  have hL : 0 ≤ L := ge_of_tendsto hmlim (Eventually.of_forall hmass_nonneg)
  refine ⟨F, fun r hr => ⟨hF1 r hr, (hFb r hr.1 hr.2).2.1⟩, hgm, L / euclideanUnitBallVolume n,
    div_nonneg hL hω.le, ?_, ?_⟩
  · have h := (ENNReal.tendsto_ofReal (hmlim.div_const (euclideanUnitBallVolume n)))
    refine h.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hR] with r hr
    have hfin : V.weight (closedBall y r) ≠ ⊤ := V.weight_finite_on_compact _
      (isCompact_closedBall y r) ((closedBall_subset_closedBall (hr.2.trans hRS.le)).trans hBS)
    have hpos : 0 < euclideanUnitBallVolume n * r ^ n := mul_pos hω (pow_pos hr.1 n)
    conv_rhs => rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_div_of_pos hpos]
    congr 1
    have := (pow_pos hr.1 n).ne'
    field_simp
  · rw [mul_div_cancel₀ _ hω.ne']
    exact hglim

private theorem uniform_monotonicity_bound {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {V : Varifold n U}
    {P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (hPm : AEMeasurable P V.weight) (hVP : V.toMeasure = V.weight.map (fun x ↦ (x, P x)))
    {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    (hH : V.hasMeanCurvature H) (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p)
    {ξ : EuclideanSpace ℝ (Fin (n + ℓ))} {R : ℝ} (hR : 0 < R) (hBU : closedBall ξ R ⊆ U)
    (hLp : ∫⁻ x in closedBall ξ R, ‖H x‖ₑ ^ p ∂V.weight < ⊤) :
    ∃ t₁ > 0, ∃ Λ : ℝ → ℝ, Tendsto Λ (𝓝[>] 0) (𝓝 0) ∧ ∀ y ∈ ball ξ (R / 2), ∀ t ∈ Ioc 0 t₁,
      ∀ z ∈ closedBall y t, ∃ Θ : ℝ, 0 ≤ Θ ∧
        Tendsto (fun r : ℝ => V.weight (closedBall z r) /
          ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal Θ)) ∧
        ∀ r ∈ Ioo 0 t, euclideanUnitBallVolume n * Θ ≤
          Real.exp (Λ t) * (r ^ n)⁻¹ * (V.weight (closedBall z r)).toReal + Λ t := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hpn : 0 < p - n := sub_pos.mpr hp
  have hp1 : (0 : ℝ) ≤ 1 / p := by positivity
  have hβ : 0 < (p - n) * (1 / p) := mul_pos hpn (by positivity)
  set κ : ℝ := (p - n) / (4 * p)
  have hκ : 0 < κ := div_pos hpn (by positivity)
  set A : ℝ≥0∞ := ∫⁻ x in closedBall ξ R, ‖H x‖ₑ ^ p ∂V.weight
  set a : ℝ := (A ^ (1 / p)).toReal
  have hAa : A ^ (1 / p) = ENNReal.ofReal a :=
    (ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp1 hLp.ne)).symm
  set Λ : ℝ → ℝ := fun t => max (t ^ ((p - n) * (1 / p)) * a / κ) t
  have hΛlim : Tendsto Λ (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ ((p - n) * (1 / p)) * a / κ) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ ((p - n) * (1 / p)) * a / κ)) :=
      (((Real.continuousAt_rpow_const 0 _ (Or.inr hβ.le)).tendsto).mul_const a).div_const κ
    have h2 := h1.max (tendsto_id (x := 𝓝 (0 : ℝ)))
    rw [Real.zero_rpow hβ.ne', zero_mul, zero_div, max_self] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε, hεsub⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (hΛlim.eventually_lt_const one_pos)
  have hε0 : 0 < ε := hε
  refine ⟨min (R / 8) (ε / 2), lt_min (by positivity) (by positivity), Λ, hΛlim, ?_⟩
  intro y hy t ht z hz
  have ht0 : 0 < t := ht.1
  have htR : t ≤ R / 8 := ht.2.trans (min_le_left _ _)
  have htε : t < ε := lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith)
  have hΛ0 : 0 < Λ t := lt_of_lt_of_le ht0 (le_max_right _ _)
  have hΛ1 : Λ t ≤ 1 := (show Λ t < 1 from hεsub ⟨ht0, htε⟩).le
  have hsub : closedBall z (2 * t) ⊆ ball ξ R := by
    intro w hw
    rw [mem_closedBall] at hw hz
    rw [mem_ball] at hy ⊢
    calc dist w ξ ≤ dist w z + dist z y + dist y ξ := dist_triangle4 w z y ξ
      _ < R := by linarith
  have hsubt : closedBall z t ⊆ ball ξ R :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hsubU : closedBall z (2 * t) ⊆ U := hsub.trans (ball_subset_closedBall.trans hBU)
  have hHp : ∫⁻ x in closedBall z (2 * t), ‖H x‖ₑ ^ p ∂V.weight < ⊤ :=
    (lintegral_mono_set (hsub.trans ball_subset_closedBall)).trans_lt hLp
  have hLp' : V.scaledLpNorm H p z t ≤ ENNReal.ofReal (κ * Λ t) := by
    have hI : ∫⁻ x in closedBall z t, ‖H x‖ₑ ^ p ∂V.weight ≤ A :=
      lintegral_mono_set (hsubt.trans ball_subset_closedBall)
    have htn : 0 ≤ t ^ (p - n) := Real.rpow_nonneg ht0.le _
    calc V.scaledLpNorm H p z t
        = (ENNReal.ofReal (t ^ (p - n)) * ∫⁻ x in closedBall z t, ‖H x‖ₑ ^ p ∂V.weight) ^
            (1 / p) := by rw [Varifold.scaledLpNorm, ENNReal.ofReal_rpow_of_pos ht0]
      _ ≤ (ENNReal.ofReal (t ^ (p - n)) * A) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hI) hp1
      _ = ENNReal.ofReal (t ^ (p - n)) ^ (1 / p) * A ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ hp1
      _ = ENNReal.ofReal (t ^ ((p - n) * (1 / p)) * a) := by
          rw [ENNReal.ofReal_rpow_of_nonneg htn hp1, hAa,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg htn _), Real.rpow_mul ht0.le]
      _ ≤ ENNReal.ofReal (κ * Λ t) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : t ^ ((p - n) * (1 / p)) * a / κ ≤ Λ t := le_max_left _ _
          have h2 := (div_le_iff₀ hκ).mp h1
          linarith [mul_comm (Λ t) κ]
  obtain ⟨F, hFb, hFmono, Θ, hΘ0, hΘd, hΘlim⟩ :=
    exists_monotone_ratio_and_density hPm hVP hH hn hp ht0 (by linarith : t < 2 * t) hΛ0 hΛ1
      hsubU hHp hLp'
  refine ⟨Θ, hΘ0, hΘd, fun r hr => ?_⟩
  have h7 : euclideanUnitBallVolume n * Θ ≤
      F r * (r ^ n)⁻¹ * (V.weight (closedBall z r)).toReal + F r - 1 := by
    refine le_of_tendsto hΘlim ?_
    filter_upwards [Ioo_mem_nhdsGT hr.1] with r' hr'
    exact hFmono r' r hr'.1 hr'.2.le hr.2.le
  obtain ⟨hF1, hF3⟩ := hFb r ⟨hr.1, hr.2.le⟩
  have hm : 0 ≤ (r ^ n)⁻¹ * (V.weight (closedBall z r)).toReal :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.1.le n)) ENNReal.toReal_nonneg
  have h8 : F r * (r ^ n)⁻¹ * (V.weight (closedBall z r)).toReal ≤
      Real.exp (Λ t) * (r ^ n)⁻¹ * (V.weight (closedBall z r)).toReal := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hF3 hm
  linarith [le_abs_self (F r - 1)]

private theorem density_lt_of_uniform_monotonicity {μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))}
    (y : EuclideanSpace ℝ (Fin (n + ℓ))) (t₁ : ℝ) (Λ : ℝ → ℝ) (ht₁ : 0 < t₁)
    (hΛ : Tendsto Λ (𝓝[>] 0) (𝓝 0))
    (hmon : ∀ t ∈ Ioc 0 t₁, ∀ z ∈ closedBall y t, ∃ Θ : ℝ, 0 ≤ Θ ∧
      Tendsto (fun r : ℝ => μ (closedBall z r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal Θ)) ∧
      ∀ r ∈ Ioo 0 t, euclideanUnitBallVolume n * Θ ≤
        Real.exp (Λ t) * (r ^ n)⁻¹ * (μ (closedBall z r)).toReal + Λ t)
    (Θy : ℝ) (hΘy : 0 ≤ Θy)
    (hy : Tendsto (fun r : ℝ => μ (closedBall y r) /
      ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal Θy)))
    (c : ℝ) (hc : Θy < c) :
    ∃ d > 0, ∀ z ∈ closedBall y d, ∃ Θ : ℝ, Θ < c ∧
      Tendsto (fun r : ℝ => μ (closedBall z r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal Θ)) := by
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = Θy + (c - Θy) / 3 := ⟨_, rfl⟩
  obtain ⟨a', ha'_def⟩ : ∃ a' : ℝ, a' = Θy + 2 * (c - Θy) / 3 := ⟨_, rfl⟩
  have hb_pos : 0 < b := by rw [hb_def]; linarith
  have hΘb : Θy < b := by rw [hb_def]; linarith
  have hba' : b < a' := by rw [hb_def, ha'_def]; linarith
  have ha'c : a' < c := by rw [ha'_def]; linarith
  have hcont : Tendsto (fun ε : ℝ => (1 + 2 * ε) ^ n * b) (𝓝[>] 0) (𝓝 b) := by
    have h : Continuous (fun ε : ℝ => (1 + 2 * ε) ^ n * b) := by fun_prop
    have h0 := h.tendsto 0
    simp only [mul_zero, add_zero, one_pow, one_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hεev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 + 2 * ε) ^ n * b < a' ∧ ε ∈ Ioc 0 (1 / 2) :=
    (hcont.eventually (eventually_lt_nhds hba')).and (Ioc_mem_nhdsGT (by norm_num))
  obtain ⟨ε, hεa, hε⟩ := hεev.exists
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (1 + 2 * ε) ^ n * b := ⟨_, rfl⟩
  have hac : a < c := by rw [ha_def]; linarith
  have hlt : ENNReal.ofReal Θy < ENNReal.ofReal b :=
    (ENNReal.ofReal_lt_ofReal_iff hb_pos).2 hΘb
  obtain ⟨σ₁, hσ₁pos, hσ₁⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hy (Iio_mem_nhds hlt))
  have hσ₁pos' : (0 : ℝ) < σ₁ := hσ₁pos
  have hmass : ∀ s ∈ Ioo 0 σ₁,
      μ (closedBall y s) ≤ ENNReal.ofReal (b * (euclideanUnitBallVolume n * s ^ n)) := by
    intro s hs
    have h := hσ₁ hs
    simp only [mem_preimage, mem_Iio] at h
    have hne0 : ENNReal.ofReal (euclideanUnitBallVolume n * s ^ n) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos hω (pow_pos hs.1 n)
    rw [ENNReal.div_lt_iff (Or.inl hne0) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul hb_pos.le] at h
    exact h.le
  have hlim : Tendsto (fun t => Real.exp (Λ t) * a + Λ t / euclideanUnitBallVolume n) (𝓝[>] 0)
      (𝓝 (Real.exp 0 * a + 0 / euclideanUnitBallVolume n)) :=
    (((Real.continuous_exp.tendsto 0).comp hΛ).mul_const a).add (hΛ.div_const _)
  rw [Real.exp_zero, one_mul, zero_div, add_zero] at hlim
  obtain ⟨t, ⟨htc, ht⟩, htσ⟩ :=
    (((hlim.eventually (eventually_lt_nhds hac)).and (Ioc_mem_nhdsGT ht₁)).and
      (Ioo_mem_nhdsGT hσ₁pos')).exists
  have ht0 : 0 < t := ht.1
  refine ⟨ε * t, mul_pos hε.1 ht0, ?_⟩
  intro z hz
  have hzy : dist z y ≤ ε * t := mem_closedBall.1 hz
  have hεt : ε * t ≤ t / 2 := by
    have := mul_le_mul_of_nonneg_right hε.2 ht0.le
    linarith
  have hzt : z ∈ closedBall y t := mem_closedBall.2 (by linarith)
  obtain ⟨Θ, -, hΘz, hΘbound⟩ := hmon t ht z hzt
  refine ⟨Θ, ?_, hΘz⟩
  have key := hΘbound (t / 2) ⟨by linarith, by linarith⟩
  have hs : t / 2 + ε * t ∈ Ioo 0 σ₁ := by
    have := mul_pos hε.1 ht0
    exact ⟨by linarith, by linarith [htσ.2]⟩
  have hsub : closedBall z (t / 2) ⊆ closedBall y (t / 2 + ε * t) :=
    closedBall_subset_closedBall' (by linarith)
  have hle := (measure_mono hsub).trans (hmass _ hs)
  have hreal : (μ (closedBall z (t / 2))).toReal ≤
      b * (euclideanUnitBallVolume n * (t / 2 + ε * t) ^ n) :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hb_pos.le (mul_nonneg hω.le (pow_nonneg hs.1.le n))) hle
  have hs_eq : (t / 2 + ε * t) ^ n = (t / 2) ^ n * (1 + 2 * ε) ^ n := by
    rw [← mul_pow]; congr 1; ring
  have hpow : 0 < (t / 2) ^ n := pow_pos (by linarith) n
  have h6 : ((t / 2) ^ n)⁻¹ * (μ (closedBall z (t / 2))).toReal ≤
      euclideanUnitBallVolume n * a := by
    rw [inv_mul_le_iff₀ hpow]
    calc (μ (closedBall z (t / 2))).toReal
        ≤ b * (euclideanUnitBallVolume n * (t / 2 + ε * t) ^ n) := hreal
      _ = (t / 2) ^ n * (euclideanUnitBallVolume n * a) := by rw [hs_eq, ha_def]; ring
  have h7 : euclideanUnitBallVolume n * Θ ≤
      Real.exp (Λ t) * (euclideanUnitBallVolume n * a) + Λ t :=
    calc euclideanUnitBallVolume n * Θ
        ≤ Real.exp (Λ t) * ((t / 2) ^ n)⁻¹ * (μ (closedBall z (t / 2))).toReal + Λ t := key
      _ = Real.exp (Λ t) * (((t / 2) ^ n)⁻¹ * (μ (closedBall z (t / 2))).toReal) + Λ t := by
          ring
      _ ≤ Real.exp (Λ t) * (euclideanUnitBallVolume n * a) + Λ t := by
          gcongr
  have h8 : Θ ≤ Real.exp (Λ t) * a + Λ t / euclideanUnitBallVolume n :=
    calc Θ ≤ (Real.exp (Λ t) * (euclideanUnitBallVolume n * a) + Λ t) / euclideanUnitBallVolume n :=
          (le_div_iff₀' hω).2 h7
      _ = Real.exp (Λ t) * a + Λ t / euclideanUnitBallVolume n := by
          rw [add_div, mul_div_assoc, mul_div_cancel_left₀ a hω.ne']
  linarith

theorem ae_hasWeightedApproximateTangentSpaceAt_of_contDiffOn_graph
    {U M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))} {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ}
    (hU : IsOpen U) (hθ : isLocallyIntegrableMultiplicityOn n U M θ)
    (ξ : EuclideanSpace ℝ (Fin (n + ℓ)))
    (Q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} {R : ℝ}
    (hu : ContDiffOn ℝ 1 u (ball 0 R)) :
    ∀ᵐ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R, Q (y - ξ) = finAddEquivProd.symm (x, u x) →
        HasWeightedApproximateTangentSpaceAt n M θ y
          (Submodule.span ℝ
            (range fun v => Q.symm (finAddEquivProd.symm (v, fderiv ℝ u x v)))) := by
  rcases le_or_gt R 0 with hR | hR
  · refine Eventually.of_forall fun y x hx => absurd hx ?_
    rw [ball_eq_empty.2 hR]
    exact notMem_empty x
  set r : ℕ → ℝ := fun k => R - R / ((k : ℝ) + 2)
  have hr : ∀ k, r k < R := fun k => sub_lt_self _ (by positivity)
  have hlip : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L u (closedBall 0 (r k)) := fun k =>
    (hu.mono (closedBall_subset_ball (hr k))).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall 0 _) (isCompact_closedBall 0 _)
  have hθ' := hθ.preimage_add ξ
  have hU' : IsOpen ((fun y => y + ξ) ⁻¹' U) := hU.preimage (continuous_add_const ξ)
  have hk : ∀ k, ∀ᵐ w ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
      ((fun y => y + ξ) ⁻¹' M), ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (r k),
        w = Q.symm (finAddEquivProd.symm (x, u x)) →
        HasWeightedApproximateTangentSpaceAt n ((fun y => y + ξ) ⁻¹' M) (fun y => θ (y + ξ)) w
          (Submodule.span ℝ (range fun v => Q.symm (finAddEquivProd.symm (v, fderiv ℝ u x v)))) :=
    fun k => ae_hasWeightedApproximateTangentSpaceAt_of_lipschitzOnWith_graph hU' hθ' Q.symm
      (hlip k).choose_spec
  have hτ : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin (n + ℓ)) => y + ξ) μHE[n] μHE[n] :=
    (IsometryEquiv.addRight ξ).measurePreserving_euclideanHausdorffMeasure n
  have hτe : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin (n + ℓ)) => y + ξ) :=
    measurableEmbedding_addRight ξ
  rw [← (hτ.restrict_preimage_emb hτe M).map_eq, hτe.ae_map_iff]
  filter_upwards [ae_all_iff.2 hk] with w hw x hx hxw
  have hw' : w = Q.symm (finAddEquivProd.symm (x, u x)) := by
    rw [← hxw, add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖x‖ < r k := by
    have hxR : ‖x‖ < R := mem_ball_zero_iff.1 hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos (sub_pos.2 hxR) hR)
    refine ⟨k, ?_⟩
    have h1 : R / ((k : ℝ) + 2) < R - ‖x‖ := by
      rw [div_lt_div_iff₀ (by positivity) hR] at hk
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    simp only [r]
    linarith
  exact hasWeightedApproximateTangentSpaceAt_preimage_add_iff.1
    (hw k x (mem_ball_zero_iff.2 hk) hw')

theorem local_multiplicity_one_of_density_one {U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {V : Varifold n U} {M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))}
    {θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ} (hV : V.isVarifoldOf M θ) (hn : 1 ≤ n) {p : ℝ}
    (hp : (n : ℝ) < p) {H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))}
    (hH : V.hasMeanCurvature H) (hint : ∀ᵐ x ∂V.weight, ∃ k : ℕ, 1 ≤ k ∧ θ x = k)
    {ξ : EuclideanSpace ℝ (Fin (n + ℓ))}
    (hξ : HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ ξ 1)
    {R : ℝ} {Q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)} (hR : 0 < R)
    (hBR : closedBall ξ R ⊆ U) (hLp : ∫⁻ x in closedBall ξ R, ‖H x‖ₑ ^ p ∂V.weight < ⊤)
    (hu : ContDiffOn ℝ 1 u (ball 0 R))
    (hgraph : Q '' ((fun x => x - ξ) '' V.supportInDomain) ∩ ball 0 R =
      graphOver u (ball 0 R) ∩ ball 0 R) :
    ∃ s > 0, s ≤ R ∧ (∀ᵐ x ∂V.weight, x ∈ ball ξ s → θ x = 1) ∧
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
        (symmDiff (M ∩ ball ξ s) (V.supportInDomain ∩ ball ξ s)) = 0 ∧
      V.weight.restrict (ball ξ s) =
        (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict
          (V.supportInDomain ∩ ball ξ s) ∧
      (∀ y ∈ ball ξ s ∩ V.supportInDomain,
        HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y 1) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ s → (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
        (symmDiff (Q '' ((fun x => x - ξ) '' M) ∩ ball 0 ρ)
          (graphOver u {x | x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) ρ ∧
            ‖(finAddEquivProd.symm (x, u x) : EuclideanSpace ℝ (Fin (n + ℓ)))‖ < ρ})) = 0 := by
  have hξ' : Tendsto (fun r : ℝ => V.weight (closedBall ξ r) /
      ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 1)) := by
    rw [ENNReal.ofReal_one]
    exact tendsto_measure_closedBall_div_of_hasDimensionalDensityAt hξ
  obtain ⟨hfin, hdensS⟩ :=
    measure_lt_top_and_density_one_of_eq_graph hu hgraph
      (fun x hx => tendsto_graph_measure_closedBall_div hn hu hx)
  obtain ⟨P, hPm, -, hVP⟩ := hV.exists_aemeasurable_toMeasure_eq_map
  obtain ⟨t₁, ht₁, Λ, hΛ, hunif⟩ := uniform_monotonicity_bound hPm hVP hH hn hp hR hBR hLp
  obtain ⟨d, hd, hd2⟩ :=
    density_lt_of_uniform_monotonicity ξ t₁ Λ ht₁ hΛ
      (hunif ξ (mem_ball_self (half_pos hR))) 1 zero_le_one hξ' 2 one_lt_two
  obtain ⟨s, hs, hsR2, hsd⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ R / 2 ∧ s ≤ d :=
    ⟨min (R / 2) d, lt_min (half_pos hR) hd, min_le_left _ _, min_le_right _ _⟩
  have hsR : s ≤ R := hsR2.trans (half_le_self hR.le)
  have hBs : closedBall ξ s ⊆ U := (closedBall_subset_closedBall hsR).trans hBR
  obtain ⟨hΘθ, hΘ0⟩ :=
    ae_density_eq_mult hV hBs
      (hfin s (hsR2.trans_lt (half_lt_self hR)))
      (fun y hy => hdensS y ⟨hy.1, ball_subset_ball hsR hy.2⟩)
  have huniq : ∀ (z : EuclideanSpace ℝ (Fin (n + ℓ))) (a b : ℝ),
      Tendsto (fun r : ℝ => V.weight (closedBall z r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal a)) →
      Tendsto (fun r : ℝ => V.weight (closedBall z r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal b)) →
      ENNReal.ofReal a = ENNReal.ofReal b := fun _ _ _ ha hb => tendsto_nhds_unique ha hb
  have hge1 : ∀ y ∈ V.supportInDomain ∩ ball ξ s, ∃ Θ : ℝ, 1 ≤ Θ ∧
      Tendsto (fun r : ℝ => V.weight (closedBall y r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal Θ)) := by
    rintro y ⟨hyS, hys⟩
    have hyR2 : y ∈ ball ξ (R / 2) := ball_subset_ball hsR2 hys
    obtain ⟨Θy, hΘy0, hΘy, -⟩ := hunif y hyR2 t₁ ⟨ht₁, le_rfl⟩ y (mem_closedBall_self ht₁.le)
    refine ⟨Θy, not_lt.1 fun hlt => ?_, hΘy⟩
    obtain ⟨d', hd', hd'1⟩ :=
      density_lt_of_uniform_monotonicity y t₁ Λ ht₁ hΛ (hunif y hyR2) Θy hΘy0 hΘy 1 hlt
    have hpos : V.weight (ball y d' ∩ ball ξ s) ≠ 0 := by
      have hyW : y ∈ V.weight.support := hyS.2
      exact ((Measure.mem_support_iff_forall y).1 hyW _
        (Filter.inter_mem (ball_mem_nhds y hd') (isOpen_ball.mem_nhds hys))).ne'
    obtain ⟨z, ⟨hzd, hzs⟩, hzΘ, k, hk, hzk⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae (hΘθ.and hint))
    obtain ⟨Θ, hΘ1, hΘ⟩ := hd'1 z (ball_subset_closedBall hzd)
    have heq := huniq z _ _ (hzΘ hzs) hΘ
    rw [hzk] at heq
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (k : ℝ) :=
      ENNReal.one_le_ofReal.2 (by exact_mod_cast hk)
    rw [heq] at h1
    exact absurd (ENNReal.ofReal_lt_one.2 hΘ1) (not_lt.2 h1)
  have hsymm := measure_symmDiff_carrier_supportInDomain_eq_zero hV (ball ξ s)
    measurableSet_ball (ball_subset_closedBall.trans hBs) hΘ0 hge1
  have hmult1 : ∀ᵐ x ∂V.weight, x ∈ ball ξ s → θ x = 1 := by
    filter_upwards [hΘθ, hint] with x hxΘ hxk hxs
    obtain ⟨k, hk, hxk⟩ := hxk
    obtain ⟨Θ, hΘ2, hΘ⟩ := hd2 x (ball_subset_closedBall (ball_subset_ball hsd hxs))
    have heq := huniq x _ _ (hxΘ hxs) hΘ
    rw [hxk] at heq ⊢
    have hk2 : (k : ℝ) < 2 := by
      have h : ENNReal.ofReal (k : ℝ) < ENNReal.ofReal 2 := by
        rw [heq]; exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 hΘ2
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Nat.cast_nonneg k)).1 h
    have hk1 : k = 1 := by
      have : k < 2 := by exact_mod_cast hk2
      omega
    simp [hk1]
  have hweight :=
    weight_restrict_eq_euclideanHausdorffMeasure_restrict hV (ball ξ s)
      measurableSet_ball hmult1 hsymm
  have hdens1 : ∀ y ∈ ball ξ s ∩ V.supportInDomain,
      HasDimensionalDensityAt V.weight.toOuterMeasure (n : ℝ) (Nat.cast_nonneg n) univ y 1 := by
    rintro y ⟨hys, hyS⟩
    have hlim := hdensS y ⟨hyS, ball_subset_ball hsR hys⟩
    have hδ : 0 < s - dist y ξ := sub_pos.2 (mem_ball.1 hys)
    refine hasDimensionalDensityAt_of_tendsto_measure_closedBall_div (hlim.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hsub : closedBall y r ⊆ ball ξ s := by
      intro z hz
      rw [mem_ball]
      calc dist z ξ ≤ dist z y + dist y ξ := dist_triangle _ _ _
        _ ≤ r + dist y ξ := by gcongr; exact mem_closedBall.1 hz
        _ < s := by linarith [hr.2]
    congr 1
    rw [← Measure.restrict_eq_self V.weight hsub, hweight,
      Measure.restrict_apply measurableSet_closedBall]
    congr 1
    ext z
    constructor
    · rintro ⟨hzS, hzr⟩
      exact ⟨hzr, hzS, hsub hzr⟩
    · rintro ⟨hzr, hzS, -⟩
      exact ⟨hzS, hzr⟩
  exact ⟨s, hs, hsR, hmult1, hsymm, hweight, hdens1,
    fun ρ _ hρs => measure_symmDiff_rotated_carrier_graph_eq_zero M V.supportInDomain hsR
      hgraph hsymm ρ hρs⟩

end Allard

end DifferentialGeometry.Analysis.GeometricMeasure
