/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.GraphCampanato
public import DifferentialGeometry.Analysis.GeometricMeasure.Allard.LipschitzApproximation
public import DifferentialGeometry.Analysis.Elliptic.Euclidean.HarmonicApproximation
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.LipschitzWitness

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.GeometricMeasure.Allard

open Varifold
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison

private theorem hilbertSchmidtInner_self_eq_sum_single {m k : ℕ}
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    A.hilbertSchmidtInner A = ∑ i, ‖A (EuclideanSpace.single i 1)‖ ^ 2 := by
  rw [ContinuousLinearMap.hilbertSchmidtInner_eq_sum (EuclideanSpace.basisFun (Fin m) ℝ)]
  simp [EuclideanSpace.basisFun_apply]

private theorem norm_apply_le_sqrt_hilbertSchmidtInner {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) (v : E) : ‖A v‖ ≤ Real.sqrt (A.hilbertSchmidtInner A) * ‖v‖ :=
  (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (Real.abs_le_sqrt (sq_norm_le_hilbertSchmidtInner_self A))) (norm_nonneg v))

private theorem finAddEquivProd_symm_sub {n ℓ : ℕ} (a a' : EuclideanSpace ℝ (Fin n))
    (b b' : EuclideanSpace ℝ (Fin ℓ)) :
    EuclideanSpace.finAddEquivProd.symm (a, b) - EuclideanSpace.finAddEquivProd.symm (a', b') =
      EuclideanSpace.finAddEquivProd.symm (a - a', b - b') := by
  rw [← map_sub]
  rfl

private theorem graph_coordinates (n ℓ : ℕ)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) :
    (∀ (a a' : EuclideanSpace ℝ (Fin n)) (b b' : EuclideanSpace ℝ (Fin ℓ)),
      EuclideanSpace.finAddEquivProd.symm (a, b) - EuclideanSpace.finAddEquivProd.symm (a', b') =
        EuclideanSpace.finAddEquivProd.symm (a - a', b - b')) ∧
    (∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)),
      ‖EuclideanSpace.finAddEquivProd.symm (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2) ∧
    (∀ z : EuclideanSpace ℝ (Fin (n + ℓ)), ∃ (a : EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin ℓ)), z = EuclideanSpace.finAddEquivProd.symm (a, b)) ∧
    ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)),
      (rotatedPlane q).starProjection (q (EuclideanSpace.finAddEquivProd.symm (a, b))) =
        q (EuclideanSpace.finAddEquivProd.symm (a, 0)) :=
  ⟨finAddEquivProd_symm_sub, norm_sq_finAddEquivProd_symm,
    fun z => ⟨(EuclideanSpace.finAddEquivProd z).1, (EuclideanSpace.finAddEquivProd z).2,
      by rw [Prod.mk.eta]; exact (EuclideanSpace.finAddEquivProd.symm_apply_apply z).symm⟩,
    starProjection_rotatedPlane_apply q⟩

private theorem lintegral_closedBall_ofReal_eq : ∀ (n : ℕ) (φ : EuclideanSpace ℝ (Fin n) → ℝ) (r : ℝ), 0 < r → ContinuousOn φ (closedBall 0 r) → (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r, 0 ≤ φ x) → ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ENNReal.ofReal (φ x) = ENNReal.ofReal (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, φ x) := by
  intro n φ r hr hφ hφ0
  have hae : ball (0 : EuclideanSpace ℝ (Fin n)) r =ᵐ[volume] closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
    refine ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
    calc volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)
        = volume (ball (0 : EuclideanSpace ℝ (Fin n)) r ∪ sphere 0 r) := by rw [ball_union_sphere]
      _ ≤ volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) + volume (sphere (0 : EuclideanSpace ℝ (Fin n)) r) := measure_union_le _ _
      _ = volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
        rw [Measure.addHaar_sphere_of_ne_zero volume 0 hr.ne', add_zero]
  rw [← setLIntegral_congr hae]
  have hint : IntegrableOn φ (ball (0 : EuclideanSpace ℝ (Fin n)) r) :=
    (hφ.integrableOn_compact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)] φ :=
    ae_restrict_of_forall_mem measurableSet_ball fun x hx => hφ0 x (ball_subset_closedBall hx)
  exact (ofReal_integral_eq_lintegral_ofReal hint hnn).symm

private theorem graph_measurability : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (R : ℝ), ContinuousOn f (closedBall 0 R) → (∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ closedBall 0 R → MeasurableSet (q '' graphOver f A)) ∧ (∃ Fh : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ)), Measurable Fh ∧ ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R, Fh x = q (EuclideanSpace.finAddEquivProd.symm (x, f x))) ∧ Measurable (fun x : EuclideanSpace ℝ (Fin n) => Real.sqrt (Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun a b : Fin n => inner ℝ (fderiv ℝ f x (EuclideanSpace.single a (1 : ℝ))) (fderiv ℝ f x (EuclideanSpace.single b (1 : ℝ)))))) := by
  intro n ℓ q f R hf
  have hFc : ContinuousOn (fun x => q (EuclideanSpace.finAddEquivProd.symm (x, f x))) (closedBall 0 R) :=
    q.continuous.comp_continuousOn (EuclideanSpace.finAddEquivProd.symm.continuous.comp_continuousOn
      (continuousOn_id.prodMk hf))
  have hFi : Function.Injective (fun x => q (EuclideanSpace.finAddEquivProd.symm (x, f x))) := by
    intro x y hxy
    have h := congrArg (fun z => (EuclideanSpace.finAddEquivProd (q.symm z)).1) hxy
    simpa using h
  refine ⟨fun A hA hAB => ?_, ?_, ?_⟩
  · rw [graphOver, image_image]
    exact hA.image_of_continuousOn_injOn (hFc.mono hAB) hFi.injOn
  · classical
    exact ⟨(closedBall 0 R).piecewise (fun x => q (EuclideanSpace.finAddEquivProd.symm (x, f x))) fun _ => 0,
      hFc.measurable_piecewise continuousOn_const measurableSet_closedBall,
      fun x hx => piecewise_eq_of_mem _ _ _ hx⟩
  · have hΦ : Continuous fun D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => Real.sqrt (Matrix.det
        ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun a b : Fin n =>
          inner ℝ (D (EuclideanSpace.single a (1 : ℝ)))
            (D (EuclideanSpace.single b (1 : ℝ))))) := by
      refine Real.continuous_sqrt.comp (Continuous.matrix_det (continuous_const.add
        (continuous_matrix fun a b => ?_)))
      simp only [Matrix.of_apply]
      exact (continuous_eval_const _).inner (continuous_eval_const _)
    exact hΦ.measurable.comp (measurable_fderiv ℝ f)

private theorem transfer_consequences : ∀ (n ℓ : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (A : Set (EuclideanSpace ℝ (Fin n))) (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + ℓ))) (W : EuclideanSpace ℝ (Fin n) → ℝ), MeasurableSet A → Measurable G → Measurable W → (∀ x, 0 ≤ W x) → (∀ φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞, Measurable φ → ∫⁻ y in S, φ y ∂μ = ∫⁻ x in A, ENNReal.ofReal (W x) * φ (G x)) → (∀ φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ, Measurable φ → ∫ y in S, φ y ∂μ = ∫ x in A, W x * φ (G x)) ∧ ∀ Z : Set (EuclideanSpace ℝ (Fin (n + ℓ))), μ Z = 0 → ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ A → G x ∈ Z → W x = 0 := by
  intro n ℓ μ S A G W hA hG hW hW0 hT
  have hpush : μ.restrict S =
      Measure.map G ((volume.restrict A).withDensity fun x => ENNReal.ofReal (W x)) := by
    ext T hTm
    calc μ.restrict S T = ∫⁻ y in S, T.indicator 1 y ∂μ := (lintegral_indicator_one hTm).symm
      _ = ∫⁻ x in A, ENNReal.ofReal (W x) * T.indicator 1 (G x) :=
          hT _ (measurable_one.indicator hTm)
      _ = ∫⁻ x in A, (G ⁻¹' T).indicator (fun x => ENNReal.ofReal (W x)) x := by
          refine lintegral_congr fun x => ?_
          by_cases hx : G x ∈ T <;> simp [hx]
      _ = ∫⁻ x in G ⁻¹' T, ENNReal.ofReal (W x) ∂(volume.restrict A) :=
          lintegral_indicator (hG hTm) _
      _ = Measure.map G ((volume.restrict A).withDensity fun x => ENNReal.ofReal (W x)) T := by
          rw [Measure.map_apply hG hTm, withDensity_apply _ (hG hTm)]
  refine ⟨fun φ hφ => ?_, fun Z hZ => ?_⟩
  · rw [hpush, integral_map hG.aemeasurable hφ.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hW.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (hW0 x), smul_eq_mul]
  · obtain ⟨Z', hZZ', hZ'm, hZ'0⟩ := exists_measurable_superset_of_null hZ
    have hmeas : Measurable fun x => ENNReal.ofReal (W x) * Z'.indicator 1 (G x) :=
      hW.ennreal_ofReal.mul ((measurable_one.indicator hZ'm).comp hG)
    have h0 : ∫⁻ x in A, ENNReal.ofReal (W x) * Z'.indicator 1 (G x) = 0 := by
      rw [← hT _ (measurable_one.indicator hZ'm), lintegral_indicator_one hZ'm]
      exact nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans hZ'0.le)
    filter_upwards [(ae_restrict_iff' hA).1 ((lintegral_eq_zero_iff hmeas).1 h0)]
      with x hx hxA hGx
    have h1 := hx hxA
    simp only [Set.indicator_of_mem (hZZ' hGx), Pi.one_apply, mul_one, Pi.zero_apply,
      ENNReal.ofReal_eq_zero] at h1
    exact le_antisymm h1 (hW0 x)

private theorem graph_plane_dist : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), Module.finrank ℝ (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v)))) = n ∧ (∀ x : EuclideanSpace ℝ (Fin (n + ℓ)), infDist x (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) + Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) * ‖x‖) ∧ (∀ (x' : EuclideanSpace ℝ (Fin n)) (y c : EuclideanSpace ℝ (Fin ℓ)), infDist (q (EuclideanSpace.finAddEquivProd.symm (x', y)) - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ ‖y - (c + A x')‖) ∧ (∀ (x' : EuclideanSpace ℝ (Fin n)) (y c : EuclideanSpace ℝ (Fin ℓ)), ‖x'‖ ≤ ‖q (EuclideanSpace.finAddEquivProd.symm (x', y)) - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))‖) ∧ ∀ c : EuclideanSpace ℝ (Fin ℓ), ‖q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))‖ = ‖c‖ := by
  intro n ℓ q A
  obtain ⟨hsub, hnorm, hsurj, -⟩ := graph_coordinates n ℓ q
  set S := Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v)))
  have hle : ∀ (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin ℓ)), ‖a‖ ≤ ‖EuclideanSpace.finAddEquivProd.symm (a, b)‖ := by
    intro a b
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hnorm]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hzero : ∀ b : EuclideanSpace ℝ (Fin ℓ), ‖EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), b)‖ = ‖b‖ := by
    intro b
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hnorm, norm_zero, zero_pow two_ne_zero, zero_add]
  have hA : ∀ a : EuclideanSpace ℝ (Fin n), ‖A a‖ ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) * ‖a‖ := by
    intro a
    exact norm_apply_le_sqrt_hilbertSchmidtInner A a
  have hmem : ∀ v : EuclideanSpace ℝ (Fin n), q (EuclideanSpace.finAddEquivProd.symm (v, A v)) ∈ S := fun v => Submodule.subset_span ⟨v, rfl⟩
  have hdiff : ∀ (x' : EuclideanSpace ℝ (Fin n)) (y c : EuclideanSpace ℝ (Fin ℓ)),
      q (EuclideanSpace.finAddEquivProd.symm (x', y)) - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c)) = q (EuclideanSpace.finAddEquivProd.symm (x', y - c)) := by
    intro x' y c
    rw [← map_sub, hsub, sub_zero]
  refine ⟨finrank_span_range_graph q A, fun x => ?_, fun x' y c => ?_,
    fun x' y c => ?_, fun c => ?_⟩
  · obtain ⟨a, b, hab⟩ := hsurj (q.symm x)
    obtain rfl : x = q (EuclideanSpace.finAddEquivProd.symm (a, b)) := by rw [← hab, LinearIsometryEquiv.apply_symm_apply]
    rw [infDist_rotatedPlane q a b,
      LinearIsometryEquiv.norm_map]
    calc infDist (q (EuclideanSpace.finAddEquivProd.symm (a, b))) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
        ≤ dist (q (EuclideanSpace.finAddEquivProd.symm (a, b))) (q (EuclideanSpace.finAddEquivProd.symm (a, A a))) := infDist_le_dist_of_mem (hmem a)
      _ = ‖b - A a‖ := by
        rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, hsub, sub_self, hzero]
      _ ≤ ‖b‖ + ‖A a‖ := norm_sub_le _ _
      _ ≤ ‖b‖ + Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) * ‖EuclideanSpace.finAddEquivProd.symm (a, b)‖ := by
        gcongr
        exact (hA a).trans (mul_le_mul_of_nonneg_left (hle a b) (Real.sqrt_nonneg _))
  · calc infDist (q (EuclideanSpace.finAddEquivProd.symm (x', y)) - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
        ≤ dist (q (EuclideanSpace.finAddEquivProd.symm (x', y)) - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) (q (EuclideanSpace.finAddEquivProd.symm (x', A x'))) :=
          infDist_le_dist_of_mem (hmem x')
      _ = ‖y - (c + A x')‖ := by
        rw [hdiff, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, hsub, sub_self, hzero,
          sub_sub]
  · rw [hdiff, LinearIsometryEquiv.norm_map]
    exact hle x' (y - c)
  · rw [LinearIsometryEquiv.norm_map, hzero]

private theorem lintegral_image_le : ∀ (n N : ℕ) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)) (D : Set (EuclideanSpace ℝ (Fin n))) (K : ℝ≥0), MeasurableSet D → LipschitzOnWith K F D → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ≥0∞, Measurable g → ∫⁻ x in F '' D, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N))) ≤ (K : ℝ≥0∞) ^ n * ∫⁻ x' in D, g (F x') := by
  intro n N F D K hD hF g hg
  have hFm : AEMeasurable F ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict D) :=
    hF.continuousOn.aemeasurable hD
  have hle : (μHE[n] : Measure (EuclideanSpace ℝ (Fin N))).restrict (F '' D) ≤
      ((K : ℝ≥0∞) ^ n) • Measure.map F ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict D) := by
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.restrict_apply hB, Measure.smul_apply, Measure.map_apply_of_aemeasurable hFm hB,
      Measure.restrict_apply' hD, smul_eq_mul]
    have hset : B ∩ F '' D = F '' (F ⁻¹' B ∩ D) := by
      ext y
      constructor
      · rintro ⟨hyB, x, hxD, rfl⟩
        exact ⟨x, ⟨hyB, hxD⟩, rfl⟩
      · rintro ⟨x, ⟨hxB, hxD⟩, rfl⟩
        exact ⟨hxB, x, hxD, rfl⟩
    rw [hset, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume n]
    exact (hF.mono Set.inter_subset_right).euclideanHausdorffMeasure_image_le n
  calc ∫⁻ x in F '' D, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin N)))
      ≤ ∫⁻ x, g x ∂(((K : ℝ≥0∞) ^ n) • Measure.map F ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict D)) :=
        lintegral_mono' hle le_rfl
    _ = (K : ℝ≥0∞) ^ n * ∫⁻ x, g x ∂(Measure.map F ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict D)) := by
        rw [lintegral_smul_measure, smul_eq_mul]
    _ = (K : ℝ≥0∞) ^ n * ∫⁻ x' in D, g (F x') := by
        rw [lintegral_map' hg.aemeasurable hFm]

private theorem graph_lintegral_le : ∀ (n ℓ : ℕ) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (D : Set (EuclideanSpace ℝ (Fin n))) (L : ℝ≥0), MeasurableSet D → LipschitzOnWith L f D → ∀ g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞, Measurable g → ∫⁻ x in q '' graphOver f D, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ ENNReal.ofReal (Real.sqrt (1 + (L : ℝ) ^ 2) ^ n) * ∫⁻ x' in D, g (q (EuclideanSpace.finAddEquivProd.symm (x', f x'))) := by
  intro n ℓ q f D L hD hf g hg
  have hΓ : q '' graphOver f D = (fun x' => q (EuclideanSpace.finAddEquivProd.symm (x', f x'))) '' D := by
    rw [graphOver, Set.image_image]
  have hF := lipschitzOnWith_graph_map q hf
  have hK : ENNReal.ofReal (Real.sqrt (1 + (L : ℝ) ^ 2) ^ n) =
      ((NNReal.sqrt (1 + L ^ 2) : ℝ≥0) : ℝ≥0∞) ^ n := by
    rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt,
      NNReal.coe_add, NNReal.coe_one, NNReal.coe_pow]
  rw [hΓ, hK]
  exact lintegral_image_le n (n + ℓ) _ D _ hD hF g hg

private theorem ball_integral_eq_interval : ∀ (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (a : ℝ),
    (∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) a, φ y) =
      ∫ t in Ioo (-a) a, φ (EuclideanSpace.single (0 : Fin 1) t) := by
  intro φ a
  set e : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have he : ∀ t, e t = EuclideanSpace.single (0 : Fin 1) t := by
    intro t
    ext i
    fin_cases i
    simp [e]
  have hmp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hpre : e ⁻¹' ball (0 : EuclideanSpace ℝ (Fin 1)) a = Ioo (-a) a := by
    ext t
    simp [he, abs_lt]
  rw [← hmp.setIntegral_preimage_emb e.measurableEmbedding φ (ball 0 a), hpre]
  simp_rw [he]

private theorem hilbertSchmidtInner_fderiv_single : ∀ (ℓ : ℕ) (w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin ℓ)) (t : ℝ),
    ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ w (EuclideanSpace.single (0 : Fin 1) t)) (fderiv ℝ w (EuclideanSpace.single (0 : Fin 1) t)) =
      ‖deriv (fun s : ℝ => w (EuclideanSpace.single (0 : Fin 1) s)) t‖ ^ 2 := by
  intro ℓ w t
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hsing : ∀ s : ℝ, EuclideanSpace.single (0 : Fin 1) s = s • e := by
    intro s
    ext i
    fin_cases i
    simp [e]
  have hLHS : ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ w (EuclideanSpace.single (0 : Fin 1) t)) (fderiv ℝ w (EuclideanSpace.single (0 : Fin 1) t)) =
      ‖fderiv ℝ w (EuclideanSpace.single (0 : Fin 1) t) e‖ ^ 2 := by
    rw [hilbertSchmidtInner_self_eq_sum_single]
    simp [e]
  rw [hLHS]
  by_cases hw : DifferentiableAt ℝ w (EuclideanSpace.single (0 : Fin 1) t)
  · have hι : HasDerivAt (fun s : ℝ => EuclideanSpace.single (0 : Fin 1) s) e t := by
      simpa [hsing] using (hasDerivAt_id t).smul_const e
    have hW : HasDerivAt (fun s : ℝ => w (EuclideanSpace.single (0 : Fin 1) s))
        (fderiv ℝ w (EuclideanSpace.single (0 : Fin 1) t) e) t :=
      hw.hasFDerivAt.comp_hasDerivAt t hι
    rw [hW.deriv]
  · have hW : ¬ DifferentiableAt ℝ (fun s : ℝ => w (EuclideanSpace.single (0 : Fin 1) s)) t := by
      intro hW
      apply hw
      set π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
      have hπt : π (EuclideanSpace.single (0 : Fin 1) t) = t := by simp [π]
      have hcomp := DifferentiableAt.comp (EuclideanSpace.single (0 : Fin 1) t)
        (by rw [hπt]; exact hW) π.differentiableAt
      have hw_eq : ((fun s : ℝ => w (EuclideanSpace.single (0 : Fin 1) s)) ∘ π) = w := by
        funext z
        simp only [Function.comp_apply]
        congr 1
        ext i
        fin_cases i
        simp [π]
      rwa [hw_eq] at hcomp
    rw [fderiv_zero_of_not_differentiableAt hw, deriv_zero_of_not_differentiableAt hW]
    simp

private theorem integrableOn_norm_deriv : ∀ (ℓ : ℕ) (W : ℝ → EuclideanSpace ℝ (Fin ℓ)) (a : ℝ) (K : ℝ≥0), LipschitzOnWith K W (Icc (-a) a) → IntegrableOn (fun r => ‖deriv W r‖) (Ioo (-a) a) := by
  intro ℓ W a K hW
  refine Measure.integrableOn_of_bounded (M := K) measure_Ioo_lt_top.ne
    (measurable_deriv W).norm.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall fun r hr => ?_
  rw [norm_norm]
  exact norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2) hW

private theorem ae_abs_deriv_inner_le : ∀ (ℓ : ℕ) (W : ℝ → EuclideanSpace ℝ (Fin ℓ)) (a : ℝ) (K : ℝ≥0) (u : EuclideanSpace ℝ (Fin ℓ)), LipschitzOnWith K W (Icc (-a) a) → ‖u‖ ≤ 1 → ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo (-a) a → |deriv (fun x => inner ℝ u (W x)) r| ≤ ‖deriv W r‖ := by
  intro ℓ W a K u hW hu
  filter_upwards [hW.ae_differentiableWithinAt_of_mem (μ := volume)] with r hr hrI
  have hWr : DifferentiableAt ℝ W r :=
    (hr (Ioo_subset_Icc_self hrI)).differentiableAt (Icc_mem_nhds hrI.1 hrI.2)
  have hd : HasDerivAt (fun x => inner ℝ u (W x)) (inner ℝ u (deriv W r)) r := by
    simpa using (hasDerivAt_const r u).inner ℝ hWr.hasDerivAt
  rw [hd.deriv]
  calc |inner ℝ u (deriv W r)| ≤ ‖u‖ * ‖deriv W r‖ := abs_real_inner_le_norm u (deriv W r)
    _ ≤ 1 * ‖deriv W r‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = ‖deriv W r‖ := one_mul _

private theorem intervalIntegral_le_of_ae_abs_le : ∀ (g h : ℝ → ℝ) (a s t : ℝ), IntegrableOn h (Ioo (-a) a) → s ∈ Icc (-a) a → t ∈ Icc (-a) a → IntervalIntegrable g volume s t → (∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioo (-a) a → |g r| ≤ h r) → ∫ r in s..t, g r ≤ ∫ r in Ioo (-a) a, h r := by
  intro g h a s t hh hs ht hg hgh
  have hsub : uIoc s t ⊆ Ioc (-a) a := by
    intro r hr
    rcases mem_uIoc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨hs.1.trans_lt h1, h2.trans ht.2⟩
    · exact ⟨ht.1.trans_lt h1, h2.trans hs.2⟩
  have hhIoc : IntegrableOn h (Ioc (-a) a) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo enorm_ne_top).2 hh
  have hhI : IntegrableOn h (uIoc s t) := hhIoc.mono_set hsub
  have hgI : IntegrableOn (fun r => ‖g r‖) (uIoc s t) := (intervalIntegrable_iff.1 hg).norm
  have hdom : ∀ᵐ r ∂(volume : Measure ℝ), r ∈ Ioc (-a) a → |g r| ≤ h r := by
    filter_upwards [hgh, Measure.ae_ne volume a] with r hr hra hrI
    exact hr ⟨hrI.1, lt_of_le_of_ne hrI.2 hra⟩
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc (-a) a)] h := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hdom] with r hr hrI
    exact (abs_nonneg _).trans (hr hrI)
  calc ∫ r in s..t, g r ≤ ‖∫ r in s..t, g r‖ := Real.le_norm_self _
    _ ≤ ∫ r in uIoc s t, ‖g r‖ := intervalIntegral.norm_integral_le_integral_norm_uIoc
    _ ≤ ∫ r in uIoc s t, h r := by
        refine setIntegral_mono_on_ae hgI hhI measurableSet_uIoc ?_
        filter_upwards [hdom] with r hr hrI
        rw [Real.norm_eq_abs]
        exact hr (hsub hrI)
    _ ≤ ∫ r in Ioc (-a) a, h r := setIntegral_mono_set hhIoc hnonneg (ae_of_all _ hsub)
    _ = ∫ r in Ioo (-a) a, h r := integral_Ioc_eq_integral_Ioo

private theorem norm_sub_le_integral_deriv : ∀ (ℓ : ℕ) (W : ℝ → EuclideanSpace ℝ (Fin ℓ)) (a : ℝ) (K : ℝ≥0), LipschitzOnWith K W (Icc (-a) a) → ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, ‖W t - W s‖ ≤ ∫ r in Ioo (-a) a, ‖deriv W r‖ := by
  intro ℓ W a K hW s hs t ht
  by_cases hv : W t - W s = 0
  · rw [hv, norm_zero]
    exact integral_nonneg fun r => norm_nonneg _
  have hvn : ‖W t - W s‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  set u : EuclideanSpace ℝ (Fin ℓ) := ‖W t - W s‖⁻¹ • (W t - W s) with hu_def
  have hu : ‖u‖ ≤ 1 := by
    have h1 : ‖u‖ = 1 := by rw [hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
    exact h1.le
  set φ : ℝ → ℝ := fun x => inner ℝ u (W x) with hφ_def
  have hφ : LipschitzOnWith K φ (Icc (-a) a) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    calc dist (φ x) (φ y) = |inner ℝ u (W x - W y)| := by
          rw [Real.dist_eq, inner_sub_right]
      _ ≤ ‖u‖ * ‖W x - W y‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W x - W y‖ := mul_le_of_le_one_left (norm_nonneg _) hu
      _ = dist (W x) (W y) := (dist_eq_norm _ _).symm
      _ ≤ K * dist x y := hW.dist_le_mul x hx y hy
  have hac := (hφ.mono (uIcc_subset_Icc hs ht)).absolutelyContinuousOnInterval
  have hφst : φ t - φ s = ‖W t - W s‖ := by
    change inner ℝ u (W t) - inner ℝ u (W s) = ‖W t - W s‖
    rw [← inner_sub_right, hu_def, real_inner_smul_left, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ hvn, one_mul]
  calc ‖W t - W s‖ = φ t - φ s := hφst.symm
    _ = ∫ r in s..t, deriv φ r := hac.integral_deriv_eq_sub.symm
    _ ≤ ∫ r in Ioo (-a) a, ‖deriv W r‖ :=
      intervalIntegral_le_of_ae_abs_le (deriv φ) (fun r => ‖deriv W r‖) a s t
        (integrableOn_norm_deriv ℓ W a K hW) hs ht hac.intervalIntegrable_deriv
        (ae_abs_deriv_inner_le ℓ W a K u hW hu)

private theorem integral_le_sqrt : ∀ (g : ℝ → ℝ) (a : ℝ), 0 < a →
    IntegrableOn (fun s => g s ^ 2) (Ioo (-a) a) →
    (∫ s in Ioo (-a) a, g s) ≤ Real.sqrt (2 * a * ∫ s in Ioo (-a) a, g s ^ 2) := by
  intro g a ha hg2
  by_cases hg : IntegrableOn g (Ioo (-a) a)
  swap
  · rw [integral_undef hg]
    exact Real.sqrt_nonneg _
  set I := ∫ s in Ioo (-a) a, g s ^ 2
  set J := ∫ s in Ioo (-a) a, |g s|
  have hgJ : (∫ s in Ioo (-a) a, g s) ≤ J :=
    integral_mono hg hg.abs fun s => le_abs_self (g s)
  have hvol : volume.real (Ioo (-a) a) = 2 * a := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]; ring
  set m := J / (2 * a) with hm
  have hvar : ∫ s in Ioo (-a) a, (|g s| - m) ^ 2 = I - 2 * m * J + 2 * a * m ^ 2 := by
    have hpt : ∀ s, (|g s| - m) ^ 2 = (g s ^ 2 - 2 * m * |g s|) + m ^ 2 := by
      intro s; rw [sub_sq, sq_abs]; ring
    have hgm : IntegrableOn (fun s => 2 * m * |g s|) (Ioo (-a) a) := hg.abs.const_mul (2 * m)
    have hsub : IntegrableOn (fun s => g s ^ 2 - 2 * m * |g s|) (Ioo (-a) a) := hg2.sub hgm
    have hc : IntegrableOn (fun _ : ℝ => m ^ 2) (Ioo (-a) a) :=
      integrableOn_const measure_Ioo_lt_top.ne
    simp_rw [hpt]
    rw [integral_add hsub hc, integral_sub hg2 hgm, integral_const_mul, setIntegral_const, hvol,
      smul_eq_mul]
  have hnn : 0 ≤ ∫ s in Ioo (-a) a, (|g s| - m) ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun s _ => sq_nonneg _
  have hJ2 : J ^ 2 ≤ 2 * a * I := by
    rw [hvar, hm] at hnn
    have h2a : (0 : ℝ) < 2 * a := by linarith
    have key : I - 2 * (J / (2 * a)) * J + 2 * a * (J / (2 * a)) ^ 2 = I - J ^ 2 / (2 * a) := by
      field_simp; ring
    rw [key, sub_nonneg, div_le_iff₀ h2a] at hnn
    linarith
  calc (∫ s in Ioo (-a) a, g s) ≤ J := hgJ
    _ ≤ |J| := le_abs_self J
    _ ≤ Real.sqrt (2 * a * I) := Real.abs_le_sqrt hJ2

private theorem interval_sup_le : ∀ (ℓ : ℕ) (W : ℝ → EuclideanSpace ℝ (Fin ℓ)) (a : ℝ) (K : ℝ≥0), 0 < a → LipschitzOnWith K W (Icc (-a) a) → ∀ t ∈ Icc (-a) a, ‖W t‖ ≤ Real.sqrt ((2 * a)⁻¹ * ∫ s in Ioo (-a) a, ‖W s‖ ^ 2) + Real.sqrt (2 * a * ∫ s in Ioo (-a) a, ‖deriv W s‖ ^ 2) := by
  intro ℓ W a K ha hW t ht
  have h2a : 0 < 2 * a := by linarith
  have hfin : volume (Ioo (-a) a) ≠ ∞ := measure_Ioo_lt_top.ne
  have hcont : ContinuousOn (fun s => ‖W s‖) (Icc (-a) a) := hW.continuousOn.norm
  have hW1 : IntegrableOn (fun s => ‖W s‖) (Ioo (-a) a) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hW2 : IntegrableOn (fun s => ‖W s‖ ^ 2) (Ioo (-a) a) :=
    (hcont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hD2 : IntegrableOn (fun s => ‖deriv W s‖ ^ 2) (Ioo (-a) a) := by
    refine Measure.integrableOn_of_bounded (M := (K : ℝ) ^ 2) hfin
      ((measurable_deriv W).norm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_deriv_le_of_lipschitzOn (Icc_mem_nhds hr.1 hr.2) hW) 2
  set D := ∫ r in Ioo (-a) a, ‖deriv W r‖
  have hpt : ∀ s ∈ Ioo (-a) a, ‖W t‖ ≤ ‖W s‖ + D := fun s hs =>
    (norm_le_norm_add_norm_sub' (W t) (W s)).trans (add_le_add le_rfl
      (norm_sub_le_integral_deriv ℓ W a K hW s (Ioo_subset_Icc_self hs) t ht))
  have hvol : volume.real (Ioo (-a) a) = 2 * a := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hconst : IntegrableOn (fun _ : ℝ => ‖W t‖) (Ioo (-a) a) := integrableOn_const hfin
  have hconstD : IntegrableOn (fun _ : ℝ => D) (Ioo (-a) a) := integrableOn_const hfin
  have hsum : IntegrableOn (fun s => ‖W s‖ + D) (Ioo (-a) a) := hW1.add hconstD
  have havg : 2 * a * ‖W t‖ ≤ (∫ s in Ioo (-a) a, ‖W s‖) + 2 * a * D := by
    have h := setIntegral_mono_on hconst hsum measurableSet_Ioo hpt
    rwa [setIntegral_const, integral_add hW1 hconstD, setIntegral_const, hvol, smul_eq_mul,
      smul_eq_mul] at h
  have hinv : (2 * a)⁻¹ * (2 * a) = 1 := inv_mul_cancel₀ h2a.ne'
  have hmean : ‖W t‖ ≤ (2 * a)⁻¹ * (∫ s in Ioo (-a) a, ‖W s‖) + D :=
    calc ‖W t‖ = (2 * a)⁻¹ * (2 * a * ‖W t‖) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ (2 * a)⁻¹ * ((∫ s in Ioo (-a) a, ‖W s‖) + 2 * a * D) :=
        mul_le_mul_of_nonneg_left havg (inv_nonneg.2 h2a.le)
      _ = (2 * a)⁻¹ * (∫ s in Ioo (-a) a, ‖W s‖) + D := by
        rw [mul_add, ← mul_assoc, hinv, one_mul]
  have hW_cs : (2 * a)⁻¹ * (∫ s in Ioo (-a) a, ‖W s‖) ≤
      Real.sqrt ((2 * a)⁻¹ * ∫ s in Ioo (-a) a, ‖W s‖ ^ 2) :=
    calc (2 * a)⁻¹ * (∫ s in Ioo (-a) a, ‖W s‖)
        ≤ (2 * a)⁻¹ * Real.sqrt (2 * a * ∫ s in Ioo (-a) a, ‖W s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (integral_le_sqrt (fun s => ‖W s‖) a ha hW2)
            (inv_nonneg.2 h2a.le)
      _ = Real.sqrt ((2 * a)⁻¹ ^ 2 * (2 * a * ∫ s in Ioo (-a) a, ‖W s‖ ^ 2)) := by
          rw [Real.sqrt_mul (sq_nonneg (2 * a)⁻¹), Real.sqrt_sq (inv_nonneg.2 h2a.le)]
      _ = Real.sqrt ((2 * a)⁻¹ * ∫ s in Ioo (-a) a, ‖W s‖ ^ 2) := by
          rw [sq, mul_assoc, ← mul_assoc (2 * a)⁻¹ (2 * a), hinv, one_mul]
  have hD_cs : D ≤ Real.sqrt (2 * a * ∫ s in Ioo (-a) a, ‖deriv W s‖ ^ 2) :=
    integral_le_sqrt (fun s => ‖deriv W s‖) a ha hD2
  exact hmean.trans (add_le_add hW_cs hD_cs)

private theorem one_dim_sup_le : ∀ (ℓ : ℕ) (w : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin ℓ)) (a : ℝ) (K : ℝ≥0), 0 < a → LipschitzOnWith K w (closedBall 0 a) → ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) a, ‖w x‖ ≤ Real.sqrt ((2 * a)⁻¹ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) a, ‖w y‖ ^ 2) + Real.sqrt (2 * a * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) a, ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ w y) (fderiv ℝ w y)) := by
  intro ℓ w a K ha hw x hx
  set W : ℝ → EuclideanSpace ℝ (Fin ℓ) := fun s => w (EuclideanSpace.single (0 : Fin 1) s)
  have hmaps : ∀ s ∈ Icc (-a) a,
      EuclideanSpace.single (0 : Fin 1) s ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) a := by
    intro s hs
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_le.mpr hs
  have hWlip : LipschitzOnWith K W (Icc (-a) a) := by
    intro s hs t ht
    simpa only [W, PiLp.edist_single_same] using hw (hmaps s hs) (hmaps t ht)
  have hx_eq : EuclideanSpace.single (0 : Fin 1) (x 0) = x := by
    ext i
    rw [Subsingleton.elim i 0, PiLp.single_eq_same]
  have hx0 : x 0 ∈ Icc (-a) a := by
    have h := mem_closedBall_zero_iff.mp hx
    rw [← hx_eq, PiLp.norm_single, Real.norm_eq_abs] at h
    exact abs_le.mp h
  have h1 : (∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) a, ‖w y‖ ^ 2) = ∫ s in Ioo (-a) a, ‖W s‖ ^ 2 :=
    ball_integral_eq_interval (fun y => ‖w y‖ ^ 2) a
  have h2 : (∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) a, ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ w y) (fderiv ℝ w y)) =
      ∫ s in Ioo (-a) a, ‖deriv W s‖ ^ 2 := by
    rw [ball_integral_eq_interval (fun y => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ w y) (fderiv ℝ w y)) a]
    exact integral_congr_ae (ae_of_all _ fun s =>
      hilbertSchmidtInner_fderiv_single ℓ w s)
  have hWx : W (x 0) = w x := congrArg w hx_eq
  rw [h1, h2, ← hWx]
  exact interval_sup_le ℓ W a K ha hWlip (x 0) hx0

private theorem infDist_le_infDist_add_hilbertSchmidt : ∀ (n ℓ : ℕ) (P Q : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ)))) (x : EuclideanSpace ℝ (Fin (n + ℓ))), infDist x (P : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ infDist x (Q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) + Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner (P.starProjection - Q.starProjection) (P.starProjection - Q.starProjection)) * ‖x‖ := by
  intro n ℓ P Q x
  set A := P.starProjection - Q.starProjection with hA
  have hAx : ‖A x‖ ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) * ‖x‖ :=
    norm_apply_le_sqrt_hilbertSchmidtInner A x
  rw [← P.dist_starProjection_eq_infDist x, ← Q.dist_starProjection_eq_infDist x,
    dist_eq_norm, dist_eq_norm]
  have hx : x - P.starProjection x = (x - Q.starProjection x) - A x := by
    rw [hA, sub_apply]
    abel
  calc ‖x - P.starProjection x‖ ≤ ‖x - Q.starProjection x‖ + ‖A x‖ := by
        rw [hx]
        exact norm_sub_le _ _
    _ ≤ ‖x - Q.starProjection x‖ + Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) * ‖x‖ := by gcongr

private theorem setLIntegral_rpow_le_holder : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (B : Set X) (g : X → ℝ≥0∞) (p q : ℝ), 0 < q → q ≤ p → ∫⁻ x in B, g x ^ q ∂μ ≤ (∫⁻ x in B, g x ^ p ∂μ) ^ (q / p) * μ B ^ (1 - q / p) := by
  intro X _ μ B g p q hq hqp
  have hp : 0 < p := hq.trans_le hqp
  have ha : 0 ≤ q / p := (div_pos hq hp).le
  have hb : 0 ≤ 1 - q / p := sub_nonneg.mpr ((div_le_one hp).mpr hqp)
  have hab : q / p + (1 - q / p) = 1 := add_sub_cancel _ _
  have hpq : p / q * (q / p) = 1 := by field_simp
  have hqp' : q * (p / q) = p := by field_simp
  obtain ⟨G, hGm, hGg, hG⟩ := exists_measurable_le_lintegral_eq (μ.restrict B) fun x => g x ^ q
  have hGF : ∀ x, (G x ^ (p / q)) ^ (q / p) * (1 : ℝ≥0∞) ^ (1 - q / p) = G x := fun x => by
    rw [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, hpq, ENNReal.rpow_one]
  have hH := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict B)
    (hGm.pow_const (p / q)).aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞))) ha hb hab
  have hGp : ∀ x, G x ^ (p / q) ≤ g x ^ p := fun x => by
    calc G x ^ (p / q) ≤ (g x ^ q) ^ (p / q) := ENNReal.rpow_le_rpow (hGg x) (div_pos hp hq).le
      _ = g x ^ p := by rw [← ENNReal.rpow_mul, hqp']
  calc ∫⁻ x in B, g x ^ q ∂μ = ∫⁻ x in B, G x ∂μ := hG
    _ = ∫⁻ x in B, (G x ^ (p / q)) ^ (q / p) * (1 : ℝ≥0∞) ^ (1 - q / p) ∂μ := by
        simp only [hGF]
    _ ≤ (∫⁻ x in B, G x ^ (p / q) ∂μ) ^ (q / p) * (∫⁻ _ in B, (1 : ℝ≥0∞) ∂μ) ^ (1 - q / p) := hH
    _ = (∫⁻ x in B, G x ^ (p / q) ∂μ) ^ (q / p) * μ B ^ (1 - q / p) := by
        rw [setLIntegral_one]
    _ ≤ (∫⁻ x in B, g x ^ p ∂μ) ^ (q / p) * μ B ^ (1 - q / p) := by
        gcongr
        exact hGp _

private theorem lipschitz_fderiv_facts : ∀ (n ℓ : ℕ) (r : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), LipschitzOnWith 1 f (closedBall 0 r) → Measurable (fun x => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) ∧ (∀ j : Fin ℓ, Measurable (gradient (fun y => f y j))) ∧ (∀ x, 0 ≤ ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) ∧ (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ n ∧ ∀ j : Fin ℓ, ‖gradient (fun y => f y j) x‖ ≤ 1) ∧ ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball 0 r → ∀ j : Fin ℓ, ‖gradient (fun y => f y j) x‖ ^ 2 ≤ ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by
  intro n ℓ r f hf
  have hnhds : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, closedBall (0 : EuclideanSpace ℝ (Fin n)) r ∈ 𝓝 x := fun x hx =>
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
  have hfj : ∀ j : Fin ℓ, LipschitzOnWith 1 (fun y => f y j) (closedBall 0 r) := by
    intro j
    refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    calc dist (f y j) (f z j) ≤ dist (f y) (f z) := PiLp.dist_apply_le _ _ _
      _ ≤ (1 : ℝ≥0) * dist y z := hf.dist_le_mul y hy z hz
  have hgrad : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖gradient g x‖ ^ 2 = ∑ i, (fderiv ℝ g x (EuclideanSpace.single i 1)) ^ 2 := by
    intro g x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
      (x := EuclideanSpace.single i 1) (y := fderiv ℝ g x)
    rw [EuclideanSpace.inner_single_right] at h
    rw [Real.norm_eq_abs, sq_abs]
    simpa [gradient] using congrArg (· ^ 2) h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hcont : Continuous fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => ContinuousLinearMap.hilbertSchmidtInner A A := by
      simp only [hilbertSchmidtInner_self_eq_sum_single]
      fun_prop
    exact hcont.measurable.comp (measurable_fderiv ℝ f)
  · intro j
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (fun y => f y j))
  · intro x
    simp only [hilbertSchmidtInner_self_eq_sum_single]
    positivity
  · intro x hx
    refine ⟨?_, fun j => ?_⟩
    · have h1 : ‖fderiv ℝ f x‖ ≤ 1 := by
        simpa using norm_fderiv_le_of_lipschitzOn ℝ (hnhds x hx) hf
      simp only [hilbertSchmidtInner_self_eq_sum_single]
      calc ∑ i : Fin n, ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have : ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ≤ 1 := by
              calc _ ≤ ‖fderiv ℝ f x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
                    (fderiv ℝ f x).le_opNorm _
                _ ≤ 1 := by simpa using h1
            exact pow_le_one₀ (norm_nonneg _) this
        _ = n := by simp
    · have h1 : ‖fderiv ℝ (fun y => f y j) x‖ ≤ 1 := by
        simpa using norm_fderiv_le_of_lipschitzOn ℝ (hnhds x hx) (hfj j)
      simpa [gradient] using h1
  · filter_upwards [hf.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hxb j
    have hd : DifferentiableAt ℝ f x :=
      (hx (ball_subset_closedBall hxb)).differentiableAt (hnhds x hxb)
    have hfd : fderiv ℝ (fun y => f y j) x =
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).comp (fderiv ℝ f x) :=
      ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    rw [hgrad, hfd]
    simp only [hilbertSchmidtInner_self_eq_sum_single]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ContinuousLinearMap.comp_apply, ← sq_abs]
    have h := PiLp.norm_apply_le (fderiv ℝ f x (EuclideanSpace.single i 1)) j
    exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem energy_bound : ∀ (n ℓ : ℕ) (K0 σ E : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (W : EuclideanSpace ℝ (Fin n) → ℝ), 0 ≤ K0 → 0 < σ → 0 ≤ E → LipschitzOnWith 1 f (closedBall 0 (σ / 2)) → Measurable W → (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball 0 (3 * σ / 8) → W x = 0 ∨ 1 ≤ W x) → volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) ≤ ENNReal.ofReal (K0 * E * σ ^ n) → ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * W x) ≤ ENNReal.ofReal (K0 * E * σ ^ n) → IntegrableOn (fun x => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8)) ∧ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ (1 + n) * K0 * E * σ ^ n := by
  intro n ℓ K0 σ E f W hK0 hσ hE hf hW hW01 hN hWE
  obtain ⟨hmeas, -, hnonneg, hbound, -⟩ :=
    lipschitz_fderiv_facts n ℓ (σ / 2) f hf
  set B1 : Set (EuclideanSpace ℝ (Fin n)) := ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8)
  have hB1meas : MeasurableSet B1 := measurableSet_ball
  have hle : ∀ x ∈ B1, ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ n := fun x hx =>
    (hbound x (ball_subset_ball (by linarith) hx)).1
  have hint : IntegrableOn (fun x => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) B1 := by
    refine Measure.integrableOn_of_bounded (M := n) measure_ball_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hB1meas] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
    exact hle x hx
  refine ⟨hint, ?_⟩
  set N : Set (EuclideanSpace ℝ (Fin n)) := B1 ∩ {x | W x = 0}
  have hNmeas : MeasurableSet N := hB1meas.inter (hW (measurableSet_singleton 0))
  have hNsub : N ⊆ B1 := inter_subset_left
  have ha : 0 ≤ K0 * E * σ ^ n := by positivity
  have hpt : ∀ᵐ x ∂(volume.restrict B1), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) ≤
      ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * W x) +
        N.indicator (fun _ => ENNReal.ofReal n) x := by
    rw [ae_restrict_iff' hB1meas]
    filter_upwards [hW01] with x hx hxB
    rcases hx hxB with h0 | h1
    · rw [indicator_of_mem (show x ∈ N from ⟨hxB, h0⟩)]
      exact le_add_left (ENNReal.ofReal_le_ofReal (hle x hxB))
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      calc ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) = ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * 1 := (mul_one _).symm
        _ ≤ ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * W x := mul_le_mul_of_nonneg_left h1 (hnonneg x)
  have hlint : ∫⁻ x in B1, ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) ≤
      ENNReal.ofReal ((1 + n) * K0 * E * σ ^ n) := by
    calc ∫⁻ x in B1, ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x))
        ≤ ∫⁻ x in B1, (ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * W x) +
            N.indicator (fun _ => ENNReal.ofReal n) x) := lintegral_mono_ae hpt
      _ = (∫⁻ x in B1, ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * W x)) +
            ENNReal.ofReal n * volume N := by
          rw [lintegral_add_right _ (measurable_const.indicator hNmeas),
            lintegral_indicator_const hNmeas, Measure.restrict_apply hNmeas,
            inter_eq_left.mpr hNsub]
      _ ≤ ENNReal.ofReal (K0 * E * σ ^ n) + ENNReal.ofReal n * ENNReal.ofReal (K0 * E * σ ^ n) := by
          gcongr
      _ = ENNReal.ofReal ((1 + n) * K0 * E * σ ^ n) := by
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg n),
            ← ENNReal.ofReal_add ha (mul_nonneg (Nat.cast_nonneg n) ha)]
          congr 1
          ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg) hmeas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

private theorem setIntegral_le_sqrt_mul_sqrt : ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) (S : Set X) (g D : X → ℝ), μ S < ⊤ → AEStronglyMeasurable g (μ.restrict S) → IntegrableOn D S μ → (∀ᵐ x ∂(μ.restrict S), 0 ≤ g x ∧ g x ^ 2 ≤ D x) → ∫ x in S, g x ∂μ ≤ Real.sqrt (μ S).toReal * Real.sqrt (∫ x in S, D x ∂μ) := by
  intro X _ μ S g D hS hg hD hgD
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hS.ne
  have hg2 : Integrable (fun x => g x ^ 2) (μ.restrict S) :=
    Integrable.mono' hD (hg.pow 2)
      (hgD.mono fun x hx => (Real.norm_of_nonneg (sq_nonneg (g x))).le.trans hx.2)
  have hgL2 : MemLp g (ENNReal.ofReal 2) (μ.restrict S) := by
    rw [← integrable_norm_rpow_iff hg (by simp) ENNReal.ofReal_ne_top]
    refine hg2.congr (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal zero_le_two, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (f := g) (g := fun _ => (1 : ℝ))
    Real.HolderConjugate.two_two (hgD.mono fun x hx => hx.1) (ae_of_all _ fun _ => zero_le_one)
    hgL2 (memLp_const 1)
  simp only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul, measureReal_def,
    Measure.restrict_apply_univ, ← Real.sqrt_eq_rpow] at hH
  have hmono : ∫ x in S, g x ^ 2 ∂μ ≤ ∫ x in S, D x ∂μ :=
    integral_mono_ae hg2 hD (hgD.mono fun x hx => hx.2)
  calc ∫ x in S, g x ∂μ ≤ Real.sqrt (∫ x in S, g x ^ 2 ∂μ) * Real.sqrt (μ S).toReal := hH
    _ ≤ Real.sqrt (∫ x in S, D x ∂μ) * Real.sqrt (μ S).toReal :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _)
    _ = Real.sqrt (μ S).toReal * Real.sqrt (∫ x in S, D x ∂μ) := mul_comm _ _

private theorem weight_error_bound : ∀ (n ℓ : ℕ) (cJ σ κ M : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (W ζ : EuclideanSpace ℝ (Fin n) → ℝ) (j : Fin ℓ), 0 ≤ cJ → 0 < σ → 0 ≤ κ → κ ≤ 1 → LipschitzOnWith 1 f (closedBall 0 (σ / 2)) → Measurable W → (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball 0 (3 * σ / 8) → W x = 0 ∨ (1 ≤ W x ∧ W x ≤ (1 + κ) * (1 + cJ * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)))) → (∀ x, ‖gradient ζ x‖ ≤ M) → |(∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x)) - ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x| ≤ M * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0})).toReal + M * κ * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ‖gradient (fun y => f y j) x‖) + 2 * cJ * M * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by
  intro n ℓ cJ σ κ M f W ζ j hcJ hσ hκ0 hκ1 hf hW hH1 hζ
  obtain ⟨hDm, hGm, hD0, hbd, -⟩ := lipschitz_fderiv_facts n ℓ (σ / 2) f hf
  have hB21 : ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4) ⊆ ball 0 (3 * σ / 8) := ball_subset_ball (by linarith)
  have hB1h : ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ⊆ ball 0 (σ / 2) := ball_subset_ball (by linarith)
  have hB2fin : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) ≠ ∞ := measure_ball_lt_top.ne
  have hM : 0 ≤ M := (norm_nonneg _).trans (hζ 0)
  have hζm : Measurable (gradient ζ) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
      (measurable_fderiv ℝ ζ)
  have hum : Measurable fun x => inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) :=
    continuous_inner.measurable.comp ((hGm j).prodMk hζm)
  have hu_le : ∀ x, |inner ℝ (gradient (fun y => f y j) x) (gradient ζ x)| ≤
      M * ‖gradient (fun y => f y j) x‖ := fun x =>
    (abs_real_inner_le_norm _ _).trans <| by
      rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hζ x) (norm_nonneg _)
  have hu_int : IntegrableOn (fun x => inner ℝ (gradient (fun y => f y j) x) (gradient ζ x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) := by
    refine Measure.integrableOn_of_bounded (M := M) hB2fin hum.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs]
    exact (hu_le x).trans (mul_le_of_le_one_right hM ((hbd x (hB1h (hB21 hx))).2 j))
  have hG_int : IntegrableOn (fun x => ‖gradient (fun y => f y j) x‖)
      (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) := by
    refine Measure.integrableOn_of_bounded (M := 1) hB2fin (hGm j).norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [norm_norm]
    exact (hbd x (hB1h (hB21 hx))).2 j
  have hD_int : IntegrableOn (fun x => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) := by
    refine Measure.integrableOn_of_bounded (M := n) hB2fin hDm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hD0 x)]
    exact (hbd x (hB1h (hB21 hx))).1
  have hN : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) :=
    measurableSet_ball.inter (measurableSet_eq_fun hW measurable_const)
  have hI_int : IntegrableOn ((ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}).indicator fun _ => M)
      (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) :=
    (integrableOn_const hB2fin).indicator hN
  have hIG_int : IntegrableOn (fun x => (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}).indicator
      (fun _ => M) x + M * κ * ‖gradient (fun y => f y j) x‖) (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) :=
    hI_int.add (hG_int.const_mul (M * κ))
  have hh_int : IntegrableOn (fun x => (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}).indicator
      (fun _ => M) x + M * κ * ‖gradient (fun y => f y j) x‖ + 2 * cJ * M * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x))
      (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) :=
    hIG_int.add (hD_int.const_mul (2 * cJ * M))
  have hpt : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4))),
      ‖inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) -
          inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x‖ ≤
        (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}).indicator (fun _ => M) x +
          M * κ * ‖gradient (fun y => f y j) x‖ + 2 * cJ * M * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hH1] with x hx hHx
    have hx1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) := hB21 hx
    have hG1 : ‖gradient (fun y => f y j) x‖ ≤ 1 := (hbd x (hB1h hx1)).2 j
    have hG0 : 0 ≤ ‖gradient (fun y => f y j) x‖ := norm_nonneg _
    have hDx : 0 ≤ ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := hD0 x
    have hux := hu_le x
    have hκG : 0 ≤ M * κ * ‖gradient (fun y => f y j) x‖ := by positivity
    have hcD : 0 ≤ 2 * cJ * M * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by positivity
    rw [Real.norm_eq_abs]
    rcases hHx hx1 with h0 | ⟨h1, h2⟩
    · rw [indicator_of_mem (show x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0} from ⟨hx1, h0⟩),
        h0, mul_zero, sub_zero]
      have hMG : M * ‖gradient (fun y => f y j) x‖ ≤ M := mul_le_of_le_one_right hM hG1
      linarith
    · rw [indicator_of_notMem (fun h : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0} => by
        have h' : W x = 0 := h.2
        linarith), zero_add]
      have hw1 : 0 ≤ W x - 1 := by linarith
      have hwκ : W x - 1 ≤ κ + 2 * cJ * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by
        nlinarith [mul_le_mul_of_nonneg_right (show 1 + κ ≤ 2 by linarith) (mul_nonneg hcJ hDx)]
      rw [show inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) -
            inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x =
          -(inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * (W x - 1)) by ring,
        abs_neg, abs_mul, abs_of_nonneg hw1]
      calc |inner ℝ (gradient (fun y => f y j) x) (gradient ζ x)| * (W x - 1)
          ≤ M * ‖gradient (fun y => f y j) x‖ * (κ + 2 * cJ * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) :=
            mul_le_mul hux hwκ hw1 (mul_nonneg hM hG0)
        _ = M * κ * ‖gradient (fun y => f y j) x‖ +
              2 * cJ * M * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * ‖gradient (fun y => f y j) x‖ := by ring
        _ ≤ M * κ * ‖gradient (fun y => f y j) x‖ + 2 * cJ * M * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by
            linarith [mul_le_of_le_one_right hcD hG1]
  have hdiff_int : IntegrableOn (fun x => inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) -
      inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x) (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) :=
    Integrable.mono' hh_int (hum.sub (hum.mul hW)).aestronglyMeasurable hpt
  have huW_int : IntegrableOn (fun x => inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x)
      (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4)) := by
    refine (hu_int.sub hdiff_int).congr ?_
    filter_upwards with x
    simp
  have hNfin : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) ≠ ∞ :=
    ((measure_mono inter_subset_left).trans_lt measure_ball_lt_top).ne
  have hI : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4),
      (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}).indicator (fun _ => M) x ≤
      M * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0})).toReal := by
    rw [integral_indicator_const M hN, measureReal_restrict_apply hN, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left hNfin) hM
  calc |(∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x)) -
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4),
          inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x|
      = ‖∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), (inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) -
          inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x)‖ := by
        rw [integral_sub hu_int huW_int, Real.norm_eq_abs]
    _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ((ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}).indicator
          (fun _ => M) x + M * κ * ‖gradient (fun y => f y j) x‖ +
          2 * cJ * M * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) :=
        norm_integral_le_of_norm_le hh_int hpt
    _ = (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4),
          (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}).indicator (fun _ => M) x) +
          M * κ * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ‖gradient (fun y => f y j) x‖) +
          2 * cJ * M * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by
        rw [integral_add hIG_int (hD_int.const_mul (2 * cJ * M)),
          integral_add hI_int (hG_int.const_mul (M * κ)), integral_const_mul, integral_const_mul]
    _ ≤ M * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0})).toReal +
          M * κ * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ‖gradient (fun y => f y j) x‖) +
          2 * cJ * M * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by
        linarith

private theorem weighted_energy_weak_equation : ∀ n ℓ : ℕ, 1 ≤ n → ∀ K0 cJ : ℝ, 0 ≤ K0 → 0 ≤ cJ → ∃ C : ℝ, 0 < C ∧ ∀ (σ κ E h : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (W : EuclideanSpace ℝ (Fin n) → ℝ), 0 < σ → 0 ≤ κ → κ ≤ 1 → 0 ≤ E → 0 ≤ h → LipschitzOnWith 1 f (closedBall 0 (σ / 2)) → Measurable W → (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball 0 (3 * σ / 8) → W x = 0 ∨ (1 ≤ W x ∧ W x ≤ (1 + κ) * (1 + cJ * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)))) → volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) ≤ ENNReal.ofReal (K0 * E * σ ^ n) → ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * W x) ≤ ENNReal.ofReal (K0 * E * σ ^ n) → (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ C * E * σ ^ n) ∧ ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball 0 (σ / 4) → ∀ M : ℝ, (∀ x, ‖gradient ζ x‖ ≤ M) → ∀ j : Fin ℓ, |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x| ≤ K0 * (E + h) * M * σ ^ n → |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x)| ≤ C * (E + h + κ * Real.sqrt E) * M * σ ^ n := by
  intro n ℓ _ K0 cJ hK0 hcJ
  obtain ⟨ω, hω⟩ : ∃ ω : ℝ, ω = (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := ⟨_, rfl⟩
  obtain ⟨CE, hCE⟩ : ∃ CE : ℝ, CE = (1 + n) * K0 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ,
      C = max (max CE (2 * K0 + 2 * cJ * CE)) (max (Real.sqrt (ω * CE)) 1) := ⟨_, rfl⟩
  have hω0 : 0 ≤ ω := by rw [hω]; exact ENNReal.toReal_nonneg
  have hCE0 : 0 ≤ CE := by rw [hCE]; positivity
  have hCEC : CE ≤ C := by rw [hC]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hKC : 2 * K0 + 2 * cJ * CE ≤ C := by
    rw [hC]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hsqC : Real.sqrt (ω * CE) ≤ C := by
    rw [hC]; exact (le_max_left _ _).trans (le_max_right _ _)
  have h1C : 1 ≤ C := by rw [hC]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hK0C : K0 ≤ C := by linarith [mul_nonneg hcJ hCE0]
  refine ⟨C, one_pos.trans_le h1C, ?_⟩
  intro σ κ E h f W hσ hκ0 hκ1 hE hh hf hW hH1 hH2 hH3
  have hσn : 0 ≤ σ ^ n := pow_nonneg hσ.le n
  have hKE : 0 ≤ K0 * E * σ ^ n := by positivity
  obtain ⟨-, hGmeas, hDnn, -, hae⟩ := lipschitz_fderiv_facts n ℓ (σ / 2) f hf
  have hH1' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball 0 (3 * σ / 8) → W x = 0 ∨ 1 ≤ W x := by
    filter_upwards [hH1] with x hx hxB
    exact (hx hxB).imp id And.left
  obtain ⟨hDint, hEnergy⟩ :=
    energy_bound n ℓ K0 σ E f W hK0 hσ hE hf hW hH1' hH2 hH3
  refine ⟨?_, ?_⟩
  · calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)
        ≤ (1 + n) * K0 * E * σ ^ n := hEnergy
      _ = CE * (E * σ ^ n) := by rw [hCE]; ring
      _ ≤ C * (E * σ ^ n) := mul_le_mul_of_nonneg_right hCEC (mul_nonneg hE hσn)
      _ = C * E * σ ^ n := by ring
  intro ζ _ _ _ M hM j hWeq
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have herr := weight_error_bound n ℓ cJ σ κ M f W ζ j hcJ hσ hκ0 hκ1 hf hW
    hH1 hM
  have hN : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0})).toReal ≤ K0 * E * σ ^ n :=
    ENNReal.toReal_le_of_le_ofReal hKE hH2
  have hB21 : ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4) ⊆ ball 0 (3 * σ / 8) := ball_subset_ball (by linarith)
  have hB2 : ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4) ⊆ ball 0 (σ / 2) := ball_subset_ball (by linarith)
  have hD2 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ CE * E * σ ^ n :=
    calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)
        ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) :=
          setIntegral_mono_set hDint (ae_of_all _ hDnn) hB21.eventuallyLE
      _ ≤ (1 + n) * K0 * E * σ ^ n := hEnergy
      _ = CE * E * σ ^ n := by rw [hCE]
  have hG : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ‖gradient (fun y => f y j) x‖ ≤
      Real.sqrt (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4))).toReal *
        Real.sqrt (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) := by
    refine setIntegral_le_sqrt_mul_sqrt (EuclideanSpace ℝ (Fin n)) volume (ball 0 (σ / 4))
      (fun x => ‖gradient (fun y => f y j) x‖) (fun x => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x))
      measure_ball_lt_top (hGmeas j).norm.aestronglyMeasurable (hDint.mono_set hB21) ?_
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hae] with x hx hxB
    exact ⟨norm_nonneg _, hx (hB2 hxB) j⟩
  have hvol : (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4))).toReal ≤ ω * σ ^ n := by
    have hσ4 : (0 : ℝ) < σ / 4 := by positivity
    rw [Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin n)) hσ4, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hσ4.le n), ← hω, mul_comm ω]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ4.le (by linarith) n) hω0
  have hGb : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ‖gradient (fun y => f y j) x‖ ≤
      Real.sqrt (ω * CE) * σ ^ n * Real.sqrt E :=
    calc ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ‖gradient (fun y => f y j) x‖
        ≤ Real.sqrt (volume (ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4))).toReal *
            Real.sqrt (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) := hG
      _ ≤ Real.sqrt (ω * σ ^ n) * Real.sqrt (CE * E * σ ^ n) :=
          mul_le_mul (Real.sqrt_le_sqrt hvol) (Real.sqrt_le_sqrt hD2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (ω * CE) * σ ^ n * Real.sqrt E := by
          rw [← Real.sqrt_mul (mul_nonneg hω0 hσn),
            show ω * σ ^ n * (CE * E * σ ^ n) = (σ ^ n) ^ 2 * (ω * CE * E) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hσn, Real.sqrt_mul (mul_nonneg hω0 hCE0)]
          ring
  have h1 := mul_le_mul_of_nonneg_left hN hM0
  have h2 := mul_le_mul_of_nonneg_left hGb (mul_nonneg hM0 hκ0)
  have h3 := mul_le_mul_of_nonneg_left hD2 (mul_nonneg (mul_nonneg zero_le_two hcJ) hM0)
  have hfinal : K0 * (E + h) * M * σ ^ n + (M * (K0 * E * σ ^ n) +
      M * κ * (Real.sqrt (ω * CE) * σ ^ n * Real.sqrt E) + 2 * cJ * M * (CE * E * σ ^ n)) ≤
      C * (E + h + κ * Real.sqrt E) * M * σ ^ n := by
    have e1 := mul_le_mul_of_nonneg_right hKC hE
    have e2 := mul_le_mul_of_nonneg_right hK0C hh
    have e3 := mul_le_mul_of_nonneg_right hsqC (mul_nonneg hκ0 (Real.sqrt_nonneg E))
    calc K0 * (E + h) * M * σ ^ n + (M * (K0 * E * σ ^ n) +
          M * κ * (Real.sqrt (ω * CE) * σ ^ n * Real.sqrt E) + 2 * cJ * M * (CE * E * σ ^ n))
        = ((2 * K0 + 2 * cJ * CE) * E + K0 * h + Real.sqrt (ω * CE) * (κ * Real.sqrt E)) *
            (M * σ ^ n) := by ring
      _ ≤ C * (E + h + κ * Real.sqrt E) * (M * σ ^ n) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hM0 hσn)
      _ = C * (E + h + κ * Real.sqrt E) * M * σ ^ n := by ring
  have key := abs_sub_abs_le_abs_sub
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x))
    (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x)
  linarith

private theorem harmonic_affine_approx : ∀ n ℓ : ℕ, 1 ≤ n → ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ δε : ℝ, 0 < δε ∧ ∀ (r E h : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (L : ℝ≥0), 0 < r → 0 < E → 0 ≤ h → LipschitzOnWith L f (closedBall 0 r) → (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖f x‖ ≤ h) → ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ E * r ^ n → (∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball 0 r → ∀ M : ℝ, (∀ x, ‖gradient ζ x‖ ≤ M) → ∀ j : Fin ℓ, |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, inner ℝ (gradient (fun y => f y j) x) (gradient ζ x)| ≤ δε * Real.sqrt E * M * r ^ n) → ∃ (a : EuclideanSpace ℝ (Fin ℓ)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ≤ C * Real.sqrt E ∧ ‖a‖ ≤ C * (h + r * Real.sqrt (ε * E)) ∧ ∀ e : ℝ, 0 < e → e ≤ 1 / 4 → ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (e * r), ‖f x - (a + A x)‖ ^ 2 ≤ C * (ε + e ^ (n + 4)) * E * r ^ (n + 2) := by
  intro n ℓ hn
  have : NeZero n := ⟨by omega⟩
  have hsq2 : ∀ X Y D : ℝ, Y ^ 2 ≤ D ^ 2 → (X + Y) ^ 2 ≤ 2 * (X ^ 2 + D ^ 2) := fun X Y D h =>
    add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) zero_le_two)
  have hKP : ∀ K P ε : ℝ, 0 ≤ K → 0 ≤ P → 0 ≤ ε → ε + K * P ≤ (1 + K) * (ε + P) :=
    fun K P ε hK hP hε => by
      calc ε + K * P ≤ ε + K * P + (P + K * ε) :=
            le_add_of_nonneg_right (add_nonneg hP (mul_nonneg hK hε))
        _ = (1 + K) * (ε + P) := by ring
  have hab : ∀ a b x y : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ x → 0 ≤ y → a * y + b * x ≤ (a + b) * (x + y) :=
    fun a b x y ha hb hx hy => by
      calc a * y + b * x ≤ a * y + b * x + (a * x + b * y) :=
            le_add_of_nonneg_right (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))
        _ = (a + b) * (x + y) := by ring
  have hHS : ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), ContinuousLinearMap.hilbertSchmidtInner A A ≤ n * ‖A‖ ^ 2 := fun A => by
    simp only [hilbertSchmidtInner_self_eq_sum_single]
    calc ∑ i : Fin n, ‖A (EuclideanSpace.single i 1)‖ ^ 2 ≤ ∑ _i : Fin n, ‖A‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _)
            ((A.le_opNorm _).trans (by rw [PiLp.norm_single, norm_one, mul_one])) 2)
      _ = n * ‖A‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨C₁, C₃, hC₁, hC₃, HE⟩ : ∃ C₁ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₃ ∧
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, InnerProductSpace.HarmonicOnNhd u (ball 0 1) →
      (∀ M : ℝ, 0 ≤ M → ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u x‖ₑ ≤ ENNReal.ofReal M → |u 0| ≤ C₁ * M) ∧
      (∀ M : ℝ, 0 ≤ M → ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient u x‖ₑ ≤ ENNReal.ofReal M →
        ‖gradient u 0‖ ≤ C₁ * M ∧
        ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 1/4 → |u z - u 0 - inner ℝ (gradient u 0) z| ≤ C₃ * M * ‖z‖ ^ 2) := by
    obtain ⟨φ, Ψ, Lφ, LΨ, Φ, hφc, hφ0, hφcs, hφL, hΦ, hc0, hΨL, hΨcs, hΨl, hΨ0⟩ :
        ∃ (φ Ψ : EuclideanSpace ℝ (Fin n) → ℝ) (Lφ LΨ : ℝ≥0) (Φ : ℝ), Continuous φ ∧
          (∀ y : EuclideanSpace ℝ (Fin n), 1/5 ≤ ‖y‖ → φ y = 0) ∧ HasCompactSupport φ ∧ LipschitzWith Lφ φ ∧
          (∀ y, ‖φ y‖ ≤ Φ) ∧
          (∫ y, φ y) ≠ 0 ∧ LipschitzWith LΨ Ψ ∧ HasCompactSupport Ψ ∧
          (∀ y v : EuclideanSpace ℝ (Fin n), HasLineDerivAt ℝ Ψ (φ y * inner ℝ y v) y v) ∧
          (∀ y : EuclideanSpace ℝ (Fin n), 1/5 ≤ ‖y‖ → Ψ y = 0) := by
      have hτ : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
      have hτd : ∀ s, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
        fun s => ((hτ.differentiable (by simp)) s).hasDerivAt
      have hτ'0 : ∀ s : ℝ, s < 0 → deriv Real.smoothTransition s = 0 := fun s hs => by
        rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds hs)
          (fun z hz => Real.smoothTransition.zero_of_nonpos (le_of_lt hz))).deriv_eq]
        exact deriv_const s 0
      have hq : ∀ y : EuclideanSpace ℝ (Fin n), 1/5 ≤ ‖y‖ → 1 - 32 * ‖y‖ ^ 2 < 0 := fun y hy => by nlinarith
      have hnsq : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) => 1 - 32 * ‖y‖ ^ 2) :=
        contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ))
      have hφs : ContDiff ℝ (⊤ : ℕ∞)
          (fun y : EuclideanSpace ℝ (Fin n) => -64 * deriv Real.smoothTransition (1 - 32 * ‖y‖ ^ 2)) :=
        contDiff_const.mul (((contDiff_infty_iff_deriv.1 hτ).2).comp hnsq)
      have hΨs : ContDiff ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) => Real.smoothTransition (1 - 32 * ‖y‖ ^ 2)) :=
        hτ.comp hnsq
      have hφ0 : ∀ y : EuclideanSpace ℝ (Fin n), 1/5 ≤ ‖y‖ →
          -64 * deriv Real.smoothTransition (1 - 32 * ‖y‖ ^ 2) = 0 :=
        fun y hy => by rw [hτ'0 _ (hq y hy), mul_zero]
      have hΨ0 : ∀ y : EuclideanSpace ℝ (Fin n), 1/5 ≤ ‖y‖ → Real.smoothTransition (1 - 32 * ‖y‖ ^ 2) = 0 :=
        fun y hy => Real.smoothTransition.zero_of_nonpos (hq y hy).le
      have hcs : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, (∀ y : EuclideanSpace ℝ (Fin n), 1/5 ≤ ‖y‖ → g y = 0) → HasCompactSupport g :=
        fun g hg => HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1/5)) (fun y hy =>
          hg y (by rw [mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le))
      have hφcs := hcs _ hφ0
      have hΨcs := hcs _ hΨ0
      obtain ⟨Lφ, hφL⟩ := hφs.lipschitzWith_of_hasCompactSupport hφcs (by simp)
      obtain ⟨LΨ, hΨL⟩ := hΨs.lipschitzWith_of_hasCompactSupport hΨcs (by simp)
      obtain ⟨Φ, hΦ⟩ := hφcs.exists_bound_of_continuous hφs.continuous
      refine ⟨_, _, Lφ, LΨ, Φ, hφs.continuous, hφ0, hφcs, hφL, hΦ, ?_, hΨL, hΨcs, fun y v => ?_, hΨ0⟩
      · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope Real.smoothTransition
          (deriv Real.smoothTransition) (zero_lt_one' ℝ) hτ.continuous.continuousOn
          (fun x _ => hτd x)
        simp only [Real.smoothTransition.one, Real.smoothTransition.zero, sub_zero, div_one] at hcd
        have hy1 : ‖Real.sqrt ((1 - c) / 32) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ ^ 2
            = (1 - c) / 32 := by
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith [hc.2])]
        have hpos : 0 < ∫ y : EuclideanSpace ℝ (Fin n), -(-64 * deriv Real.smoothTransition (1 - 32 * ‖y‖ ^ 2)) :=
          Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (x := Real.sqrt ((1 - c) / 32) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ))
          hφs.continuous.neg hφcs.neg
          (fun y => neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
            (Real.smoothTransition.monotone.deriv_nonneg)))
          (by
            show -(-64 * deriv Real.smoothTransition (1 - 32 * _)) ≠ 0
            rw [hy1, show (1:ℝ) - 32 * ((1 - c) / 32) = c by ring, hcd]
            norm_num)
        rw [integral_neg] at hpos
        exact (neg_pos.1 hpos).ne
      · refine HasDerivAt.congr_deriv (((hτd _).comp_hasFDerivAt y
          (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (32:ℝ)).const_sub 1)).hasLineDerivAt
            v) ?_
        simp only [smul_apply, neg_apply,
          innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
    have hc0' : 0 < |∫ y, φ y| := abs_pos.2 hc0
    have hΦ0 : 0 ≤ Φ := (norm_nonneg _).trans (hΦ 0)
    refine ⟨|∫ y, φ y|⁻¹ * Φ, |∫ y, φ y|⁻¹ * Lφ, mul_nonneg (inv_nonneg.2 hc0'.le) hΦ0,
      mul_nonneg (inv_nonneg.2 hc0'.le) Lφ.2, fun u hu => ?_⟩
    have hC2 : ContDiffOn ℝ 2 u (ball 0 1) := hu.contDiffOn
    have hdiff : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, HasFDerivAt u (fderiv ℝ u z) z := fun z hz =>
      ((hC2.differentiableOn (by norm_num)) z hz).differentiableAt (isOpen_ball.mem_nhds hz)
        |>.hasFDerivAt
    have hD1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball 0 1) :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).1 hC2).2.2
    have hD1c : ContinuousOn (fderiv ℝ u) (ball 0 1) := hD1.continuousOn
    have hD2 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) z :=
      fun z hz => ((hD1.differentiableOn one_ne_zero) z hz).differentiableAt
        (isOpen_ball.mem_nhds hz) |>.hasFDerivAt
    set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
    have hlap : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∑ i, fderiv ℝ (fderiv ℝ u) z (b i) (b i) = 0 := by
      intro z hz
      have h0 : Laplacian.laplacian u z = 0 := (hu z hz).2.eq_of_nhds
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b] at h0
      simpa only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] using h0
    obtain ⟨M1, hM1⟩ : ∃ M1, ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9/10), ‖fderiv ℝ u z‖ ≤ M1 :=
      (isCompact_closedBall 0 (9/10)).exists_bound_of_continuousOn
        (hD1c.mono (closedBall_subset_ball (by norm_num)))
    have hM1' : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0 (mem_closedBall_self (by norm_num)))
    have huc : ContinuousOn u (ball 0 1) := hC2.continuousOn
    set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) (1/5) with hB
    have : IsFiniteMeasure (volume.restrict B) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    have hφB : ∀ y ∉ B, φ y = 0 := fun y hy =>
      hφ0 y (by rw [hB, mem_closedBall, dist_zero_right, not_le] at hy; exact hy.le)
    have h910 : closedBall (0 : EuclideanSpace ℝ (Fin n)) (9/10) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
    have hgeo : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 1/2 → ∀ s : ℝ, |s| ≤ 2 → ∀ y ∈ B,
        x + s • y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (9/10) := by
      intro x hx s hs y hy
      rw [hB, mem_closedBall, dist_zero_right] at hy
      rw [mem_closedBall, dist_zero_right]
      calc ‖x + s • y‖ ≤ ‖x‖ + |s| * ‖y‖ := by
            rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
        _ ≤ 1/2 + 2 * (1/5) := add_le_add hx.le (mul_le_mul hs hy (norm_nonneg _) zero_le_two)
        _ = 9/10 := by norm_num
    have hpath1 : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 1/2 → MapsTo (fun y : EuclideanSpace ℝ (Fin n) => x + y) B (ball 0 1) :=
      fun x hx y hy => h910 (by have h := hgeo x hx 1 (by norm_num) y hy; rwa [one_smul] at h)
    have hsr : ∀ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (w : EuclideanSpace ℝ (Fin n)), L w = ∑ i, inner ℝ (b i) w * L (b i) := by
      intro L w
      conv_lhs => rw [← b.sum_repr' w]
      simp only [map_sum, map_smul, smul_eq_mul]
    have hpc1 : ∀ x' : EuclideanSpace ℝ (Fin n), Continuous (fun y : EuclideanSpace ℝ (Fin n) => x' + y) := fun x' =>
      continuous_const.add continuous_id
    have hMVP : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 1/2 → ∫ y, φ y * u (x + y) = (∫ y, φ y) * u x := by
      intro x hx
      have hpath : ∀ s : ℝ, |s| ≤ 2 → MapsTo (fun y : EuclideanSpace ℝ (Fin n) => x + s • y) B (ball 0 1) :=
        fun s hs y hy => h910 (hgeo x hx s hs y hy)
      have hpc : ∀ s : ℝ, ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) => x + s • y) := fun s =>
        contDiff_const.add (contDiff_id.const_smul s)
      have hcF : ∀ s : ℝ, |s| ≤ 2 → ContinuousOn (fun y => φ y * u (x + s • y)) B := fun s hs =>
        hφc.continuousOn.mul (huc.comp (hpc s).continuous.continuousOn (hpath s hs))
      have hcF' : ∀ s : ℝ, |s| ≤ 2 → ContinuousOn (fun y => φ y * fderiv ℝ u (x + s • y) y) B :=
        fun s hs => hφc.continuousOn.mul ((hD1c.comp (hpc s).continuous.continuousOn
          (hpath s hs)).clm_apply continuousOn_id)
      have hzero : ∀ t : ℝ, |t| ≤ 2 → ∫ y in B, φ y * fderiv ℝ u (x + t • y) y = 0 := by
        intro t ht
        have hin : ∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 1/4 → x + t • y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := fun y hy => by
          rw [mem_ball, dist_zero_right]
          calc ‖x + t • y‖ ≤ ‖x‖ + |t| * ‖y‖ := by
                rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
            _ ≤ ‖x‖ + 2 * (1/4) := add_le_add le_rfl (mul_le_mul ht hy (norm_nonneg _) zero_le_two)
            _ < 1 := by linarith
        have hext : ∀ i : Fin n, ∃ (K : ℝ≥0) (W : EuclideanSpace ℝ (Fin n) → ℝ), LipschitzWith K W ∧
            EqOn (fun y => fderiv ℝ u (x + t • y) (b i)) W (closedBall 0 (1/4)) := by
          intro i
          have h2 : ContDiffOn ℝ 1 (fun y => fderiv ℝ u (x + t • y) (b i)) (closedBall 0 (1/4)) :=
            (hD1.comp (hpc t).contDiffOn (fun y hy => hin y (mem_closedBall_zero_iff.1 hy))).clm_apply
              contDiffOn_const
          obtain ⟨K, hK⟩ := h2.exists_lipschitzOnWith (by norm_num) (convex_closedBall _ _)
            (isCompact_closedBall _ _)
          obtain ⟨W, hW, hEq⟩ := hK.extend_real
          exact ⟨_, W, hW, hEq⟩
        choose K W hWL hWeq using hext
        have hibp : ∀ i, ∫ y, lineDeriv ℝ (W i) y (b i) * Ψ y =
            ∫ y, lineDeriv ℝ Ψ y (-(b i)) * W i y :=
          fun i => (hWL i).integral_lineDeriv_mul_eq hΨL hΨcs (b i)
        have hL : ∀ y, ∑ i, lineDeriv ℝ (W i) y (b i) * Ψ y = 0 := by
          intro y
          by_cases hy : ‖y‖ < 1/4
          · have hz := hin y hy.le
            have hnhd : closedBall (0 : EuclideanSpace ℝ (Fin n)) (1/4) ∈ 𝓝 y :=
              closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hy)
            have hline : ∀ i, lineDeriv ℝ (W i) y (b i) =
                t * fderiv ℝ (fderiv ℝ u) (x + t • y) (b i) (b i) := by
              intro i
              have hc := ((hD2 _ hz).comp y (((hasFDerivAt_id y).const_smul t).const_add x)).clm_apply
                (hasFDerivAt_const (b i) y)
              rw [((hc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhd
                (fun z hz => (hWeq i hz).symm))).hasLineDerivAt (b i)).lineDeriv]
              simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
                ContinuousLinearMap.comp_apply, smul_apply,
                ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
            simp only [hline]
            rw [← Finset.sum_mul, ← Finset.mul_sum, hlap _ hz, mul_zero, zero_mul]
          · simp only [hΨ0 y (le_trans (by norm_num) (not_lt.1 hy)), mul_zero, Finset.sum_const_zero]
        have hR : ∀ y, ∑ i, lineDeriv ℝ Ψ y (-(b i)) * W i y = -(φ y * fderiv ℝ u (x + t • y) y) := by
          intro y
          have hl : ∀ i, lineDeriv ℝ Ψ y (-(b i)) = -(φ y * inner ℝ y (b i)) := fun i => by
            rw [(hΨl y _).lineDeriv, inner_neg_right, mul_neg]
          simp only [hl]
          by_cases hy : ‖y‖ ≤ 1/4
          · have hWy : ∀ i, W i y = fderiv ℝ u (x + t • y) (b i) := fun i =>
              (hWeq i (mem_closedBall_zero_iff.2 hy)).symm
            simp only [hWy]
            rw [hsr (fderiv ℝ u (x + t • y)) y, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [real_inner_comm]
            ring
          · simp only [hφ0 y (le_trans (by norm_num) (not_le.1 hy).le), zero_mul, neg_zero,
              Finset.sum_const_zero]
        have hΨi : Integrable Ψ := hΨL.continuous.integrable_of_hasCompactSupport hΨcs
        have hLi : ∀ i, Integrable (fun y => lineDeriv ℝ (W i) y (b i) * Ψ y) :=
          fun i => hΨi.mul_of_top_right ((hWL i).memLp_lineDeriv (b i))
        have hRi : ∀ i, Integrable (fun y => lineDeriv ℝ Ψ y (-(b i)) * W i y) := by
          intro i
          have hfun : (fun y => lineDeriv ℝ Ψ y (-(b i)) * W i y) =
              fun y => φ y * (inner ℝ y (-(b i)) * W i y) := by
            funext y; rw [(hΨl y _).lineDeriv, mul_assoc]
          rw [hfun]
          exact (hφc.mul ((continuous_id.inner continuous_const).mul (hWL i).continuous)
            ).integrable_of_hasCompactSupport hφcs.mul_right
        have h1 : ∫ y, ∑ i, lineDeriv ℝ (W i) y (b i) * Ψ y =
            ∫ y, ∑ i, lineDeriv ℝ Ψ y (-(b i)) * W i y := by
          rw [integral_finsetSum _ (fun i _ => hLi i), integral_finsetSum _ (fun i _ => hRi i)]
          exact Finset.sum_congr rfl (fun i _ => hibp i)
        simp only [hL, hR, integral_zero, integral_neg] at h1
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hφB y hy, zero_mul])]
        exact neg_eq_zero.1 h1.symm
      have hIoo : ∀ s ∈ Ioo (-2:ℝ) 2, |s| ≤ 2 := fun s hs => abs_le.2 ⟨hs.1.le, hs.2.le⟩
      have hderiv : ∀ t ∈ Ioo (-2:ℝ) 2, HasDerivAt (fun t => ∫ y in B, φ y * u (x + t • y))
          (∫ y in B, φ y * fderiv ℝ u (x + t • y) y) t := by
        intro t ht
        refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds ht.1 ht.2)
          (F := fun t y => φ y * u (x + t • y)) (F' := fun t y => φ y * fderiv ℝ u (x + t • y) y)
          (bound := fun _ => Φ * (M1 * (1/5))) ?_
          ((hcF t (hIoo t ht)).integrableOn_compact (isCompact_closedBall _ _))
          ((hcF' t (hIoo t ht)).aestronglyMeasurable measurableSet_closedBall) ?_
          (integrable_const _) ?_).2
        · filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          exact (hcF s (hIoo s hs)).aestronglyMeasurable measurableSet_closedBall
        · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy s hs
          rw [norm_mul]
          exact mul_le_mul (hΦ y) ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (hM1 _ (hgeo x hx s (hIoo s hs) y hy)) (mem_closedBall_zero_iff.1 hy)
              (norm_nonneg _) hM1')) (norm_nonneg _) hΦ0
        · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy s hs
          exact ((hdiff _ (hpath s (hIoo s hs) hy)).comp_hasDerivAt s
            ((((hasDerivAt_id s).smul_const y).const_add x).congr_deriv (one_smul ℝ y))).const_mul
              (φ y)
      obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (fun t => ∫ y in B, φ y * u (x + t • y))
        (fun t => ∫ y in B, φ y * fderiv ℝ u (x + t • y) y) (zero_lt_one' ℝ)
        (fun t ht => (hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht => hderiv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hcd
      rw [hzero c (abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩), integral_mul_const,
        setIntegral_eq_integral_of_forall_compl_eq_zero hφB,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hφB y hy, zero_mul])] at hcd
      exact sub_eq_zero.1 hcd.symm
    have hdMVP : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ < 1/2 →
        (∫ y, φ y) • fderiv ℝ u x = ∫ y, φ y • fderiv ℝ u (x + y) := by
      intro x hx
      have hδ : 0 < 1/2 - ‖x‖ := by linarith
      have hsm : ∀ x' ∈ ball x (1/2 - ‖x‖), ‖x'‖ < 1/2 := fun x' hx' => by
        rw [mem_ball, dist_eq_norm] at hx'
        linarith [norm_sub_norm_le x' x]
      have hcF : ∀ x' : EuclideanSpace ℝ (Fin n), ‖x'‖ < 1/2 → ContinuousOn (fun y => φ y * u (x' + y)) B :=
        fun x' hx' => hφc.continuousOn.mul (huc.comp (hpc1 x').continuousOn (hpath1 x' hx'))
      have hP : HasFDerivAt (fun x' => ∫ y in B, φ y * u (x' + y))
          (∫ y in B, φ y • fderiv ℝ u (x + y)) x := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => Φ * M1)
          (F := fun x' y => φ y * u (x' + y)) (F' := fun x' y => φ y • fderiv ℝ u (x' + y))
          (ball_mem_nhds x hδ) ?_ ((hcF x hx).integrableOn_compact (isCompact_closedBall _ _)) ?_ ?_
          (integrable_const _) ?_
        · filter_upwards [ball_mem_nhds x hδ] with x' hx'
          exact (hcF x' (hsm x' hx')).aestronglyMeasurable measurableSet_closedBall
        · exact (hφc.continuousOn.smul (hD1c.comp (hpc1 x).continuousOn
            (hpath1 x hx))).aestronglyMeasurable measurableSet_closedBall
        · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy x' hx'
          rw [norm_smul]
          exact mul_le_mul (hΦ y) (hM1 _ (by
            have h := hgeo x' (hsm x' hx') 1 (by norm_num) y hy; rwa [one_smul] at h))
            (norm_nonneg _) hΦ0
        · filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy x' hx'
          have h := ((hdiff _ (hpath1 x' (hsm x' hx') hy)).comp x'
            ((hasFDerivAt_id x').add_const y)).const_mul (φ y)
          rwa [ContinuousLinearMap.comp_id] at h
      have heq : (fun x' => ∫ y in B, φ y * u (x' + y)) =ᶠ[𝓝 x] fun x' => (∫ y, φ y) * u x' := by
        filter_upwards [ball_mem_nhds x hδ] with x' hx'
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [hφB y hy, zero_mul])]
        exact hMVP x' (hsm x' hx')
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
        (f := fun y => φ y • fderiv ℝ u (x + y)) (fun y hy => by rw [hφB y hy, zero_smul])]
      exact ((hdiff x (mem_ball_zero_iff.2 (by linarith))).const_mul (∫ y, φ y)).unique
        (hP.congr_of_eventuallyEq heq.symm)
    have hgen : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (K : ℝ),
        0 ≤ K → (∀ y, ‖ψ y‖ ≤ K) → (∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ψ y = 0) →
        ∀ (G : EuclideanSpace ℝ (Fin n) → X) (M : ℝ), 0 ≤ M → ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖G x‖ₑ ≤ ENNReal.ofReal M →
        ‖∫ y, ψ y • G y‖ ≤ K * M := by
      intro X _ _ ψ K hK hψ hψ0 G M hM hGM
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : EuclideanSpace ℝ (Fin n)) 1)
        (fun y hy => by rw [hψ0 y hy, zero_smul])]
      refine (norm_integral_le_lintegral_norm _).trans
        (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK hM) ?_)
      calc ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal ‖ψ y • G y‖
          ≤ ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal K * ‖G y‖ₑ := by
            refine lintegral_mono (fun y => ?_)
            rw [norm_smul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm (G y)]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hψ y)) _
        _ = ENNReal.ofReal K * ∫⁻ y in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖G y‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal K * ENNReal.ofReal M := mul_le_mul_right hGM _
        _ = ENNReal.ofReal (K * M) := (ENNReal.ofReal_mul hK).symm
    have hφ1 : ∀ y ∉ ball (0 : EuclideanSpace ℝ (Fin n)) 1, φ y = 0 := fun y hy =>
      hφ0 y (le_trans (by norm_num) (not_lt.1 (mt mem_ball_zero_iff.2 hy)))
    have h00 : ‖(0 : EuclideanSpace ℝ (Fin n))‖ < 1/2 := by rw [norm_zero]; norm_num
    refine ⟨fun M hM huM => ?_, fun M hM huM => ?_⟩
    · have h1 := hMVP 0 h00
      have h2 := hgen φ Φ hΦ0 hΦ hφ1 u M hM huM
      simp only [zero_add, smul_eq_mul] at h1 h2
      rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs] at h2
      rw [mul_assoc, le_inv_mul_iff₀ hc0']
      exact h2
    · have hgn : ∀ x, ‖gradient u x‖ₑ = ‖fderiv ℝ u x‖ₑ := fun x => by
        rw [← ofReal_norm, ← ofReal_norm]
        exact congrArg ENNReal.ofReal ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _)
      simp only [hgn] at huM
      have hDu0 : ‖fderiv ℝ u 0‖ ≤ |∫ y, φ y|⁻¹ * Φ * M := by
        have h1 := hdMVP 0 h00
        have h2 := hgen φ Φ hΦ0 hΦ hφ1 (fderiv ℝ u) M hM huM
        simp only [zero_add] at h1
        rw [← h1, norm_smul, Real.norm_eq_abs] at h2
        rw [mul_assoc, le_inv_mul_iff₀ hc0']
        exact h2
      have hint : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1/2 → Integrable (fun w => φ (w - z) • fderiv ℝ u w) := by
        intro z hz
        have hc : ContinuousOn (fun y => φ y • fderiv ℝ u (z + y)) B :=
          hφc.continuousOn.smul (hD1c.comp (hpc1 z).continuousOn (hpath1 z hz))
        have h := (hc.integrableOn_compact (μ := volume) (isCompact_closedBall _ _)).integrable_of_forall_notMem_eq_zero
            (fun y hy => by rw [hφB y hy, zero_smul])
        simpa only [add_sub_cancel] using h.comp_sub_right z
      have hshift : ∀ z : EuclideanSpace ℝ (Fin n), ∫ y, φ y • fderiv ℝ u (z + y) = ∫ w, φ (w - z) • fderiv ℝ u w := by
        intro z
        have h := integral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
          (fun w => φ (w - z) • fderiv ℝ u w) z
        simp only [add_sub_cancel_left] at h
        exact h
      have hLipD : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 1/4 →
          ‖fderiv ℝ u z - fderiv ℝ u 0‖ ≤ |∫ y, φ y|⁻¹ * Lφ * M * ‖z‖ := by
        intro z hz
        have hz2 : ‖z‖ < 1/2 := by linarith
        have h1 := hdMVP z hz2
        have h0 := hdMVP 0 h00
        rw [hshift] at h1 h0
        have hdiffeq : (∫ y, φ y) • (fderiv ℝ u z - fderiv ℝ u 0) =
            ∫ w, (φ (w - z) - φ (w - 0)) • fderiv ℝ u w := by
          rw [smul_sub, h1, h0, ← integral_sub (hint z hz2) (hint 0 h00)]
          simp only [sub_smul]
        have hb := hgen (fun w => φ (w - z) - φ (w - 0)) (Lφ * ‖z‖)
          (mul_nonneg Lφ.2 (norm_nonneg _))
          (fun w => by
            have h := hφL.dist_le_mul (w - z) (w - 0)
            rwa [dist_eq_norm, dist_sub_left, dist_zero_right] at h)
          (fun w hw => by
            have hw1 : 1 ≤ ‖w‖ := not_lt.1 (mt mem_ball_zero_iff.2 hw)
            rw [hφ0 (w - z) (by linarith [norm_sub_norm_le w z]), sub_zero,
              hφ0 w (by linarith), sub_self])
          (fderiv ℝ u) M hM huM
        rw [← hdiffeq, norm_smul, Real.norm_eq_abs] at hb
        rw [show |∫ y, φ y|⁻¹ * Lφ * M * ‖z‖ = |∫ y, φ y|⁻¹ * (Lφ * ‖z‖ * M) by ring,
          le_inv_mul_iff₀ hc0']
        exact hb
      refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _ ▸ hDu0, fun z hz => ?_⟩
      rw [show inner ℝ (gradient u 0) z = fderiv ℝ u 0 z from
        InnerProductSpace.toDual_symm_apply]
      have hK0 : 0 ≤ |∫ y, φ y|⁻¹ * Lφ * M := mul_nonneg (mul_nonneg (inv_nonneg.2 hc0'.le) Lφ.2) hM
      have hs : closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖z‖ ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
      have hmvt := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun y => u y - fderiv ℝ u 0 y) (f' := fun y => fderiv ℝ u y - fderiv ℝ u 0)
        (C := |∫ y, φ y|⁻¹ * Lφ * M * ‖z‖)
        (fun y hy => ((hdiff y (hs hy)).sub (fderiv ℝ u 0).hasFDerivAt).hasFDerivWithinAt)
        (fun y hy => (hLipD y ((mem_closedBall_zero_iff.1 hy).trans hz)).trans
          (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) hK0))
        (mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.2 le_rfl)
      simp only [map_zero, sub_zero, Real.norm_eq_abs] at hmvt
      rw [sub_right_comm, sq, ← mul_assoc]
      exact hmvt
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hVdef ▸ ENNReal.toReal_nonneg
  have CS : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞, AEMeasurable g (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) →
      ∀ S : ℝ, 0 ≤ S → ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g x ^ 2 ≤ ENNReal.ofReal S →
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g x ≤ ENNReal.ofReal (Real.sqrt V * Real.sqrt S) := by
    intro g hg S hS hgS
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
      Real.HolderConjugate.two_two hg aemeasurable_const (f := g) (g := fun _ => (1 : ℝ≥0∞))
    simp only [Pi.mul_apply, mul_one, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.rpow_two, one_pow, one_mul] at h
    refine h.trans ?_
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm (ENNReal.ofReal _)]
    gcongr
    · calc (∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, g x ^ 2) ^ (1 / (2 : ℝ))
          ≤ (ENNReal.ofReal S) ^ (1 / (2 : ℝ)) := by gcongr
        _ = ENNReal.ofReal (Real.sqrt S) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hS (by norm_num), Real.sqrt_eq_rpow]
    · rw [hVdef, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
        (by norm_num), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  obtain ⟨C, hCpos, hC1, hC2, hC3⟩ : ∃ C : ℝ, 0 < C ∧
      Real.sqrt n * (ℓ * (C₁ * Real.sqrt V)) ≤ C ∧ Real.sqrt ℓ * C₁ * (Real.sqrt V + V) ≤ C ∧
      2 * ℓ * (1 + C₃ ^ 2 * V ^ 2) ≤ C := by
    have h1 : 0 ≤ Real.sqrt n * (ℓ * (C₁ * Real.sqrt V)) := mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC₁ (Real.sqrt_nonneg _)))
    have h2 : 0 ≤ Real.sqrt ℓ * C₁ * (Real.sqrt V + V) :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₁) (add_nonneg (Real.sqrt_nonneg _) hV0)
    have h3 : 0 ≤ 2 * (ℓ : ℝ) * (1 + C₃ ^ 2 * V ^ 2) :=
      mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact ⟨1 + Real.sqrt n * (ℓ * (C₁ * Real.sqrt V)) + Real.sqrt ℓ * C₁ * (Real.sqrt V + V) +
        2 * ℓ * (1 + C₃ ^ 2 * V ^ 2),
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos h1) h2) h3,
      ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right h2)).trans
        (le_add_of_nonneg_right h3),
      (le_add_of_nonneg_left (add_nonneg zero_le_one h1)).trans (le_add_of_nonneg_right h3),
      le_add_of_nonneg_left (add_nonneg (add_nonneg zero_le_one h1) h2)⟩
  refine ⟨C, hCpos, ?_⟩
  intro ε hε _hε1
  obtain ⟨δ, hδ, hHA⟩ :=
    Elliptic.Euclidean.exists_harmonic_close_of_almost_weakly_harmonic (d := n) hε
  refine ⟨δ, hδ, ?_⟩
  intro r E h f L hr hE hh hLip hbound henergy halmost
  have hcomp : ∀ j : Fin ℓ, ∃ u : EuclideanSpace ℝ (Fin n) → ℝ, InnerProductSpace.HarmonicOnNhd u (ball 0 1) ∧
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient u x‖ₑ ^ 2 ≤ 1 ∧
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u x - (r * Real.sqrt E)⁻¹ * f (r • x) j‖ₑ ^ 2 ≤
        ENNReal.ofReal ε := by
    have hsE : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (r * Real.sqrt E)⁻¹ := ⟨_, rfl⟩
    have hcpos : 0 < c := hc ▸ inv_pos.2 (mul_pos hr hsE)
    have hcr : c * r = (Real.sqrt E)⁻¹ := by
      rw [hc, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
    have hsB : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, r • z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := fun z hz => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
    have hsB' : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, r • z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r := fun z hz => by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)
    have hgmeas : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, Measurable (gradient g) := fun g =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp (measurable_fderiv ℝ g)
    have hng : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)), ‖gradient g z‖ = ‖fderiv ℝ g z‖ := fun g z =>
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map _
    have hig : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) (z w : EuclideanSpace ℝ (Fin n)), inner ℝ (gradient g z) w = fderiv ℝ g z w :=
      fun g z w => InnerProductSpace.toDual_symm_apply
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hHSint : IntegrableOn (fun x => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) (ball (0 : EuclideanSpace ℝ (Fin n)) r) := by
      have hcont : Continuous (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => ContinuousLinearMap.hilbertSchmidtInner A A) :=
        ContinuousLinearMap.continuous_hilbertSchmidtInner.comp (continuous_id.prodMk continuous_id)
      refine Integrable.of_bound (hcont.measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable
        (n * L ^ 2) ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall
          (fun x hx => ?_)))
      rw [Real.norm_eq_abs, abs_of_nonneg (hilbertSchmidtInner_self_nonneg _)]
      exact (hHS _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_fderiv_le_of_lipschitzOn ℝ (closedBall_mem_nhds_of_mem hx) hLip) 2) (Nat.cast_nonneg _))
    have hfdiff : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)), DifferentiableAt ℝ f x := by
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ := volume)] with x hx hxB
      exact (hx (ball_subset_closedBall hxB)).differentiableAt (closedBall_mem_nhds_of_mem hxB)
    intro j
    obtain ⟨fj, hfj⟩ : ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, g = fun y => f y j := ⟨_, rfl⟩
    have hcoord : ∀ v : EuclideanSpace ℝ (Fin ℓ), |v j| ≤ ‖v‖ := fun v => by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    have hK0 : 0 ≤ c * L * r := mul_nonneg (mul_nonneg hcpos.le L.2) hr.le
    have hFL : LipschitzOnWith ⟨c * L * r, hK0⟩ (fun z : EuclideanSpace ℝ (Fin n) => c * fj (r • z)) (closedBall 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
      have h1 := hLip.dist_le_mul _ (hsB x hx) _ (hsB y hy)
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm] at h1
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hcpos, hfj]
      change c * |f (r • x) j - f (r • y) j| ≤ c * L * r * dist x y
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hcoord (f (r • x) - f (r • y))).trans h1) hcpos.le
    obtain ⟨Ft, hFtL, hFtEq⟩ := hFL.extend_real
    have hFtE : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, Ft z = c * fj (r • z) := fun z hz => (hFtEq hz).symm
    have hFtc : Continuous Ft := hFtL.continuous
    have hgFt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, gradient Ft z = (Real.sqrt E)⁻¹ • gradient fj (r • z) := by
      intro z hz
      have heq : Ft =ᶠ[𝓝 z] fun z => c * fj (r • z) :=
        Filter.eventuallyEq_of_mem (closedBall_mem_nhds_of_mem hz) hFtE
      have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) => c * fj (r • z)) z = (c * r) • fderiv ℝ fj (r • z) := by
        rw [show (fun z : EuclideanSpace ℝ (Fin n) => c * fj (r • z)) = c • fun z => fj (r • z) from rfl,
          fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]
      rw [gradient, gradient, heq.fderiv_eq, h1, hcr, map_smul]
    have hFtb : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖Ft z‖ ≤ c * h := fun z hz => by
      rw [hFtE z (ball_subset_closedBall hz), hfj, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hcpos]
      exact mul_le_mul_of_nonneg_left ((hcoord _).trans (hbound _ (hsB' z hz))) hcpos.le
    have hgFtb : ∀ z, ‖gradient Ft z‖ ≤ c * L * r := fun z =>
      (hng Ft z).trans_le (norm_fderiv_le_of_lipschitz ℝ hFtL)
    obtain ⟨hw, hwg, -⟩ := Analysis.Sobolev.Euclidean.exists_memW1pWitness_fderiv_of_lipschitz
      (Ω := ball (0 : EuclideanSpace ℝ (Fin n)) 1) hFtL
      (MemLp.of_bound hFtc.aestronglyMeasurable (c * h)
        ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall hFtb)))
      (MemLp.of_bound (measurable_fderiv ℝ Ft).aestronglyMeasurable (c * L * r)
        (Filter.Eventually.of_forall fun z => norm_fderiv_le_of_lipschitz ℝ hFtL))
    have hwG : hw.weakGrad = gradient Ft := by
      funext x
      ext i
      have hgi : (gradient Ft x) i = fderiv ℝ Ft x (EuclideanSpace.single i 1) := by
        rw [← hig Ft x, EuclideanSpace.inner_single_right]
        simp
      rw [hwg x i, hgi]
    have hpt : ∀ᵐ x ∂(volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) r)),
        ‖gradient fj x‖ ^ 2 ≤ ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) := by
      filter_upwards [hfdiff] with x hdx
      have hh : HasFDerivAt (fun y => f y j) ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).comp
          (fderiv ℝ f x)) x := (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).hasFDerivAt.comp x hdx.hasFDerivAt
      have hfd : ∀ v, fderiv ℝ fj x v = (fderiv ℝ f x v) j := fun v => by
        rw [hfj, hh.fderiv]
        rfl
      rw [EuclideanSpace.norm_sq_eq, hilbertSchmidtInner_self_eq_sum_single]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have h1 : (gradient fj x) i = fderiv ℝ fj x (EuclideanSpace.single i 1) := by
        rw [← hig, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
      rw [Real.norm_eq_abs, sq_abs, h1, hfd, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcoord _) 2
    have henergyF : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient Ft x‖ₑ ^ 2 ≤ 1 := by
      have hint1 : Integrable (fun x => ‖gradient Ft x‖ ^ 2) (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
        Integrable.of_bound ((hgmeas Ft).norm.pow_const 2).aestronglyMeasurable ((c * L * r) ^ 2)
          (Filter.Eventually.of_forall (fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hgFtb x) 2))
      have heq : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient Ft x‖ₑ ^ 2 =
          ENNReal.ofReal (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient Ft x‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint1
          (Filter.Eventually.of_forall (fun x => sq_nonneg _))]
        refine lintegral_congr (fun x => ?_)
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖gradient Ft x‖ ^ 2 = E⁻¹ * ‖gradient fj (r • x)‖ ^ 2 :=
        fun x hx => by
          rw [hgFt x hx, norm_smul, mul_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hsE, inv_pow,
            Real.sq_sqrt hE.le]
      rw [setIntegral_congr_fun measurableSet_ball h1, integral_const_mul,
        Measure.setIntegral_comp_smul_of_pos volume (fun x => ‖gradient fj x‖ ^ 2) _ hr,
        smul_unitBall_of_pos hr, finrank_euclideanSpace_fin, smul_eq_mul]
      have h3 := (integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => sq_nonneg _))
        hHSint hpt).trans henergy
      have hrn : 0 < r ^ n := pow_pos hr n
      calc E⁻¹ * ((r ^ n)⁻¹ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖gradient fj x‖ ^ 2)
          ≤ E⁻¹ * ((r ^ n)⁻¹ * (E * r ^ n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hrn.le))
              (inv_nonneg.2 hE.le)
        _ = 1 := by rw [mul_comm E, ← mul_assoc (r ^ n)⁻¹, inv_mul_cancel₀ hrn.ne', one_mul,
            inv_mul_cancel₀ hE.ne']
    have halmostF : ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ ball 0 1 → ∀ M : ℝ, (∀ x, ‖gradient ζ x‖ ≤ M) →
        |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, inner ℝ (gradient Ft x) (gradient ζ x)| ≤ δ * M := by
      intro ζ hζ hζcs hζsupp M hM
      have hζ0s : ContDiff ℝ (⊤ : ℕ∞) (fun x => ζ (r⁻¹ • x)) := hζ.comp (contDiff_const_smul _)
      have hζ0cs : HasCompactSupport (fun x => ζ (r⁻¹ • x)) := hζcs.comp_smul (inv_ne_zero hr.ne')
      have hζ0supp : tsupport (fun x => ζ (r⁻¹ • x)) ⊆ ball 0 r := by
        rw [show (fun x => ζ (r⁻¹ • x)) = ζ ∘ (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
          from rfl, tsupport_comp_eq_preimage]
        intro x hx
        have hx' := mem_ball_zero_iff.1 (hζsupp hx)
        rw [Homeomorph.smulOfNeZero_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
          inv_mul_lt_iff₀ hr, mul_one] at hx'
        exact mem_ball_zero_iff.2 hx'
      have hgζ0 : ∀ x, gradient (fun x => ζ (r⁻¹ • x)) x = r⁻¹ • gradient ζ (r⁻¹ • x) := fun x => by
        rw [gradient, gradient, fderiv_comp_smul, map_smul]
      have hM0 : ∀ x, ‖gradient (fun x => ζ (r⁻¹ • x)) x‖ ≤ r⁻¹ * M := fun x => by
        rw [hgζ0, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
        exact mul_le_mul_of_nonneg_left (hM _) (inv_nonneg.2 hr.le)
      have hA := halmost _ hζ0s hζ0cs hζ0supp (r⁻¹ * M) hM0 j
      rw [← hfj] at hA
      have h1 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, inner ℝ (gradient Ft z) (gradient ζ z) =
          ((Real.sqrt E)⁻¹ * r) * inner ℝ (gradient fj (r • z))
            (gradient (fun x => ζ (r⁻¹ • x)) (r • z)) := fun z hz => by
        rw [hgFt z hz, hgζ0, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, real_inner_smul_left,
          real_inner_smul_right, mul_assoc, ← mul_assoc r, mul_inv_cancel₀ hr.ne', one_mul]
      have hrel : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, inner ℝ (gradient Ft x) (gradient ζ x) =
          (r ^ n)⁻¹ * ((Real.sqrt E)⁻¹ * r) *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, inner ℝ (gradient fj x) (gradient (fun x => ζ (r⁻¹ • x)) x) := by
        rw [setIntegral_congr_fun measurableSet_ball h1, integral_const_mul,
          Measure.setIntegral_comp_smul_of_pos volume
            (fun x => inner ℝ (gradient fj x) (gradient (fun x => ζ (r⁻¹ • x)) x)) _ hr,
          smul_unitBall_of_pos hr, finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
          mul_comm ((Real.sqrt E)⁻¹ * r)]
      have hk0 : 0 ≤ (r ^ n)⁻¹ * ((Real.sqrt E)⁻¹ * r) :=
        mul_nonneg (inv_nonneg.2 (pow_nonneg hr.le n)) (mul_nonneg (inv_nonneg.2 hsE.le) hr.le)
      rw [hrel, abs_mul, abs_of_nonneg hk0]
      calc (r ^ n)⁻¹ * ((Real.sqrt E)⁻¹ * r) *
            |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, inner ℝ (gradient fj x) (gradient (fun x => ζ (r⁻¹ • x)) x)|
          ≤ (r ^ n)⁻¹ * ((Real.sqrt E)⁻¹ * r) * (δ * Real.sqrt E * (r⁻¹ * M) * r ^ n) :=
            mul_le_mul_of_nonneg_left hA hk0
        _ = δ * M := by
            field_simp
    obtain ⟨u, hu1, hu2, hu3⟩ := hHA Ft hw (by rw [hwG]; exact henergyF) (by rw [hwG]; exact halmostF)
    refine ⟨u, hu1, hu2, le_of_eq_of_le (setLIntegral_congr_fun measurableSet_ball (fun x hx => ?_)) hu3⟩
    rw [hFtE x (ball_subset_closedBall hx), hfj, ← hc]
  choose u hu_harm hu_en hu_cl using hcomp
  have hsE : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (r * Real.sqrt E)⁻¹ := ⟨_, rfl⟩
  have hcpos : 0 < c := hc ▸ inv_pos.2 (mul_pos hr hsE)
  have hrc : r * Real.sqrt E * c = 1 := by rw [hc]; exact mul_inv_cancel₀ (mul_pos hr hsE).ne'
  simp only [← hc] at hu_cl
  have hsV : 0 ≤ Real.sqrt V := Real.sqrt_nonneg _
  have hfc : ∀ k : Fin ℓ, ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) => c * f (r • z) k) (ball 0 1) := fun k =>
    continuousOn_const.mul ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin ℓ) →L[ℝ] ℝ).continuous.comp_continuousOn
      (hLip.continuousOn.comp (continuous_const_smul r).continuousOn (fun z hz => by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        exact mul_le_of_le_one_right hr.le (mem_ball_zero_iff.1 hz).le)))
  have hdm : ∀ k : Fin ℓ, AEStronglyMeasurable (fun z => u k z - c * f (r • z) k)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) := fun k =>
    ((hu_harm k).continuousOn.sub (hfc k)).aestronglyMeasurable measurableSet_ball
  have hest : ∀ k : Fin ℓ, ‖gradient (u k) 0‖ ≤ C₁ * Real.sqrt V ∧
      (∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 1/4 →
        |u k z - u k 0 - inner ℝ (gradient (u k) 0) z| ≤ C₃ * Real.sqrt V * ‖z‖ ^ 2) ∧
      |u k 0| ≤ C₁ * (Real.sqrt V * Real.sqrt ε + V * (c * h)) := by
    intro k
    have hg := CS (fun x => ‖gradient (u k) x‖ₑ)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ (u k))).enorm.aemeasurable 1 zero_le_one
        (by rw [ENNReal.ofReal_one]; exact hu_en k)
    rw [Real.sqrt_one, mul_one] at hg
    have h1 := CS _ (hdm k).enorm ε hε.le (hu_cl k)
    have h2 : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖c * f (r • x) k‖ₑ ≤ ENNReal.ofReal (V * (c * h)) := by
      calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖c * f (r • x) k‖ₑ
          ≤ ∫⁻ _ in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ENNReal.ofReal (c * h) := by
            refine setLIntegral_mono measurable_const (fun z hz => ?_)
            rw [← ofReal_norm, norm_mul, Real.norm_eq_abs, abs_of_pos hcpos]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hcpos.le)
            exact (PiLp.norm_apply_le (f (r • z)) k).trans (hbound _ (by
              rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
              exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hz)))
        _ = ENNReal.ofReal (V * (c * h)) := by
          rw [setLIntegral_const, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← hVdef,
            ← ENNReal.ofReal_mul (mul_nonneg hcpos.le hh), mul_comm (c * h) V]
    have hu1 : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u k x‖ₑ ≤
        ENNReal.ofReal (Real.sqrt V * Real.sqrt ε + V * (c * h)) := by
      rw [ENNReal.ofReal_add (mul_nonneg hsV (Real.sqrt_nonneg _))
        (mul_nonneg hV0 (mul_nonneg hcpos.le hh))]
      refine le_trans (lintegral_mono (fun x => ?_))
        ((lintegral_add_left' (hdm k).enorm _).trans_le (add_le_add h1 h2))
      calc ‖u k x‖ₑ = ‖(u k x - c * f (r • x) k) + c * f (r • x) k‖ₑ := by rw [sub_add_cancel]
        _ ≤ _ := enorm_add_le _ _
    obtain ⟨hg0, hT⟩ := (HE (u k) (hu_harm k)).2 _ hsV hg
    exact ⟨hg0, hT, (HE (u k) (hu_harm k)).1 _
      (add_nonneg (mul_nonneg hsV (Real.sqrt_nonneg _)) (mul_nonneg hV0 (mul_nonneg hcpos.le hh)))
      hu1⟩
  obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin ℓ), a = WithLp.toLp 2 (fun k => r * Real.sqrt E * u k 0) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), A = ∑ k : Fin ℓ,
      (Real.sqrt E • innerSL ℝ (gradient (u k) 0)).smulRight (EuclideanSpace.single k (1:ℝ)) :=
    ⟨_, rfl⟩
  have haapply : ∀ k, a k = r * Real.sqrt E * u k 0 := fun k => by rw [ha]
  have hAapply : ∀ (x : EuclideanSpace ℝ (Fin n)) (k : Fin ℓ), (A x) k = Real.sqrt E * inner ℝ (gradient (u k) 0) x :=
    fun x k => by
      rw [hA]
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Pi.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨a, A, ?_, ?_, ?_⟩
  · have hAn : ‖A‖ ≤ ℓ * (C₁ * Real.sqrt V) * Real.sqrt E := by
      rw [hA]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k : Fin ℓ, ‖(Real.sqrt E • innerSL ℝ (gradient (u k) 0)).smulRight
            (EuclideanSpace.single k (1:ℝ))‖
          ≤ ∑ _k : Fin ℓ, (C₁ * Real.sqrt V) * Real.sqrt E := Finset.sum_le_sum (fun k _ => by
            rw [ContinuousLinearMap.norm_smulRight_apply, PiLp.norm_single, norm_one,
              mul_one, norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_pos hsE, mul_comm]
            exact mul_le_mul_of_nonneg_right (hest k).1 hsE.le)
        _ = ℓ * (C₁ * Real.sqrt V) * Real.sqrt E := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    have h0 : 0 ≤ ℓ * (C₁ * Real.sqrt V) * Real.sqrt E :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC₁ hsV)) hsE.le
    calc Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ≤ Real.sqrt (n * (ℓ * (C₁ * Real.sqrt V) * Real.sqrt E) ^ 2) :=
          Real.sqrt_le_sqrt ((hHS A).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) hAn 2) (Nat.cast_nonneg _)))
      _ = Real.sqrt n * (ℓ * (C₁ * Real.sqrt V)) * Real.sqrt E := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq h0, ← mul_assoc]
      _ ≤ C * Real.sqrt E := mul_le_mul_of_nonneg_right hC1 hsE.le
  · have hB0 : 0 ≤ C₁ * (Real.sqrt V * (r * Real.sqrt (ε * E)) + V * h) :=
      mul_nonneg hC₁ (add_nonneg (mul_nonneg hsV (mul_nonneg hr.le (Real.sqrt_nonneg _)))
        (mul_nonneg hV0 hh))
    have hak : ∀ k, |a k| ≤ C₁ * (Real.sqrt V * (r * Real.sqrt (ε * E)) + V * h) := fun k => by
      rw [haapply, abs_mul, abs_of_pos (mul_pos hr hsE), Real.sqrt_mul hε.le]
      calc r * Real.sqrt E * |u k 0| ≤ r * Real.sqrt E *
            (C₁ * (Real.sqrt V * Real.sqrt ε + V * (c * h))) :=
            mul_le_mul_of_nonneg_left (hest k).2.2 (mul_pos hr hsE).le
        _ = C₁ * (Real.sqrt V * (r * (Real.sqrt ε * Real.sqrt E)) +
            V * h * (r * Real.sqrt E * c)) := by ring
        _ = _ := by rw [hrc, mul_one]
    calc ‖a‖ = Real.sqrt (∑ k : Fin ℓ, ‖a k‖ ^ 2) := EuclideanSpace.norm_eq a
      _ ≤ Real.sqrt (∑ _k : Fin ℓ, (C₁ * (Real.sqrt V * (r * Real.sqrt (ε * E)) + V * h)) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum (fun k _ => by
            rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hak k) 2))
      _ = Real.sqrt ℓ * (C₁ * (Real.sqrt V * (r * Real.sqrt (ε * E)) + V * h)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB0]
      _ ≤ Real.sqrt ℓ * C₁ * (Real.sqrt V + V) * (h + r * Real.sqrt (ε * E)) := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hab _ _ _ _ hsV hV0 hh
            (mul_nonneg hr.le (Real.sqrt_nonneg _))) hC₁) (Real.sqrt_nonneg _)
      _ ≤ C * (h + r * Real.sqrt (ε * E)) :=
          mul_le_mul_of_nonneg_right hC2 (add_nonneg hh (mul_nonneg hr.le (Real.sqrt_nonneg _)))
  · intro e he he4
    have he1 : e ≤ 1 := he4.trans (by norm_num)
    have hrn : 0 < r ^ n := pow_pos hr n
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) e)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    have hcv : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (e * r), ‖f x - (a + A x)‖ ^ 2 =
        r ^ n * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) e, ‖f (r • z) - (a + A (r • z))‖ ^ 2 := by
      have h := Measure.setIntegral_comp_smul_of_pos volume (fun x => ‖f x - (a + A x)‖ ^ 2)
        (ball (0 : EuclideanSpace ℝ (Fin n)) e) hr
      rw [_root_.smul_ball hr.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hr, mul_comm r e,
        finrank_euclideanSpace_fin, smul_eq_mul] at h
      rw [h, ← mul_assoc, mul_inv_cancel₀ hrn.ne', one_mul]
    rw [hcv]
    have hsq : ∀ k, IntegrableOn (fun z => (u k z - c * f (r • z) k) ^ 2) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∧
        ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) e, (u k z - c * f (r • z) k) ^ 2 ≤ ε := by
      intro k
      have hfi : ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖(u k z - c * f (r • z) k) ^ 2‖ₑ =
          ∫⁻ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1, ‖u k z - c * f (r • z) k‖ₑ ^ 2 :=
        lintegral_congr (fun z => enorm_pow _ _)
      have hi : IntegrableOn (fun z => (u k z - c * f (r • z) k) ^ 2) (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        ⟨(hdm k).pow 2, by rw [HasFiniteIntegral, hfi]; exact (hu_cl k).trans_lt ENNReal.ofReal_lt_top⟩
      refine ⟨hi, (setIntegral_mono_set hi (Filter.Eventually.of_forall (fun z => sq_nonneg _))
        (Filter.Eventually.of_forall (ball_subset_ball he1))).trans ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun z => sq_nonneg _))
        ((hdm k).pow 2)]
      refine ENNReal.toReal_le_of_le_ofReal hε.le (le_trans (le_of_eq ?_) (hu_cl k))
      refine lintegral_congr (fun z => ?_)
      rw [← enorm_pow, Real.enorm_eq_ofReal (sq_nonneg _)]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C₃ * Real.sqrt V * e ^ 2 := ⟨_, rfl⟩
    have hD0 : 0 ≤ D := hD ▸ mul_nonneg (mul_nonneg hC₃ hsV) (sq_nonneg e)
    have hpt : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) e, ‖f (r • z) - (a + A (r • z))‖ ^ 2 ≤
        2 * (r ^ 2 * E) * ∑ k : Fin ℓ, ((u k z - c * f (r • z) k) ^ 2 + D ^ 2) := by
      intro z hz
      have hz' : ‖z‖ ≤ 1/4 := (mem_ball_zero_iff.1 hz).le.trans he4
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hcomp : (f (r • z) - (a + A (r • z))) k = r * Real.sqrt E *
          (-(u k z - c * f (r • z) k) + (u k z - u k 0 - inner ℝ (gradient (u k) 0) z)) := by
        rw [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply, haapply, hAapply,
          real_inner_smul_right]
        linear_combination (-(f (r • z) k)) * hrc
      have hY : (u k z - u k 0 - inner ℝ (gradient (u k) 0) z) ^ 2 ≤ D ^ 2 := by
        rw [← sq_abs, hD]
        exact pow_le_pow_left₀ (abs_nonneg _) (((hest k).2.1 z hz').trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z)
            (mem_ball_zero_iff.1 hz).le 2) (mul_nonneg hC₃ hsV))) 2
      rw [Real.norm_eq_abs, sq_abs, hcomp, mul_pow, mul_pow, Real.sq_sqrt hE.le]
      calc r ^ 2 * E * (-(u k z - c * f (r • z) k) + (u k z - u k 0 -
            inner ℝ (gradient (u k) 0) z)) ^ 2
          ≤ r ^ 2 * E * (2 * ((-(u k z - c * f (r • z) k)) ^ 2 + D ^ 2)) :=
            mul_le_mul_of_nonneg_left (hsq2 _ _ _ hY) (mul_nonneg (sq_nonneg r) hE.le)
        _ = 2 * (r ^ 2 * E) * ((u k z - c * f (r • z) k) ^ 2 + D ^ 2) := by ring
    have hint : ∀ k, IntegrableOn (fun z => (u k z - c * f (r • z) k) ^ 2 + D ^ 2)
        (ball (0 : EuclideanSpace ℝ (Fin n)) e) := fun k =>
      ((hsq k).1.mono_set (ball_subset_ball he1)).add (integrable_const _)
    have hvol : ∫ _ in ball (0 : EuclideanSpace ℝ (Fin n)) e, D ^ 2 = e ^ n * V * D ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Measure.addHaar_ball_of_pos volume _ he,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg he.le n),
        ← hVdef]
    have hP : e ^ n * V * D ^ 2 = C₃ ^ 2 * V ^ 2 * (e ^ n * e ^ 4) := by
      rw [hD, mul_pow, mul_pow, Real.sq_sqrt hV0]; ring
    have h2rE : 0 ≤ 2 * (r ^ 2 * E) := mul_nonneg zero_le_two (mul_nonneg (sq_nonneg r) hE.le)
    calc r ^ n * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) e, ‖f (r • z) - (a + A (r • z))‖ ^ 2
        ≤ r ^ n * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) e, 2 * (r ^ 2 * E) * ∑ k : Fin ℓ,
          ((u k z - c * f (r • z) k) ^ 2 + D ^ 2) :=
          mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
            (Filter.Eventually.of_forall (fun z => sq_nonneg _))
            ((integrable_finsetSum _ (fun k _ => hint k)).const_mul _)
            ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall hpt))) hrn.le
      _ = r ^ n * (2 * (r ^ 2 * E) * ∑ k : Fin ℓ,
          ((∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) e, (u k z - c * f (r • z) k) ^ 2) + e ^ n * V * D ^ 2)) := by
          rw [integral_const_mul, integral_finsetSum _ (fun k _ => hint k)]
          congr 2
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [integral_add ((hsq k).1.mono_set (ball_subset_ball he1)) (integrable_const _), hvol]
      _ ≤ r ^ n * (2 * (r ^ 2 * E) * ∑ _k : Fin ℓ, (ε + e ^ n * V * D ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
            (fun k _ => add_le_add (hsq k).2 le_rfl)) h2rE) hrn.le
      _ ≤ r ^ n * (2 * (r ^ 2 * E) * ∑ _k : Fin ℓ,
          ((1 + C₃ ^ 2 * V ^ 2) * (ε + e ^ n * e ^ 4))) := by
          rw [hP]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
            (fun k _ => hKP _ _ _ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
              (mul_nonneg (pow_nonneg he.le n) (pow_nonneg he.le 4)) hε.le)) h2rE) hrn.le
      _ = (2 * ℓ * (1 + C₃ ^ 2 * V ^ 2)) * (ε + e ^ (n + 4)) * E * r ^ (n + 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_add,
            pow_add]
          ring
      _ ≤ C * (ε + e ^ (n + 4)) * E * r ^ (n + 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC3
            (add_nonneg hε.le (pow_nonneg he.le _))) hE.le) (pow_nonneg hr.le _)

private theorem setLIntegral_weight_le_mul : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ), V.isVarifoldOf M θ → ∀ (E : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (C : ℝ) (g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞), MeasurableSet E → Measurable g → (∀ᵐ x ∂V.weight, x ∈ E → θ x ≤ C) → ∫⁻ x in E, g x ∂V.weight ≤ ENNReal.ofReal C * ∫⁻ x in E, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
  intro n ℓ U V M θ hVM E C g hE hg hC
  rw [hVM.weight_eq] at hC
  have hρ : AEMeasurable (fun x => ENNReal.ofReal (θ x))
      ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M) :=
    hVM.2.1.2.2.2.1.ennreal_ofReal
  have hCν : ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M,
      ENNReal.ofReal (θ x) ≠ 0 → x ∈ E → θ x ≤ C :=
    (ae_withDensity_iff' hρ).mp hC
  have hle : ∀ᵐ x ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).restrict E,
      ENNReal.ofReal (θ x) * g x ≤ ENNReal.ofReal C * g x := by
    filter_upwards [ae_restrict_of_ae hCν, ae_restrict_mem hE] with x hx hxE
    rcases eq_or_ne (ENNReal.ofReal (θ x)) 0 with h0 | h0
    · rw [h0, zero_mul]
      exact zero_le
    · gcongr
      exact hx h0 hxE
  have hνE : ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).restrict E ≤
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict E := by
    rw [Measure.restrict_restrict hE]
    exact Measure.restrict_mono inter_subset_left le_rfl
  calc ∫⁻ x in E, g x ∂V.weight
      = ∫⁻ x, ENNReal.ofReal (θ x) * g x
          ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).restrict E := by
        rw [hVM.weight_eq, restrict_withDensity hE,
          lintegral_withDensity_eq_lintegral_mul₀ hρ.restrict hg.aemeasurable]
        rfl
    _ ≤ ∫⁻ x, ENNReal.ofReal C * g x
          ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).restrict E := lintegral_mono_ae hle
    _ = ENNReal.ofReal C * ∫⁻ x, g x
          ∂((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).restrict E := lintegral_const_mul _ hg
    _ ≤ ENNReal.ofReal C * ∫⁻ x in E, g x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
        gcongr ENNReal.ofReal C * ?_
        exact lintegral_mono' hνE le_rfl

private theorem weight_density : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ), V.isVarifoldOf M θ → (∃ g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ g =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))] M.indicator θ) ∧ ∀ S : Set (EuclideanSpace ℝ (Fin (n + ℓ))), MeasurableSet S → ∀ φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞, ∫⁻ y in S, φ y ∂V.weight = ∫⁻ y in S, ENNReal.ofReal (M.indicator θ y) * φ y ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
  intro n ℓ U V M θ hVM
  have hM : NullMeasurableSet M (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
    hVM.2.1.2.1
  have hg0 : ∀ y, 0 ≤ M.indicator θ y := by
    intro y
    by_cases hy : y ∈ M
    · rw [indicator_of_mem hy]
      exact (hVM.2.1.2.2.1 y hy).le
    · rw [indicator_of_notMem hy]
  refine ⟨?_, ?_⟩
  · have hae : AEMeasurable (M.indicator θ) (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
      (aemeasurable_indicator_iff₀ hM).2 hVM.2.1.2.2.2.1
    refine ⟨fun y => max (hae.mk _ y) 0, hae.measurable_mk.max measurable_const,
      fun y => le_max_right _ _, ?_⟩
    filter_upwards [hae.ae_eq_mk] with y hy
    rw [← hy]
    exact max_eq_left (hg0 y)
  · intro S hS φ
    have hρ : AEMeasurable (fun x => ENNReal.ofReal (θ x))
        (((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict M).restrict S) :=
      hVM.2.1.2.2.2.1.ennreal_ofReal.restrict
    have hMS : NullMeasurableSet M ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))).restrict S) :=
      hM.mono Measure.restrict_le_self
    rw [hVM.weight_eq, restrict_withDensity hS,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hρ
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      Measure.restrict_restrict hS, inter_comm, ← Measure.restrict_restrict₀ hMS,
      ← lintegral_indicator₀ hMS]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ M
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy]

private theorem ae_toMeasure_of_ae_weight {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}
    {V : Varifold n U} {P : E → Grassmannian n E} (hPm : AEMeasurable P V.weight)
    (hVP : V.toMeasure = V.weight.map (fun x => (x, P x))) {p : E × Grassmannian n E → Prop}
    (h : ∀ᵐ x ∂V.weight, p (x, P x)) : ∀ᵐ z ∂V.toMeasure, p z := by
  have hQ : Measurable (hPm.mk P) := hPm.measurable_mk
  have hemb : MeasurableEmbedding (fun x : E => (x, hPm.mk P x)) := by
    refine MeasurableEmbedding.of_measurable_inverse (measurable_id.prodMk hQ) ?_
      measurable_fst fun x => rfl
    have hrange : range (fun x : E => (x, hPm.mk P x)) =
        {z : E × Grassmannian n E | hPm.mk P z.1 = z.2} := by
      ext ⟨x, S⟩
      simp only [mem_range, Prod.mk.injEq, Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, hy1, hy2⟩ => hy1 ▸ hy2, fun h => ⟨x, rfl, h⟩⟩
    rw [hrange]
    exact measurableSet_eq_fun (hQ.comp measurable_fst) measurable_snd
  have hVQ : V.toMeasure = V.weight.map (fun x => (x, hPm.mk P x)) := by
    rw [hVP]
    exact Measure.map_congr (hPm.ae_eq_mk.mono fun x hx => by simp only [hx])
  rw [hVQ, hemb.ae_map_iff]
  filter_upwards [h, hPm.ae_eq_mk] with x hx hxe
  rwa [← hxe]

private theorem lintegral_tilt_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (V : Varifold n U) (z : E) {s : ℝ} (hs : 0 < s) (T : Grassmannian n E) :
    ∫⁻ w in closedBall z s ×ˢ (univ : Set (Grassmannian n E)),
        ENNReal.ofReal ((w.2.starProjection - T.starProjection).hilbertSchmidtInner
          (w.2.starProjection - T.starProjection)) ∂V.toMeasure =
      ENNReal.ofReal s ^ n * V.tiltExcess z s T := by
  have h0 : ENNReal.ofReal s ^ n ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 hs).ne'
  have htop : ENNReal.ofReal s ^ n ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  rw [Varifold.tiltExcess, ← mul_assoc, ENNReal.mul_inv_cancel h0 htop, one_mul]

private theorem weight_mul_hilbertSchmidt_sub_le_tiltExcess {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (V : Varifold n U) (z : E) {s : ℝ} (hs : 0 < s) (P Q : Grassmannian n E) :
    V.weight (closedBall z s) * ENNReal.ofReal ((P.starProjection - Q.starProjection).hilbertSchmidtInner
        (P.starProjection - Q.starProjection)) ≤
      2 * ENNReal.ofReal s ^ n * (V.tiltExcess z s P + V.tiltExcess z s Q) := by
  have hpt : ∀ w : E × Grassmannian n E, ENNReal.ofReal ((P.starProjection - Q.starProjection).hilbertSchmidtInner
        (P.starProjection - Q.starProjection)) ≤
      2 * ENNReal.ofReal ((w.2.starProjection - P.starProjection).hilbertSchmidtInner
          (w.2.starProjection - P.starProjection)) +
        2 * ENNReal.ofReal ((w.2.starProjection - Q.starProjection).hilbertSchmidtInner
          (w.2.starProjection - Q.starProjection)) := by
    intro w
    have h := hilbertSchmidtInner_sub_self_le (w.2.starProjection - Q.starProjection)
      (w.2.starProjection - P.starProjection)
    rw [sub_sub_sub_cancel_left] at h
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_add (mul_nonneg zero_le_two (hilbertSchmidtInner_self_nonneg _))
        (mul_nonneg zero_le_two (hilbertSchmidtInner_self_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hm : ∀ T : Grassmannian n E, Measurable fun w : E × Grassmannian n E =>
      ENNReal.ofReal ((w.2.starProjection - T.starProjection).hilbertSchmidtInner
        (w.2.starProjection - T.starProjection)) := by
    intro T
    refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
    have hc : Continuous fun w : E × Grassmannian n E => w.2.starProjection - T.starProjection :=
      (Grassmannian.continuous_starProjection.comp continuous_snd).sub continuous_const
    exact ContinuousLinearMap.continuous_hilbertSchmidtInner.comp (hc.prodMk hc)
  rw [V.weight_apply measurableSet_closedBall, mul_comm, ← setLIntegral_const]
  calc _ ≤ ∫⁻ w in closedBall z s ×ˢ (univ : Set (Grassmannian n E)),
        (2 * ENNReal.ofReal ((w.2.starProjection - P.starProjection).hilbertSchmidtInner
          (w.2.starProjection - P.starProjection)) +
        2 * ENNReal.ofReal ((w.2.starProjection - Q.starProjection).hilbertSchmidtInner
          (w.2.starProjection - Q.starProjection))) ∂V.toMeasure := lintegral_mono hpt
    _ = 2 * (ENNReal.ofReal s ^ n * V.tiltExcess z s P) +
          2 * (ENNReal.ofReal s ^ n * V.tiltExcess z s Q) := by
        rw [lintegral_add_left ((hm P).const_mul 2), lintegral_const_mul 2 (hm P),
          lintegral_const_mul 2 (hm Q), lintegral_tilt_eq V z hs P, lintegral_tilt_eq V z hs Q]
    _ = 2 * ENNReal.ofReal s ^ n * (V.tiltExcess z s P + V.tiltExcess z s Q) := by ring

private theorem tiltExcess_le_of_subset {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (V : Varifold n U) {z w : E} {s t : ℝ} (S : Grassmannian n E) (hs : 0 < s) (hst : s ≤ t)
    (hsub : closedBall z s ⊆ closedBall w t) :
    V.tiltExcess z s S ≤ ENNReal.ofReal ((t / s) ^ n) * V.tiltExcess w t S := by
  have ht : 0 < t := hs.trans_le hst
  have hc : (ENNReal.ofReal s ^ n)⁻¹ = ENNReal.ofReal ((t / s) ^ n) * (ENNReal.ofReal t ^ n)⁻¹ := by
    rw [← ENNReal.ofReal_pow hs.le, ← ENNReal.ofReal_pow ht.le,
      ← ENNReal.ofReal_inv_of_pos (pow_pos hs n), ← ENNReal.ofReal_inv_of_pos (pow_pos ht n),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_pow]
    field_simp
  rw [Varifold.tiltExcess, Varifold.tiltExcess, hc, mul_assoc]
  gcongr

private theorem tiltExcess_lt_top {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {U : Set E}
    (V : Varifold n U) {z : E} {s : ℝ} (hs : 0 < s) (hU : closedBall z s ⊆ U)
    (T : Grassmannian n E) : V.tiltExcess z s T < ⊤ := by
  rw [tiltExcess_eq_ofReal_integral V hs hU T]
  exact ENNReal.ofReal_lt_top

theorem density_and_multiplicity_bounds_of_allardHypotheses {n : ℕ} (ℓ : ℕ) (hn : 1 ≤ n) {p : ℝ}
    (hp : (n : ℝ) < p) :
    ∃ C δP : ℝ, 0 < C ∧ 0 < δP ∧ δP ≤ 1 / 8 ∧ C * δP ≤ 1 / 2 ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ → δ ≤ δP → V.allardHypotheses H p δ ρ →
        (∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ 3 * δ * ρ → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 →
          V.weight (closedBall y s) ≤
            ENNReal.ofReal ((1 + C * δ) * (euclideanUnitBallVolume n * s ^ n))) ∧
        (∀ y ∈ V.supportInDomain, ‖y‖ ≤ 3 * δ * ρ → ∀ s : ℝ, 0 < s → s ≤ ρ / 2 →
          ENNReal.ofReal ((1 - C * δ) * (euclideanUnitBallVolume n * s ^ n)) ≤
            V.weight (closedBall y s)) ∧
        ∀ (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ),
          V.isVarifoldOf M θ →
          (∀ᵐ x ∂V.weight, ‖x‖ ≤ 3 * δ * ρ → θ x ≤ 1 + C * δ) ∧
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
            ((V.supportInDomain ∩ ball 0 ρ) \ M) = 0 := by
  obtain ⟨δP, C, hδP, hδP8, hC, hCδP, hdens⟩ := exists_density_bounds_of_allardHypotheses hn hp
  refine ⟨C, δP, hC, hδP, hδP8, hCδP, ?_⟩
  intro U V H δ ρ hδ hδP' hA
  have hρ : 0 < ρ := hA.1
  have hmass := hA.2.2.2.2.2.1
  have hCδ : C * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδP' hC.le).trans hCδP
  have upper : ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ 3 * δ * ρ → ∀ s : ℝ, 0 < s →
      s ≤ ρ / 2 → V.weight (closedBall y s) ≤
        ENNReal.ofReal ((1 + C * δ) * (euclideanUnitBallVolume n * s ^ n)) :=
    fun y hy s hs hsρ => (hdens ℓ U V H δ ρ hδ hδP' hA y hy s hs hsρ).1
  refine ⟨upper, fun y hyV hy s hs hsρ => ((hdens ℓ U V H δ ρ hδ hδP' hA y hy s hs hsρ).2 hyV).1,
    fun M θ hVM => ⟨?_, ?_⟩⟩
  · have hdensity := hVM.ae_of_ae_restrict (hVM.ae_hasDimensionalDensityAt (by omega))
    filter_upwards [hdensity] with x hx hxρ
    have hlim := tendsto_measure_closedBall_div_of_hasDimensionalDensityAt hx
    have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ), V.weight (closedBall x r) /
        ENNReal.ofReal (euclideanUnitBallVolume n * r ^ n) ≤ ENNReal.ofReal (1 + C * δ) := by
      filter_upwards [Ioc_mem_nhdsGT (half_pos hρ)] with r hr
      refine ENNReal.div_le_of_le_mul ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact upper x hxρ r hr.1 hr.2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_of_tendsto hlim hle)
  · refine euclideanHausdorffMeasure_supportInDomain_inter_diff_eq_zero hVM isOpen_ball
      ((measure_mono ball_subset_closedBall).trans_lt (hmass.trans_lt ENNReal.ofReal_lt_top))
      fun y hy => ⟨(1 - 1 / 2) * euclideanUnitBallVolume n,
        mul_pos (by norm_num) (euclideanUnitBallVolume_pos n), ?_⟩
    have h := eventually_le_weight_closedBall_of_allardHypotheses hn hp hA hy
      (ε := 1 / 2) (by norm_num)
    filter_upwards [h] with s hs
    rwa [mul_assoc]

private theorem scaledLpNorm_le_of_subset : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (p : ℝ) (z w : EuclideanSpace ℝ (Fin (n + ℓ))) (s t : ℝ), 0 < p → 0 < s → s ≤ t → closedBall z s ⊆ closedBall w t → V.scaledLpNorm H p z s ≤ ENNReal.ofReal ((s / t) ^ ((p - n) / p)) * V.scaledLpNorm H p w t := by
  intro n ℓ U V H p z w s t hp hs hst hsub
  have ht : 0 < t := hs.trans_le hst
  have hst' : 0 ≤ s / t := (div_pos hs ht).le
  have hI : ∫⁻ x in closedBall z s, ‖H x‖ₑ ^ p ∂V.weight
      ≤ ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight :=
    lintegral_mono_set hsub
  have hsplit : ENNReal.ofReal (s ^ (p - n))
      = ENNReal.ofReal ((s / t) ^ (p - n)) * ENNReal.ofReal (t ^ (p - n)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hst' _), Real.div_rpow hs.le ht.le,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
  have hp' : 0 ≤ 1 / p := (one_div_pos.mpr hp).le
  unfold Varifold.scaledLpNorm
  rw [ENNReal.ofReal_rpow_of_pos hs, ENNReal.ofReal_rpow_of_pos ht]
  calc (ENNReal.ofReal (s ^ (p - n)) * ∫⁻ x in closedBall z s, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p)
      ≤ (ENNReal.ofReal ((s / t) ^ (p - n)) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight)) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow ?_ hp'
        rw [hsplit, mul_assoc]
        gcongr
    _ = ENNReal.ofReal ((s / t) ^ (p - n)) ^ (1 / p) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ hp'
    _ = ENNReal.ofReal ((s / t) ^ ((p - n) / p)) * (ENNReal.ofReal (t ^ (p - n))
          * ∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight) ^ (1 / p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hst' _) hp', ← Real.rpow_mul hst',
          mul_one_div]

private theorem lintegral_rpow_le_scaledLpNorm : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (p q : ℝ) (z w : EuclideanSpace ℝ (Fin (n + ℓ))) (s t m : ℝ), 0 < q → q ≤ p → 0 < t → 0 ≤ m → closedBall z s ⊆ closedBall w t → V.weight (closedBall z s) ≤ ENNReal.ofReal m → ∫⁻ x in closedBall z s, ‖H x‖ₑ ^ q ∂V.weight ≤ ENNReal.ofReal (m ^ (1 - q / p) * t ^ (q * (n - p) / p)) * V.scaledLpNorm H p w t ^ q := by
  intro n ℓ U V H p q z w s t m hq hqp ht hm hsub hmass
  have hp : 0 < p := hq.trans_le hqp
  have ha : 0 ≤ q / p := (div_pos hq hp).le
  have hb : 0 ≤ 1 - q / p := sub_nonneg.2 ((div_le_one hp).2 hqp)
  have hkey : ENNReal.ofReal (t ^ (q * (n - p) / p)) * V.scaledLpNorm H p w t ^ q =
      (∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight) ^ (q / p) := by
    have hexp : q * (n - p) / p + (p - n) * (q / p) = 0 := by
      field_simp
      ring
    rw [Varifold.scaledLpNorm, ENNReal.ofReal_rpow_of_pos ht, ← ENNReal.rpow_mul, one_div_mul_eq_div,
      ENNReal.mul_rpow_of_nonneg _ _ ha,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) ha, ← Real.rpow_mul ht.le,
      ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← Real.rpow_add ht, hexp,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  calc ∫⁻ x in closedBall z s, ‖H x‖ₑ ^ q ∂V.weight
      ≤ (∫⁻ x in closedBall z s, ‖H x‖ₑ ^ p ∂V.weight) ^ (q / p) *
          V.weight (closedBall z s) ^ (1 - q / p) :=
        setLIntegral_rpow_le_holder (EuclideanSpace ℝ (Fin (n + ℓ))) V.weight (closedBall z s)
          (fun x => ‖H x‖ₑ) p q hq hqp
    _ ≤ (∫⁻ x in closedBall w t, ‖H x‖ₑ ^ p ∂V.weight) ^ (q / p) *
          ENNReal.ofReal m ^ (1 - q / p) :=
        mul_le_mul' (ENNReal.rpow_le_rpow (lintegral_mono_set hsub) ha)
          (ENNReal.rpow_le_rpow hmass hb)
    _ = ENNReal.ofReal (m ^ (1 - q / p) * t ^ (q * (n - p) / p)) * V.scaledLpNorm H p w t ^ q := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hm _), mul_assoc, hkey,
          ← ENNReal.ofReal_rpow_of_nonneg hm hb, mul_comm]

private theorem origin_affine_plane : ∀ n ℓ : ℕ, 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ C : ℝ, 0 < C ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
      (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
      0 < δ → δ ≤ 1 / 4 → V.allardHypotheses H p δ ρ →
      V.scaledLpNorm H p 0 (2 * (δ * ρ)) ≤ ENNReal.ofReal δ →
      ∃ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        V.tiltExcess 0 (δ * ρ) T ≤ ENNReal.ofReal (C * (δ ^ (1 / (2 * (n : ℝ) + 2))) ^ 2) ∧
        ∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)),
          infDist x (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤
            C * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ) := by
  intro n ℓ hn p hp
  obtain ⟨CA, hCA, hA⟩ := affine_approximation (ℓ := ℓ) hn hp
  refine ⟨2 ^ n * CA ^ 2 * (CA + 1) ^ 2 + 2 * CA, by positivity, ?_⟩
  intro U V H δ ρ hδ hδ4 hAH hK
  have hρ : 0 < ρ := hAH.1
  have h0 : (0 : EuclideanSpace ℝ (Fin (n + ℓ))) ∈ V.supportInDomain := hAH.2.2.2.1
  have hσ : 0 < δ * ρ := mul_pos hδ hρ
  have hσU : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (δ * ρ) ⊆ U :=
    (closedBall_subset_closedBall (by nlinarith)).trans hAH.2.2.2.2.1
  obtain ⟨T, h2a, h2b⟩ := hA U V H δ ρ hδ hδ4 hAH 0 ⟨h0, mem_closedBall_self hσ.le⟩
    (2 * (δ * ρ)) (by positivity) (le_of_eq (by ring))
  set σ := δ * ρ
  set g := δ ^ (1 / (2 * (n : ℝ) + 2))
  have hg0 : 0 ≤ g := Real.rpow_nonneg hδ.le _
  have hδg : δ ≤ g := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp : 1 / (2 * (n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one₀ (by positivity)]
      linarith
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ g := Real.rpow_le_rpow_of_exponent_ge hδ (by linarith) hexp
  refine ⟨T, ?_, ?_⟩
  · rw [show 2 * σ / 2 = σ by ring] at h2a
    set J := ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
      (z.2.starProjection - T.starProjection).hilbertSchmidtInner
        (z.2.starProjection - T.starProjection) ∂V.toMeasure
    have hrhs : ENNReal.ofReal (2 * σ)⁻¹ * V.heightSup 0 (2 * σ) T +
        V.scaledLpNorm H p 0 (2 * σ) ≤ ENNReal.ofReal ((CA + 1) * g) := by
      calc _ ≤ ENNReal.ofReal (CA * g) + ENNReal.ofReal g :=
            add_le_add h2b (hK.trans (ENNReal.ofReal_le_ofReal hδg))
        _ = ENNReal.ofReal (CA * g + g) := (ENNReal.ofReal_add (by positivity) hg0).symm
        _ = ENNReal.ofReal ((CA + 1) * g) := by congr 1; ring
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2a.trans hrhs)
    rw [inv_mul_le_iff₀ hCA] at h3
    have h4 : ((2 * σ) ^ n)⁻¹ * J ≤ (CA * ((CA + 1) * g)) ^ 2 :=
      (Real.sqrt_le_left (by positivity)).1 h3
    have h5 : (σ ^ n)⁻¹ * J = 2 ^ n * (((2 * σ) ^ n)⁻¹ * J) := by
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have key : ∀ s j : ℝ, (s ^ n)⁻¹ * j = 2 ^ n * (((2 * s) ^ n)⁻¹ * j) := fun s j => by
        rw [mul_pow, mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h2n, one_mul]
      exact key σ J
    rw [tiltExcess_eq_ofReal_integral V hσ hσU T]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [h5]
    calc 2 ^ n * (((2 * σ) ^ n)⁻¹ * J) ≤ 2 ^ n * (CA * ((CA + 1) * g)) ^ 2 := by gcongr
      _ = 2 ^ n * CA ^ 2 * (CA + 1) ^ 2 * g ^ 2 := by ring
      _ ≤ 2 ^ n * CA ^ 2 * (CA + 1) ^ 2 * g ^ 2 + 2 * CA * g ^ 2 :=
          le_add_of_nonneg_right (by positivity)
      _ = (2 ^ n * CA ^ 2 * (CA + 1) ^ 2 + 2 * CA) * g ^ 2 := by ring
  · intro x hx
    have hle : ENNReal.ofReal (infDist x (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤
        V.heightSup 0 (2 * σ) T :=
      calc ENNReal.ofReal (infDist x (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))))
          = ENNReal.ofReal (infDist (x - 0) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) := by
            rw [sub_zero]
        _ ≤ V.heightSup 0 (2 * σ) T :=
          le_iSup₂ (f := fun y (_ : y ∈ V.supportInDomain ∩
            closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (2 * σ)) =>
            ENNReal.ofReal (infDist (y - 0) (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))))) x hx
    have h1 : ENNReal.ofReal (2 * σ)⁻¹ *
        ENNReal.ofReal (infDist x (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) ≤
        ENNReal.ofReal (CA * g) :=
      le_trans (by gcongr) h2b
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
      inv_mul_le_iff₀ (by positivity)] at h1
    calc infDist x (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ 2 * σ * (CA * g) := h1
      _ = 2 * CA * g * σ := by ring
      _ ≤ (2 ^ n * CA ^ 2 * (CA + 1) ^ 2 + 2 * CA) * g * σ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

private theorem small_tilt_plane : ∀ n ℓ : ℕ, 1 ≤ n → ∀ p : ℝ, (n : ℝ) < p → ∃ C : ℝ, 0 < C ∧
    ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
      (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
      0 < δ → δ ≤ 1 / 4 → V.allardHypotheses H p δ ρ →
      ENNReal.ofReal (euclideanUnitBallVolume n * (δ * ρ) ^ n / 2) ≤ V.weight (closedBall 0 (δ * ρ)) →
      ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
      ∃ T' : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        V.tiltExcessStar H p δ 0 (δ * ρ) T' ≤ V.tiltExcessStar H p δ 0 (δ * ρ) T ∧
        V.tiltExcess 0 (δ * ρ) T' ≤ ENNReal.ofReal (C * (δ ^ (1 / (2 * (n : ℝ) + 2))) ^ 2) ∧
        ∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)),
          infDist x (T'.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤
            C * δ ^ (1 / (2 * (n : ℝ) + 2)) * (δ * ρ) := by
  intro n ℓ hn p hnp
  obtain ⟨C₀, hC₀, hA⟩ := origin_affine_plane n ℓ hn p hnp
  have hω : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  set C₁ : ℝ := Real.sqrt (8 * C₀ / euclideanUnitBallVolume n) with hC₁
  have hC₁0 : 0 ≤ C₁ := Real.sqrt_nonneg _
  refine ⟨C₀ + 2 * C₁, by linarith, ?_⟩
  intro U V H δ ρ hδ hδ4 hAH hmass T
  have hρ : 0 < ρ := hAH.1
  have hσ : 0 < δ * ρ := mul_pos hδ hρ
  have h2σ : 2 * (δ * ρ) ≤ ρ := by
    have := mul_le_mul_of_nonneg_right hδ4 hρ.le
    linarith
  have hp : 0 < p := (Nat.cast_nonneg n).trans_lt hnp
  have hK2σ : V.scaledLpNorm H p 0 (2 * (δ * ρ)) ≤ ENNReal.ofReal δ := by
    have hr : (2 * (δ * ρ) / ρ) ^ ((p - n) / p) ≤ 1 :=
      Real.rpow_le_one (div_nonneg (by linarith) hρ.le) ((div_le_one hρ).2 h2σ)
        (div_nonneg (sub_nonneg.2 hnp.le) hp.le)
    calc V.scaledLpNorm H p 0 (2 * (δ * ρ))
        ≤ ENNReal.ofReal ((2 * (δ * ρ) / ρ) ^ ((p - n) / p)) * V.scaledLpNorm H p 0 ρ :=
          scaledLpNorm_le_of_subset n ℓ U V H p 0 0 (2 * (δ * ρ)) ρ hp (by linarith) h2σ
            (closedBall_subset_closedBall h2σ)
      _ ≤ V.scaledLpNorm H p 0 ρ :=
          mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hr)
      _ ≤ ENNReal.ofReal δ := hAH.2.2.2.2.2.2
  obtain ⟨T₁, hE₁, hH₁⟩ := hA U V H δ ρ hδ hδ4 hAH hK2σ
  set g : ℝ := δ ^ (1 / (2 * (n : ℝ) + 2))
  have hg0 : 0 ≤ g := Real.rpow_nonneg hδ.le _
  by_cases hcase : ENNReal.ofReal (C₀ * g ^ 2) < V.tiltExcess 0 (δ * ρ) T
  · refine ⟨T₁, ?_, hE₁.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg g))), fun x hx => (hH₁ x hx).trans ?_⟩
    · rw [Varifold.tiltExcessStar, Varifold.tiltExcessStar]
      exact max_le_max (hE₁.trans hcase.le) le_rfl
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hg0) hσ.le
  · have hET : V.tiltExcess 0 (δ * ρ) T ≤ ENNReal.ofReal (C₀ * g ^ 2) := not_lt.1 hcase
    refine ⟨T, le_rfl, hET.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg g))), fun x hx => ?_⟩
    have hD0 : 0 ≤ (T.starProjection - T₁.starProjection).hilbertSchmidtInner
        (T.starProjection - T₁.starProjection) := hilbertSchmidtInner_self_nonneg _
    have hDsq : (T.starProjection - T₁.starProjection).hilbertSchmidtInner
        (T.starProjection - T₁.starProjection) ≤ 8 * C₀ / euclideanUnitBallVolume n * g ^ 2 := by
      have h1 := (mul_le_mul_left hmass (ENNReal.ofReal ((T.starProjection -
        T₁.starProjection).hilbertSchmidtInner (T.starProjection - T₁.starProjection)))).trans
          ((weight_mul_hilbertSchmidt_sub_le_tiltExcess V 0 hσ T T₁).trans
            (mul_le_mul_right (add_le_add hET hE₁) _))
      have hR : (2 : ℝ≥0∞) * ENNReal.ofReal (δ * ρ) ^ n *
          (ENNReal.ofReal (C₀ * g ^ 2) + ENNReal.ofReal (C₀ * g ^ 2)) =
          ENNReal.ofReal (2 * (δ * ρ) ^ n * (C₀ * g ^ 2 + C₀ * g ^ 2)) := by
        rw [ENNReal.ofReal_mul' (q := C₀ * g ^ 2 + C₀ * g ^ 2) (by positivity),
          ENNReal.ofReal_mul' (q := (δ * ρ) ^ n) (by positivity), ENNReal.ofReal_ofNat,
          ENNReal.ofReal_pow hσ.le, ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [← ENNReal.ofReal_mul (by positivity), hR, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      have h2 : euclideanUnitBallVolume n * (T.starProjection - T₁.starProjection).hilbertSchmidtInner
          (T.starProjection - T₁.starProjection) ≤ 8 * C₀ * g ^ 2 := by
        have hσn := pow_pos hσ n
        nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hω]
      linarith
    have hDn : Real.sqrt ((T.starProjection - T₁.starProjection).hilbertSchmidtInner
        (T.starProjection - T₁.starProjection)) ≤ C₁ * g :=
      calc _ ≤ Real.sqrt (8 * C₀ / euclideanUnitBallVolume n * g ^ 2) := Real.sqrt_le_sqrt hDsq
        _ = C₁ * g := by rw [hC₁, Real.sqrt_mul' _ (sq_nonneg g), Real.sqrt_sq hg0]
    calc infDist x (T.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
        ≤ infDist x (T₁.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) +
            Real.sqrt ((T.starProjection - T₁.starProjection).hilbertSchmidtInner
              (T.starProjection - T₁.starProjection)) * ‖x‖ :=
          infDist_le_infDist_add_hilbertSchmidt n ℓ T.toSubmodule T₁.toSubmodule x
      _ ≤ C₀ * g * (δ * ρ) + C₁ * g * (2 * (δ * ρ)) :=
          add_le_add (hH₁ x hx)
            (mul_le_mul hDn (mem_closedBall_zero_iff.1 hx.2) (norm_nonneg x) (mul_nonneg hC₁0 hg0))
      _ = (C₀ + 2 * C₁) * g * (δ * ρ) := by ring

private theorem graph_height_sup : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (c : EuclideanSpace ℝ (Fin ℓ)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (R a r s₀ b β κ : ℝ), 0 ≤ b → 0 < κ → r + s₀ ≤ a → ‖c‖ + r + s₀ ≤ R → (∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) a, ‖f x' - (c + A x')‖ ≤ b) → V.weight (closedBall 0 R ∩ (V.supportInDomain \ q '' graphOver f (closedBall 0 R))) ≤ ENNReal.ofReal β → (∀ x ∈ V.supportInDomain ∩ closedBall (q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) r, ∀ s : ℝ, 0 < s → s ≤ s₀ → ENNReal.ofReal (κ * s) ≤ V.weight (closedBall x s)) → (∀ x ∈ V.supportInDomain ∩ closedBall (q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) r, infDist (x - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ 2 * s₀) → ∀ x ∈ V.supportInDomain ∩ closedBall (q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) r, infDist (x - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ max (2 * b) (2 * β / κ) := by
  intro n ℓ U V q f c A R a r s₀ b β κ hb hκ hra hR hf hβ hdens hh x hx
  obtain ⟨-, -, hiii, hiv, hv⟩ := graph_plane_dist n ℓ q A
  have hiii := fun x' y => hiii x' y c
  have hiv := fun x' y => hiv x' y c
  have hv := hv c
  set τ := q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))
  set S : Set (EuclideanSpace ℝ (Fin (n + ℓ))) :=
    (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
  set Γ := q '' graphOver f (closedBall (0 : EuclideanSpace ℝ (Fin n)) R)
  have hnull : V.weight V.supportInDomainᶜ = 0 := weight_compl_supportInDomain V
  rcases le_or_gt (infDist (x - τ) S) (2 * b) with hle | hgt
  · exact le_max_of_le_left hle
  set h := infDist (x - τ) S
  have hh2 : h ≤ 2 * s₀ := hh x hx
  have hs : 0 < h / 2 := by linarith
  have hss₀ : h / 2 ≤ s₀ := by linarith
  have hbs : b < h / 2 := by linarith
  have hxτ : dist x τ ≤ r := mem_closedBall.1 hx.2
  have hball : closedBall x (h / 2) ⊆ closedBall 0 R \ Γ := by
    intro z hz
    rw [mem_closedBall] at hz
    refine ⟨?_, ?_⟩
    · have h4 := dist_triangle4 z x τ 0
      rw [dist_zero_right τ, hv] at h4
      rw [mem_closedBall]
      linarith
    · rintro ⟨w, ⟨y', -, rfl⟩, rfl⟩
      have hy' : ‖y'‖ ≤ a := by
        have h1 := hiv y' (f y')
        rw [← dist_eq_norm] at h1
        linarith [dist_triangle (q (EuclideanSpace.finAddEquivProd.symm (y', f y'))) x τ]
      have hL : h ≤ infDist (q (EuclideanSpace.finAddEquivProd.symm (y', f y')) - τ) S +
          dist (x - τ) (q (EuclideanSpace.finAddEquivProd.symm (y', f y')) - τ) := infDist_le_infDist_add_dist
      rw [dist_sub_right, dist_comm] at hL
      linarith [hiii y' (f y'), hf y' (mem_closedBall_zero_iff.2 hy')]
  have hmass : ENNReal.ofReal (κ * (h / 2)) ≤ ENNReal.ofReal β :=
    calc ENNReal.ofReal (κ * (h / 2)) ≤ V.weight (closedBall x (h / 2)) := hdens x hx _ hs hss₀
      _ = V.weight (closedBall x (h / 2) ∩ V.supportInDomain) := (measure_inter_conull hnull).symm
      _ ≤ V.weight (closedBall 0 R ∩ (V.supportInDomain \ Γ)) :=
          measure_mono fun z hz => ⟨(hball hz.1).1, hz.2, (hball hz.1).2⟩
      _ ≤ ENNReal.ofReal β := hβ
  have hκβ : κ * (h / 2) ≤ β :=
    (ENNReal.ofReal_le_ofReal_iff'.1 hmass).resolve_right (not_le.2 (mul_pos hκ hs))
  refine le_max_of_le_right ((le_div_iff₀ hκ).2 ?_)
  linarith

private theorem graph_height_excess : ∀ (n ℓ : ℕ) (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ), V.isVarifoldOf M θ → ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (c : EuclideanSpace ℝ (Fin ℓ)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (R r h β : ℝ), 0 < r → r ≤ R → closedBall 0 R ⊆ U → LipschitzOnWith 1 f (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) → closedBall (q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) r ⊆ closedBall 0 R → 0 ≤ β → (∀ᵐ x ∂V.weight, x ∈ closedBall (q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) r → θ x ≤ 2) → (∀ x ∈ V.supportInDomain ∩ closedBall (q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) r, infDist (x - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ h) → V.weight (closedBall 0 R ∩ (V.supportInDomain \ q '' graphOver f (closedBall 0 R))) ≤ ENNReal.ofReal β → ∫ x in closedBall (q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) r, infDist (x - q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))) (Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2 ∂V.weight ≤ 2 * Real.sqrt 2 ^ n * (∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖f x' - (c + A x')‖ ^ 2) + h ^ 2 * β := by
  intro n ℓ U V M θ hVM q f c A R r h β hr hrR _hRU hf hBR hβ hθ hh hweight
  set τ : EuclideanSpace ℝ (Fin (n + ℓ)) := q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c))
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))) :=
    Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v)))
  set B : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := closedBall τ r
  set Γ : Set (EuclideanSpace ℝ (Fin (n + ℓ))) := q '' graphOver f (closedBall 0 R) with hΓ
  set X : ℝ := ∫ x' in ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖f x' - (c + A x')‖ ^ 2
  have hd : Continuous fun x : EuclideanSpace ℝ (Fin (n + ℓ)) => infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
    (continuous_infDist_pt _).comp (continuous_id.sub continuous_const)
  have hdm : Measurable fun x : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2) :=
    ENNReal.measurable_ofReal.comp (hd.pow 2).measurable
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hF : ContinuousOn (fun x' => q (EuclideanSpace.finAddEquivProd.symm (x', f x'))) (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) := by
    exact (lipschitzOnWith_graph_map q hf).continuousOn
  have hΓm : MeasurableSet Γ := by
    have hΓF : Γ = (fun x' => q (EuclideanSpace.finAddEquivProd.symm (x', f x'))) '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [hΓ, graphOver, Set.image_image]
    rw [hΓF]
    exact ((isCompact_closedBall _ _).image_of_continuousOn hF).isClosed.measurableSet
  have hX0 : 0 ≤ 2 * Real.sqrt 2 ^ n * X :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)
  have hhβ : 0 ≤ h ^ 2 * β := mul_nonneg (sq_nonneg h) hβ
  have hpt : ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      B.indicator (fun x => ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2))
          (q (EuclideanSpace.finAddEquivProd.symm (x', f x'))) ≤
        (closedBall (0 : EuclideanSpace ℝ (Fin n)) r).indicator
          (fun x' => ENNReal.ofReal (‖f x' - (c + A x')‖ ^ 2)) x' := by
    intro x' _
    obtain ⟨-, -, hdist, hnorm, -⟩ := graph_plane_dist n ℓ q A
    by_cases hx : q (EuclideanSpace.finAddEquivProd.symm (x', f x')) ∈ B
    · have hx' : x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r := by
        rw [mem_closedBall, dist_zero_right]
        exact (hnorm x' (f x') c).trans (by rw [← dist_eq_norm]; exact hx)
      rw [indicator_of_mem hx, indicator_of_mem hx']
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ infDist_nonneg (hdist x' (f x') c) 2)
    · rw [indicator_of_notMem hx]
      exact zero_le
  have hφ : ContinuousOn (fun x' => ‖f x' - (c + A x')‖ ^ 2) (closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    (((hf.continuousOn.mono (closedBall_subset_closedBall hrR)).sub
      (continuousOn_const.add A.continuous.continuousOn)).norm).pow 2
  have hon : ∫⁻ x in B ∩ Γ, ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2) ∂V.weight ≤
      ENNReal.ofReal (2 * Real.sqrt 2 ^ n * X) := by
    calc ∫⁻ x in B ∩ Γ, ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2) ∂V.weight
        ≤ ENNReal.ofReal 2 * ∫⁻ x in B ∩ Γ, ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2)
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
          setLIntegral_weight_le_mul n ℓ U V M θ hVM (B ∩ Γ) 2 _ (hBm.inter hΓm) hdm
            (hθ.mono fun x hx hxE => hx hxE.1)
      _ = ENNReal.ofReal 2 * ∫⁻ x in Γ, B.indicator
            (fun x => ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2)) x
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) := by
          rw [setLIntegral_indicator hBm]
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (Real.sqrt (1 + ((1 : ℝ≥0) : ℝ) ^ 2) ^ n) *
            ∫⁻ x' in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, B.indicator
              (fun x => ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2))
              (q (EuclideanSpace.finAddEquivProd.symm (x', f x')))) := by
          gcongr
          exact graph_lintegral_le n ℓ q f (closedBall 0 R) 1 measurableSet_closedBall hf _
            (hdm.indicator hBm)
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (Real.sqrt 2 ^ n) *
            ∫⁻ x' in closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ENNReal.ofReal (‖f x' - (c + A x')‖ ^ 2)) := by
          have h12 : Real.sqrt (1 + ((1 : ℝ≥0) : ℝ) ^ 2) = Real.sqrt 2 := by norm_num
          rw [h12]
          gcongr ENNReal.ofReal 2 * (ENNReal.ofReal (Real.sqrt 2 ^ n) * ?_)
          calc ∫⁻ x' in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, B.indicator
                (fun x => ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2))
                (q (EuclideanSpace.finAddEquivProd.symm (x', f x')))
              ≤ ∫⁻ x' in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, (closedBall (0 : EuclideanSpace ℝ (Fin n)) r).indicator
                (fun x' => ENNReal.ofReal (‖f x' - (c + A x')‖ ^ 2)) x' :=
                setLIntegral_mono' measurableSet_closedBall hpt
            _ ≤ ∫⁻ x', (closedBall (0 : EuclideanSpace ℝ (Fin n)) r).indicator
                (fun x' => ENNReal.ofReal (‖f x' - (c + A x')‖ ^ 2)) x' :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ x' in closedBall (0 : EuclideanSpace ℝ (Fin n)) r, ENNReal.ofReal (‖f x' - (c + A x')‖ ^ 2) :=
                lintegral_indicator measurableSet_closedBall _
      _ = ENNReal.ofReal (2 * Real.sqrt 2 ^ n * X) := by
          rw [lintegral_closedBall_ofReal_eq n
              (fun x' => ‖f x' - (c + A x')‖ ^ 2) r hr hφ fun _ _ => sq_nonneg _,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  have hae := ae_mem_supportInDomain V
  have hoff : ∫⁻ x in B \ Γ, ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2) ∂V.weight ≤
      ENNReal.ofReal (h ^ 2 * β) := by
    calc ∫⁻ x in B \ Γ, ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2) ∂V.weight
        ≤ ∫⁻ _ in B \ Γ, ENNReal.ofReal (h ^ 2) ∂V.weight := by
          refine setLIntegral_mono_ae' (hBm.diff hΓm) ?_
          filter_upwards [hae] with x hxV hx
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ infDist_nonneg (hh x ⟨hxV, hx.1⟩) 2)
      _ = ENNReal.ofReal (h ^ 2) * V.weight (B \ Γ) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (h ^ 2) * ENNReal.ofReal β := by
          gcongr
          refine (measure_mono_ae ?_).trans hweight
          filter_upwards [hae] with x hxV hx
          exact ⟨hBR hx.1, hxV, hx.2⟩
      _ = ENNReal.ofReal (h ^ 2 * β) := (ENNReal.ofReal_mul (sq_nonneg h)).symm
  have htot : ∫⁻ x in B, ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2) ∂V.weight ≤
      ENNReal.ofReal (2 * Real.sqrt 2 ^ n * X + h ^ 2 * β) := by
    rw [← lintegral_inter_add_sdiff _ B hΓm, ENNReal.ofReal_add hX0 hhβ]
    exact add_le_add hon hoff
  have hint : ∫ x in B, infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2 ∂V.weight =
      (∫⁻ x in B, ENNReal.ofReal (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2) ∂V.weight).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hd.pow 2).aestronglyMeasurable
  rw [hint]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg hX0 hhβ) htot

private theorem varifold_graph_transfer : ∀ n ℓ : ℕ, 1 ≤ n → ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ), V.isVarifoldOf M θ → ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (R : ℝ), LipschitzOnWith 1 f (closedBall 0 R) → ∃ W : EuclideanSpace ℝ (Fin n) → ℝ, Measurable W ∧ (∀ x, 0 ≤ W x) ∧ (∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ closedBall 0 R → ∀ φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞, ∫⁻ y in q '' graphOver f A, φ y ∂V.weight = ∫⁻ x in A, ENNReal.ofReal (W x) * φ (q (EuclideanSpace.finAddEquivProd.symm (x, f x)))) ∧ (∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ closedBall 0 R → ∀ φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ, Measurable φ → ∫ y in q '' graphOver f A, φ y ∂V.weight = ∫ x in A, W x * φ (q (EuclideanSpace.finAddEquivProd.symm (x, f x)))) ∧ (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball 0 R → W x = Real.sqrt (Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun a b : Fin n => inner ℝ (fderiv ℝ f x (EuclideanSpace.single a (1 : ℝ))) (fderiv ℝ f x (EuclideanSpace.single b (1 : ℝ))))) * M.indicator θ (q (EuclideanSpace.finAddEquivProd.symm (x, f x)))) ∧ ∀ Z : Set (EuclideanSpace ℝ (Fin (n + ℓ))), V.weight Z = 0 → ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ closedBall 0 R → q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈ Z → W x = 0 := by
  intro n ℓ hn U V M θ hVM q f R hf
  obtain ⟨J, hJ⟩ : ∃ J : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x, Real.sqrt (Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun a b : Fin n => inner ℝ (fderiv ℝ f x (EuclideanSpace.single a (1 : ℝ))) (fderiv ℝ f x (EuclideanSpace.single b (1 : ℝ))))) = J x :=
    ⟨_, fun _ => rfl⟩
  have hJ1 : ∀ x, 1 ≤ J x := fun x => by
    rw [← hJ x]
    exact one_le_sqrt_det_one_add_gram (fderiv ℝ f x)
  have hJ0 : ∀ x, 0 ≤ J x := fun x => zero_le_one.trans (hJ1 x)
  obtain ⟨hFA, ⟨Fh, hFh, hFhF⟩, hJm⟩ :=
    graph_measurability n ℓ q f R hf.continuousOn
  simp only [hJ] at hJm
  have harea := fun (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A)
      (hAR : A ⊆ closedBall 0 R) (g : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞) =>
    lintegral_image_graphOver_eq hn q hf hA hAR g
  simp only [hJ] at harea
  have hP5 : ∀ B' : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet B' → B' ⊆ closedBall 0 R →
      volume B' ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (q '' graphOver f B') := by
    intro B' hB' hB'R
    calc volume B' = ∫⁻ _ in B', 1 := (setLIntegral_one B').symm
      _ ≤ ∫⁻ x in B', ENNReal.ofReal (J x) * 1 := setLIntegral_mono' hB' fun x _ => by
          rw [mul_one]
          exact ENNReal.one_le_ofReal.2 (hJ1 x)
      _ = ∫⁻ _ in q '' graphOver f B', 1 ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
          (harea B' hB' hB'R fun _ => 1).symm
      _ = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (q '' graphOver f B') := setLIntegral_one _
  have hP6 : ∀ Y : Set (EuclideanSpace ℝ (Fin (n + ℓ))), (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) Y = 0 →
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ closedBall 0 R → q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∉ Y := by
    intro Y hY
    obtain ⟨Y', hYY', hY'm, hY'0⟩ := exists_measurable_superset_of_null hY
    have hB'm : MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ Fh ⁻¹' Y') :=
      measurableSet_closedBall.inter (hFh hY'm)
    have hB'0 : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ Fh ⁻¹' Y') = 0 := by
      refine le_antisymm ?_ zero_le
      calc volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ∩ Fh ⁻¹' Y')
          ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (q '' graphOver f (closedBall 0 R ∩ Fh ⁻¹' Y')) :=
            hP5 _ hB'm inter_subset_left
        _ ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) Y' := by
            refine measure_mono ?_
            rintro _ ⟨_, ⟨x, ⟨hxB, hxY'⟩, rfl⟩, rfl⟩
            rw [mem_preimage, hFhF x hxB] at hxY'
            exact hxY'
        _ = 0 := hY'0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hB'0] with x hx hxB hxY
    exact hx ⟨hxB, by rw [mem_preimage, hFhF x hxB]; exact hYY' hxY⟩
  obtain ⟨⟨g₂, hg₂m, hg₂0, hg₂⟩, hdens⟩ := weight_density n ℓ U V M θ hVM
  have hstar : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ closedBall 0 R →
      g₂ (Fh x) = M.indicator θ (q (EuclideanSpace.finAddEquivProd.symm (x, f x))) := by
    filter_upwards [hP6 _ (ae_iff.1 hg₂)] with x hx hxB
    rw [hFhF x hxB]
    by_contra h
    exact hx hxB h
  have hWm : Measurable fun x => J x * g₂ (Fh x) := hJm.mul (hg₂m.comp hFh)
  have hW0 : ∀ x, 0 ≤ J x * g₂ (Fh x) := fun x => mul_nonneg (hJ0 x) (hg₂0 _)
  have ha : ∀ A : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet A → A ⊆ closedBall 0 R → ∀ φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞,
      ∫⁻ y in q '' graphOver f A, φ y ∂V.weight =
        ∫⁻ x in A, ENNReal.ofReal (J x * g₂ (Fh x)) * φ (q (EuclideanSpace.finAddEquivProd.symm (x, f x))) := by
    intro A hA hAR φ
    rw [hdens _ (hFA A hA hAR) φ, harea A hA hAR]
    refine setLIntegral_congr_fun_ae hA ?_
    filter_upwards [hstar] with x hx hxA
    rw [hx (hAR hxA), ENNReal.ofReal_mul (hJ0 x), mul_assoc]
  have htr := fun (A : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) (hAR : A ⊆ closedBall 0 R) =>
    transfer_consequences n ℓ V.weight (q '' graphOver f A) A Fh
      (fun x => J x * g₂ (Fh x)) hA hFh hWm hW0 fun φ _ => by
        rw [ha A hA hAR φ]
        exact setLIntegral_congr_fun hA fun x hx => by simp only [hFhF x (hAR hx)]
  refine ⟨fun x => J x * g₂ (Fh x), hWm, hW0, ha, ?_, ?_, ?_⟩
  · intro A hA hAR φ hφ
    rw [(htr A hA hAR).1 φ hφ]
    exact setIntegral_congr_fun hA fun x hx => by simp only [hFhF x (hAR hx)]
  · filter_upwards [hstar] with x hx hxR
    show J x * g₂ (Fh x) = _
    rw [hJ x, hx (ball_subset_closedBall hxR)]
  · intro Z hZ
    filter_upwards [(htr (closedBall 0 R) measurableSet_closedBall subset_rfl).2 Z hZ]
      with x hx hxB hxZ
    exact hx hxB (by rw [hFhF x hxB]; exact hxZ)

private theorem graph_weak_equation : ∀ n ℓ : ℕ, 1 ≤ n → ∀ Kb : ℝ, 0 ≤ Kb → ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ), V.isVarifoldOf M θ → ∀ (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))), V.hasMeanCurvature H → ∀ (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))), AEMeasurable P V.weight → V.toMeasure = V.weight.map (fun x => (x, P x)) → ∀ σ : ℝ, 0 < σ → closedBall 0 σ ⊆ U → ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)), LipschitzOnWith 1 f (closedBall 0 (σ / 2)) → (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (σ / 2), ‖f x‖ ≤ σ / 16) → (∀ x ∈ V.supportInDomain ∩ closedBall 0 σ, infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ σ / 16) → (∀ᵐ x ∂V.weight, ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2), x = q (EuclideanSpace.finAddEquivProd.symm (x', f x')) → DifferentiableAt ℝ f x' → (P x).toSubmodule = Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x' v)))) → ∀ κ E h : ℝ, 0 ≤ κ → κ ≤ 1 → 0 ≤ E → 0 ≤ h → (∀ᵐ x ∂V.weight, x ∈ closedBall 0 σ → 1 ≤ θ x ∧ θ x ≤ 1 + κ) → (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) ((V.supportInDomain ∩ closedBall 0 σ) \ M) = 0 → ∫ x in closedBall 0 σ, ContinuousLinearMap.hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight ≤ E * σ ^ n → V.weight (closedBall 0 (σ / 2) ∩ (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2)))) + (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) (closedBall 0 (σ / 2) ∩ (q '' graphOver f (closedBall 0 (σ / 2)) \ V.supportInDomain)) ≤ ENNReal.ofReal (Kb * E * σ ^ n) → ∫ x in closedBall 0 (σ / 2), ‖H x‖ ∂V.weight ≤ h * σ ^ (n - 1) → (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ C * E * σ ^ n) ∧ ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball 0 (σ / 4) → ∀ M : ℝ, (∀ x, ‖gradient ζ x‖ ≤ M) → ∀ j : Fin ℓ, |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x)| ≤ C * (E + h + κ * Real.sqrt E) * M * σ ^ n := by
  intro n ℓ hn Kb hKb
  obtain ⟨C, hC, hmain⟩ := weighted_energy_weak_equation n ℓ hn (Kb + ℓ + 1)
    (Real.exp ((n : ℝ) / 2) / 2) (by positivity) (by positivity)
  refine ⟨C, hC, ?_⟩
  intro U V M θ hVM H hH P hPm hVP σ hσ hσU q f hf hfb hheight htan κ E h hκ0 hκ1 hE hh hmult hcar htilt
    hbad hHint
  have hVr : V.isRectifiable := ⟨M, θ, hVM⟩
  obtain ⟨W, hWm, -, hWl, hWi, hWae, hWnull⟩ :=
    varifold_graph_transfer n ℓ hn U V M θ hVM q f (σ / 2) hf
  have hEσ : 0 ≤ E * σ ^ n := mul_nonneg hE (pow_nonneg hσ.le n)
  have hhs : ∀ D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ), 0 ≤ ContinuousLinearMap.hilbertSchmidtInner D D := fun D =>
    hilbertSchmidtInner_self_nonneg D
  have hball : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2) := fun x hx =>
    ball_subset_ball (by linarith) hx
  have hfst : ∀ (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin ℓ)),
      (EuclideanSpace.finAddEquivProd (q.symm (q (EuclideanSpace.finAddEquivProd.symm (x, y))))).1 = x :=
    fun x y => by simp
  have hmeasg : ∀ g ζ : EuclideanSpace ℝ (Fin n) → ℝ, Measurable fun x : EuclideanSpace ℝ (Fin (n + ℓ)) =>
      inner ℝ (gradient g (EuclideanSpace.finAddEquivProd (q.symm x)).1)
        (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm x)).1) := by
    intro g ζ
    have hgrad : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, Measurable (gradient u) := fun u => by
      have e : gradient u = fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u x) := rfl
      rw [e]
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
        (measurable_fderiv ℝ u)
    have ha : Measurable fun x : EuclideanSpace ℝ (Fin (n + ℓ)) => (EuclideanSpace.finAddEquivProd (q.symm x)).1 :=
      (continuous_fst.comp
        (EuclideanSpace.finAddEquivProd.continuous.comp q.symm.continuous)).measurable
    exact continuous_inner.measurable2 ((hgrad g).comp ha) ((hgrad ζ).comp ha)
  have hDf : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2), ‖fderiv ℝ f x‖ ≤ 1 := fun x hx => by
    simpa using norm_fderiv_le_of_lipschitzOn ℝ
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall) hf
  have hF : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8),
      q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) := by
    intro x hx
    have hx' : ‖x‖ < 3 * σ / 8 := mem_ball_zero_iff.mp hx
    have hfx : ‖f x‖ ≤ σ / 16 := hfb x (mem_closedBall_zero_iff.mpr (by linarith))
    have h1 : ‖x‖ ^ 2 ≤ (3 * σ / 8) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx'.le 2
    have h2 : ‖f x‖ ^ 2 ≤ (σ / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hfx 2
    have h3 : ‖EuclideanSpace.finAddEquivProd.symm (x, f x)‖ ^ 2 ≤ (σ / 2) ^ 2 := by
      rw [(graph_coordinates n ℓ q).2.1 x (f x)]
      nlinarith
    rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
    nlinarith [norm_nonneg (EuclideanSpace.finAddEquivProd.symm (x, f x))]
  have hFσ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8),
      q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ :=
    fun x hx => closedBall_subset_closedBall (by linarith) (hF x hx)
  have hZ : V.weight
      {y | ¬(y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ → 1 ≤ θ y ∧ θ y ≤ 1 + κ)} = 0 :=
    ae_iff.mp hmult
  have hW1 : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), x ∈ ball 0 (3 * σ / 8) → W x = 0 ∨
      (1 ≤ W x ∧ W x ≤ (1 + κ) * (1 + Real.exp ((n : ℝ) / 2) / 2 * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x))) := by
    filter_upwards [hWae, hWnull _ hZ] with x hxW hxZ hx
    by_cases hW : W x = 0
    · exact Or.inl hW
    refine Or.inr ?_
    have hθ : 1 ≤ θ (q (EuclideanSpace.finAddEquivProd.symm (x, f x))) ∧ θ (q (EuclideanSpace.finAddEquivProd.symm (x, f x))) ≤ 1 + κ := by
      by_contra hcon
      exact hW (hxZ (ball_subset_closedBall (hball x hx)) fun h' => hcon (h' (hFσ x hx)))
    have hJ := And.intro (one_le_sqrt_det_one_add_gram (fderiv ℝ f x))
      (sqrt_det_one_add_gram_le (hDf x (hball x hx)))
    have hJ2 := hJ.2
    rw [hxW (hball x hx)] at hW ⊢
    by_cases hM : q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈ M
    · rw [indicator_of_mem hM]
      refine ⟨by nlinarith [hJ.1, hθ.1], ?_⟩
      rw [mul_comm (1 + κ)]
      exact mul_le_mul hJ2 hθ.2 (by linarith [hθ.1]) (by linarith [hJ.1])
    · rw [indicator_of_notMem hM, mul_zero] at hW
      exact absurd rfl hW
  have hW2 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) ≤
      ENNReal.ofReal ((Kb + ℓ + 1) * E * σ ^ n) := by
    obtain ⟨G, hGsub, hGm, hG0⟩ := exists_measurable_superset_of_null (ae_iff.mp hWae)
    have hSm : MeasurableSet ((ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) \ G) :=
      (measurableSet_ball.inter (hWm (measurableSet_singleton 0))).diff hGm
    have hSsub : (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) \ G ⊆ closedBall 0 (σ / 2) :=
      fun x hx => ball_subset_closedBall (hball x hx.1.1)
    have himage : q '' graphOver f ((ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) \ G) ⊆
        closedBall 0 (σ / 2) ∩ (q '' graphOver f (closedBall 0 (σ / 2)) \ V.supportInDomain) ∪
          (V.supportInDomain ∩ closedBall 0 σ) \ M := by
      rintro _ ⟨_, ⟨x, ⟨⟨hx, hWx⟩, hxG⟩, rfl⟩, rfl⟩
      have hWx' : W x = 0 := hWx
      have hP := fun hc => hxG (hGsub hc)
      simp only [mem_ofPred_eq, imp_false, not_not] at hP
      have hJ1 := one_le_sqrt_det_one_add_gram (fderiv ℝ f x)
      have hnot : q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∉ M := by
        intro hM
        have hpos := hVM.2.1.2.2.1 _ hM
        have h0 := hP (hball x hx)
        rw [hWx', indicator_of_mem hM] at h0
        nlinarith
      by_cases hs : q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈ V.supportInDomain
      · exact Or.inr ⟨⟨hs, hFσ x hx⟩, hnot⟩
      · exact Or.inl ⟨hF x hx, ⟨_, ⟨x, ball_subset_closedBall (hball x hx), rfl⟩, rfl⟩, hs⟩
    calc volume (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0})
        = volume ((ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) \ G) :=
          (measure_sdiff_null hG0).symm
      _ = ∫⁻ _ in (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) \ G, (1 : ℝ≥0∞) :=
          (setLIntegral_one _).symm
      _ ≤ ∫⁻ x in (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) \ G,
            ENNReal.ofReal (Real.sqrt (Matrix.det ((1 : Matrix (Fin n) (Fin n) ℝ) +
              Matrix.of fun a b : Fin n => inner ℝ (fderiv ℝ f x (EuclideanSpace.single a (1 : ℝ)))
                (fderiv ℝ f x (EuclideanSpace.single b (1 : ℝ)))))) * 1 := by
          refine lintegral_mono fun x => ?_
          rw [mul_one]
          exact ENNReal.one_le_ofReal.mpr
            (one_le_sqrt_det_one_add_gram (fderiv ℝ f x))
      _ = ∫⁻ _ in q '' graphOver f ((ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) \ G), (1 : ℝ≥0∞)
            ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) :=
          (lintegral_image_graphOver_eq hn q hf hSm hSsub fun _ => 1).symm
      _ = (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
            (q '' graphOver f ((ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8) ∩ {x | W x = 0}) \ G)) :=
          setLIntegral_one _
      _ ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
            (closedBall 0 (σ / 2) ∩ (q '' graphOver f (closedBall 0 (σ / 2)) \ V.supportInDomain) ∪
              (V.supportInDomain ∩ closedBall 0 σ) \ M) := measure_mono himage
      _ ≤ (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
            (closedBall 0 (σ / 2) ∩ (q '' graphOver f (closedBall 0 (σ / 2)) \ V.supportInDomain)) +
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) ((V.supportInDomain ∩ closedBall 0 σ) \ M) :=
          measure_union_le _ _
      _ ≤ V.weight (closedBall 0 (σ / 2) ∩ (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2)))) +
          (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
            (closedBall 0 (σ / 2) ∩ (q '' graphOver f (closedBall 0 (σ / 2)) \ V.supportInDomain)) := by
          rw [hcar, add_zero]
          exact le_add_self
      _ ≤ ENNReal.ofReal (Kb * E * σ ^ n) := hbad
      _ ≤ ENNReal.ofReal ((Kb + ℓ + 1) * E * σ ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) hEσ]
  have hW3 : ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * W x) ≤
      ENNReal.ofReal ((Kb + ℓ + 1) * E * σ ^ n) := by
    have hint : IntegrableOn
        (fun x => ContinuousLinearMap.hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ((P x).starProjection - (rotatedPlane q).starProjection))
        (closedBall 0 σ) V.weight :=
      (integrableOn_toMeasure_iff_of_eq_map hPm hVP (fun z : EuclideanSpace ℝ (Fin (n + ℓ)) ×
          Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))) =>
        (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
          (z.2.starProjection - (rotatedPlane q).starProjection)) _).1
        (integrableOn_hilbertSchmidtInner_tilt V (isCompact_closedBall 0 σ) hσU (rotatedPlane q))
    obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ≥0∞, φ = (q '' graphOver f (ball 0 (σ / 2))).indicator
        fun y => ENNReal.ofReal
          (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f (EuclideanSpace.finAddEquivProd (q.symm y)).1) (fderiv ℝ f (EuclideanSpace.finAddEquivProd (q.symm y)).1)) :=
      ⟨_, rfl⟩
    have hφF : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2),
        φ (q (EuclideanSpace.finAddEquivProd.symm (x, f x))) = ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) := by
      intro x hx
      have hmem : q (EuclideanSpace.finAddEquivProd.symm (x, f x)) ∈ q '' graphOver f (ball 0 (σ / 2)) :=
        ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hφ, indicator_of_mem hmem, hfst]
    have hφle : ∀ᵐ y ∂V.weight, φ y ≤ ENNReal.ofReal (((ℓ : ℝ) + 1 / 2) *
        ContinuousLinearMap.hilbertSchmidtInner ((P y).starProjection - (rotatedPlane q).starProjection) ((P y).starProjection - (rotatedPlane q).starProjection)) := by
      filter_upwards [htan] with y hy
      by_cases hyG : y ∈ q '' graphOver f (ball 0 (σ / 2))
      · obtain ⟨_, ⟨x', hx', rfl⟩, rfl⟩ := hyG
        rw [hφF x' hx']
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hd : DifferentiableAt ℝ f x'
        · rw [Grassmannian.starProjection]
          simp only [hy x' hx' rfl hd]
          exact hilbertSchmidtInner_self_le_graphPlane_tilt q (fderiv ℝ f x') (hDf x' hx')
        · rw [fderiv_zero_of_not_differentiableAt hd]
          have h0 : ContinuousLinearMap.hilbertSchmidtInner (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) = 0 := by simp [ContinuousLinearMap.hilbertSchmidtInner]
          rw [h0]
          exact mul_nonneg (by positivity) (hilbertSchmidtInner_self_nonneg _)
      · rw [hφ, indicator_of_notMem hyG]
        exact zero_le
    have hsub : q '' graphOver f (ball 0 (3 * σ / 8)) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hFσ x hx
    calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8), ENNReal.ofReal (ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) * W x)
        = ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8),
            ENNReal.ofReal (W x) * φ (q (EuclideanSpace.finAddEquivProd.symm (x, f x))) := by
          refine setLIntegral_congr_fun measurableSet_ball fun x hx => ?_
          rw [hφF x (hball x hx), ENNReal.ofReal_mul (hhs _), mul_comm]
      _ = ∫⁻ y in q '' graphOver f (ball 0 (3 * σ / 8)), φ y ∂V.weight :=
          (hWl _ measurableSet_ball
            (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) φ).symm
      _ ≤ ∫⁻ y in q '' graphOver f (ball 0 (3 * σ / 8)), ENNReal.ofReal (((ℓ : ℝ) + 1 / 2) *
            ContinuousLinearMap.hilbertSchmidtInner ((P y).starProjection - (rotatedPlane q).starProjection) ((P y).starProjection - (rotatedPlane q).starProjection)) ∂V.weight :=
          lintegral_mono_ae (ae_restrict_of_ae hφle)
      _ ≤ ∫⁻ y in closedBall 0 σ, ENNReal.ofReal (((ℓ : ℝ) + 1 / 2) *
            ContinuousLinearMap.hilbertSchmidtInner ((P y).starProjection - (rotatedPlane q).starProjection) ((P y).starProjection - (rotatedPlane q).starProjection)) ∂V.weight :=
          lintegral_mono_set hsub
      _ = ENNReal.ofReal (∫ y in closedBall 0 σ, ((ℓ : ℝ) + 1 / 2) *
            ContinuousLinearMap.hilbertSchmidtInner ((P y).starProjection - (rotatedPlane q).starProjection) ((P y).starProjection - (rotatedPlane q).starProjection) ∂V.weight) :=
          (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (ae_of_all _ fun y =>
            mul_nonneg (by positivity) (hilbertSchmidtInner_self_nonneg _))).symm
      _ ≤ ENNReal.ofReal ((Kb + ℓ + 1) * E * σ ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [integral_const_mul]
          have := mul_le_mul_of_nonneg_left htilt (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) + 1 / 2)
          nlinarith [mul_nonneg hKb hEσ]
  have hW4 : ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ → tsupport ζ ⊆ ball 0 (σ / 4) →
      ∀ M : ℝ, (∀ x, ‖gradient ζ x‖ ≤ M) → ∀ j : Fin ℓ,
      |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x| ≤
        (Kb + ℓ + 1) * (E + h) * M * σ ^ n := by
    intro ζ hζ hζc hζt M hM j
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have htan' := ae_toMeasure_of_ae_weight hPm hVP (p := fun z => ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2),
        z.1 = q (EuclideanSpace.finAddEquivProd.symm (x', f x')) → DifferentiableAt ℝ f x' →
          z.2.toSubmodule = Submodule.span ℝ (Set.range fun v =>
            q (EuclideanSpace.finAddEquivProd.symm (v, fderiv ℝ f x' v)))) htan
    have hest := abs_setIntegral_inner_gradient_graph_le hn hVr hH hσ hσU q hf hfb hheight
      htan' hζ hζt hM j
    rw [setIntegral_toMeasure_eq_of_eq_map hPm hVP (fun z : EuclideanSpace ℝ (Fin (n + ℓ)) ×
        Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))) =>
      (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
        (z.2.starProjection - (rotatedPlane q).starProjection)) measurableSet_closedBall] at hest
    have htr : ∫ x in q '' graphOver f (ball 0 (σ / 4)), inner ℝ
          (gradient (fun y => f y j) (EuclideanSpace.finAddEquivProd (q.symm x)).1)
          (gradient ζ (EuclideanSpace.finAddEquivProd (q.symm x)).1) ∂V.weight =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4),
          inner ℝ (gradient (fun y => f y j) x) (gradient ζ x) * W x :=
      (hWi _ measurableSet_ball
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) _
        (hmeasg (fun y => f y j) ζ)).trans
        (by simp only [hfst, mul_comm (W _)])
    have hbad' : (V.weight (closedBall 0 (σ / 2) ∩
        (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2))))).toReal ≤ Kb * E * σ ^ n :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (le_self_add.trans hbad)
    have hσn : σ * σ ^ (n - 1) = σ ^ n := by
      rw [← pow_succ']
      congr 1
      omega
    rw [htr] at hest
    calc _ ≤ _ := hest
      _ ≤ M * (Kb * E * σ ^ n) + M * (E * σ ^ n) + M * (σ / 4) * (h * σ ^ (n - 1)) := by
          gcongr
      _ = M * σ ^ n * (Kb * E + E + h / 4) := by
          rw [show M * (σ / 4) * (h * σ ^ (n - 1)) = M * h / 4 * (σ * σ ^ (n - 1)) by ring, hσn]
          ring
      _ ≤ M * σ ^ n * ((Kb + ℓ + 1) * (E + h)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hM0 (pow_nonneg hσ.le n))
          nlinarith [mul_nonneg hKb hh, mul_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) hE,
            mul_nonneg (Nat.cast_nonneg ℓ : (0 : ℝ) ≤ ℓ) hh]
      _ = (Kb + ℓ + 1) * (E + h) * M * σ ^ n := by ring
  obtain ⟨hE16, hweak⟩ := hmain σ κ E h f W hσ hκ0 hκ1 hE hh hf hWm hW1 hW2 hW3
  exact ⟨hE16, fun ζ hζ hζc hζt M hM j => hweak ζ hζ hζc hζt M hM j (hW4 ζ hζ hζc hζt M hM j)⟩

private theorem decay_tilt_estimate_one
    (ℓ : ℕ)
    (p : ℝ)
    (hp1 : 1 ≤ p)
    (hhs0 : ∀ {m k : ℕ} (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)), 0 ≤ A.hilbertSchmidtInner A)
    (hhs_sub : ∀ {m k : ℕ} (B A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)),
        (B - A).hilbertSchmidtInner (B - A) ≤ 2 * B.hilbertSchmidtInner B + 2 * A.hilbertSchmidtInner A)
    (CP : ℝ)
    (CG : ℝ)
    (hCG : 0 < CG)
    (CW : ℝ)
    (hCW : 0 < CW)
    (C6' : ℝ)
    (hC6' : 0 < C6')
    (C21' : ℝ)
    (hC21' : 0 < C21')
    (ω : ℝ)
    (hω : 0 < ω)
    (K1 : ℝ)
    (hK1def : K1 = 16 * (CutoffProfile.derivBound * (8 / 3)) ^ 2)
    (hK1 : 0 ≤ K1)
    (cω : ℝ)
    (hcω : 0 < cω)
    (C9 : ℝ)
    (hC9 : 0 < C9)
    (C12 : ℝ)
    (C14 : ℝ)
    (X : ℝ)
    (hX : 0 < X)
    (C17 : ℝ)
    (hC17def : C17 = √(CG * C9) + √(CW + C12 ^ 2))
    (hC17 : 0 ≤ C17)
    (C18 : ℝ)
    (hC18def : C18 = 2 * C17 + 4 * C6' / ω)
    (hC18 : 0 ≤ C18)
    (C19 : ℝ)
    (hC19def : C19 = C21' * (X + cω) + 2 * K1 * X + 2 * C18 * cω)
    (t : ℝ)
    (ht : 0 < t)
    (δ : ℝ)
    (hδ : 0 < δ)
    (hCPδ : CP * δ ≤ 1 / 2)
    (hsδt : √δ ≤ t * (16 * t) ^ 2)
    (σ : ℝ)
    (hσ : 0 < σ)
    (d : ℝ)
    (hdC14 : C14 * d ≤ 1 / 32)
    (ε : ℝ)
    (hε1 : ε < 1)
    (k : ℝ)
    (hk0 : 0 ≤ k)
    (E0 : ℝ)
    (hE0nn : 0 ≤ E0)
    (hE01 : E0 ≤ 1)
    (hksq : k ≤ √δ * √E0)
    (hE0pos : 0 < E0)
    (c : EuclideanSpace ℝ (Fin ℓ))
    (hcτ : ‖c‖ ≤ t * σ)
    (htσ : t * σ ≤ σ / 128)
    (r : ℝ)
    (hrdef : r = 16 * t * (σ / 4))
    (hr : 0 < r)
    (hrσ : r ≤ σ / 32)
    (Q : ℝ)
    (hrpow : ∀ (r s q : ℝ),
        0 < r → r ≤ s → 0 < q → q ≤ p → (2 * (ω * r ^ 1)) ^ (1 - q / p) * s ^ (q * (((1 : ℕ) : ℝ) - p) / p) ≤ cω * r ^ (((1 : ℕ) : ℝ) - q))
    (U : Set (EuclideanSpace ℝ (Fin (1 + ℓ))))
    (V : Varifold 1 U)
    (H : EuclideanSpace ℝ (Fin (1 + ℓ)) → EuclideanSpace ℝ (Fin (1 + ℓ)))
    (hGMC : V.hasMeanCurvature H)
    (hLow2 : ∀ y ∈ V.supportInDomain,
        ‖y‖ ≤ σ → ∀ (s : ℝ), 0 < s → s ≤ σ → ENNReal.ofReal ((1 - CP * δ) * (ω * s ^ 1)) ≤ V.weight (closedBall y s))
    (q : EuclideanSpace ℝ (Fin (1 + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (1 + ℓ)))
    (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin ℓ))
    (hfLip : LipschitzOnWith 1 f (closedBall 0 (σ / 2)))
    (hHol1 : ∀ (z : EuclideanSpace ℝ (Fin (1 + ℓ))) (s m : ℝ),
        0 ≤ m →
          closedBall z s ⊆ closedBall 0 σ →
            V.weight (closedBall z s) ≤ ENNReal.ofReal m →
              ∫ (x : EuclideanSpace ℝ (Fin (1 + ℓ))) in closedBall z s, ‖H x‖ ∂V.weight ≤
                m ^ (1 - 1 / p) * σ ^ (1 * (((1 : ℕ) : ℝ) - p) / p) * k)
    (hint38 : IntegrableOn (fun x ↦ (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) (ball 0 (3 * σ / 8)) volume)
    (hDf : ∀ s ≤ 3 * σ / 8,
        ∫ (x : EuclideanSpace ℝ (Fin 1)) in ball 0 s, (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x) ≤ CW * E0 * σ ^ 1)
    (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (h19 : ∀ (e : ℝ),
        0 < e →
          e ≤ 1 / 4 →
            ∫ (x : EuclideanSpace ℝ (Fin 1)) in ball 0 (e * (σ / 4)), ‖f x - (c + A x)‖ ^ 2 ≤
              CG * (ε + e ^ (1 + 4)) * (C9 * E0) * (σ / 4) ^ (1 + 2))
    (hAnn : 0 ≤ √(A.hilbertSchmidtInner A))
    (hA' : √(A.hilbertSchmidtInner A) ≤ C12 * √E0)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin (1 + ℓ))))
    (hSdim : Module.finrank ℝ ↥S = 1)
    (hSdef : S = Submodule.span ℝ (range fun v ↦ q (EuclideanSpace.finAddEquivProd.symm (v, A v))))
    (hbad1 : V.weight (closedBall 0 (σ / 2) ∩ (V.supportInDomain \ ⇑q '' graphOver f (closedBall 0 (σ / 2)))) ≤
        ENNReal.ofReal (C6' * E0 * σ ^ 1))
    (h20a : Q ≤ X * (16 * t) ^ 2 * E0 * r ^ (1 + 2))
    (τ : EuclideanSpace ℝ (Fin (1 + ℓ)))
    (hτc : ‖τ‖ = ‖c‖)
    (hτ : ‖τ‖ ≤ t * σ)
    (hBτr : closedBall τ r ⊆ closedBall 0 (σ / 2))
    (hBτσ : closedBall τ r ⊆ closedBall 0 σ)
    (hBτrU : closedBall τ r ⊆ U)
    (hμτ : V.weight (closedBall τ r) ≤ ENNReal.ofReal (2 * (ω * r ^ 1)))
    (hheight : ∀ x ∈ V.supportInDomain ∩ closedBall τ r, infDist (x - τ) ↑S ≤ C14 * d * σ)
    (hQdef : Q = ∫ (x : EuclideanSpace ℝ (Fin (1 + ℓ))) in closedBall τ r, infDist (x - τ) ↑S ^ 2 ∂V.weight)
    (hτdef : τ = q (EuclideanSpace.finAddEquivProd.symm (0, c))) :
    V.tiltExcess τ (r / 2) ⟨S, hSdim⟩ ≤ ENNReal.ofReal (C19 * (16 * t) ^ 2 * E0) := by
  subst hτdef
  set τ : EuclideanSpace ℝ (Fin (1 + ℓ)) :=
    q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin 1)), c)) with hτdef
  have hwLip := (hfLip.mono (closedBall_subset_closedBall (by linarith only [hσ]) :
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16) ⊆ closedBall 0 (σ / 2))).sub
    ((LipschitzWith.const c).add A.lipschitzWith).lipschitzOnWith
  have hsup1 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16), ‖f x - (c + A x)‖ ≤
      Real.sqrt ((2 * (σ / 16))⁻¹ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16), ‖f y - (c + A y)‖ ^ 2) +
      Real.sqrt (2 * (σ / 16) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16),
        ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ (fun x => f x - (c + A x)) y) (fderiv ℝ (fun x => f x - (c + A x)) y)) :=
    one_dim_sup_le ℓ (fun x => f x - (c + A x)) (σ / 16) _ (by positivity) hwLip
  have hw2 : ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16), ‖f y - (c + A y)‖ ^ 2 ≤
      CG * (ε + (1 / 4) ^ (1 + 4)) * (C9 * E0) * (σ / 4) ^ (1 + 2) := by
    have h := h19 (1 / 4) (by norm_num) le_rfl
    rwa [show (1 : ℝ) / 4 * (σ / 4) = σ / 16 by ring] at h
  have hDw : ∀ y, ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ (fun x => f x - (c + A x)) y) (fderiv ℝ (fun x => f x - (c + A x)) y) ≤
      2 * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f y) (fderiv ℝ f y) + 2 * ContinuousLinearMap.hilbertSchmidtInner A A := by
    intro y
    have hlam : DifferentiableAt ℝ (fun x => c + A x) y :=
      (differentiableAt_const c).add A.differentiableAt
    by_cases hfy : DifferentiableAt ℝ f y
    · rw [fderiv_fun_sub hfy hlam, fderiv_const_add, ContinuousLinearMap.fderiv]
      exact hhs_sub _ _
    · have hw : ¬ DifferentiableAt ℝ (fun x => f x - (c + A x)) y := fun hw =>
        hfy (by simpa using hw.add hlam)
      rw [fderiv_zero_of_not_differentiableAt hw]
      have h0 : ContinuousLinearMap.hilbertSchmidtInner (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)) = 0 := by simp [ContinuousLinearMap.hilbertSchmidtInner]
      rw [h0]
      have := hhs0 (fderiv ℝ f y)
      have := hhs0 A
      positivity
  have hvol : volume (ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16)) = ENNReal.ofReal (2 * (σ / 16)) := by
    rw [EuclideanSpace.volume_ball (Fin 1) 0 (σ / 16)]
    simp only [Fintype.card_fin, pow_one, Nat.cast_one]
    have hΓ : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    rw [hΓ, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp
  have hIf : IntegrableOn (fun y => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f y) (fderiv ℝ f y)) (ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16)) :=
    hint38.mono_set (ball_subset_ball (by linarith only [hσ]))
  have hIc : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) => 2 * ContinuousLinearMap.hilbertSchmidtInner A A) (ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16)) :=
    integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top)
  have hDwI : ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ (fun x => f x - (c + A x)) y) (fderiv ℝ (fun x => f x - (c + A x)) y) ≤
      2 * (CW * E0 * σ ^ 1) + 2 * ContinuousLinearMap.hilbertSchmidtInner A A * (2 * (σ / 16)) := by
    calc ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ (fun x => f x - (c + A x)) y) (fderiv ℝ (fun x => f x - (c + A x)) y)
        ≤ ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16), (2 * ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f y) (fderiv ℝ f y) + 2 * ContinuousLinearMap.hilbertSchmidtInner A A) :=
          integral_mono_of_nonneg (ae_of_all _ fun y => hhs0 _) ((hIf.const_mul 2).add hIc)
            (ae_of_all _ hDw)
      _ = 2 * (∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f y) (fderiv ℝ f y)) +
            2 * ContinuousLinearMap.hilbertSchmidtInner A A * (2 * (σ / 16)) := by
          rw [integral_add (hIf.const_mul 2) hIc, integral_const_mul, setIntegral_const,
            measureReal_def, hvol, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
          ring
      _ ≤ 2 * (CW * E0 * σ ^ 1) + 2 * ContinuousLinearMap.hilbertSchmidtInner A A * (2 * (σ / 16)) := by
          gcongr
          exact hDf _ (by linarith only [hσ])
  have hAsq : ContinuousLinearMap.hilbertSchmidtInner A A ≤ C12 ^ 2 * E0 := by
    rw [show ContinuousLinearMap.hilbertSchmidtInner A A = Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ^ 2 from (Real.sq_sqrt (hhs0 A)).symm]
    calc Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ^ 2 ≤ (C12 * Real.sqrt E0) ^ 2 := pow_le_pow_left₀ hAnn hA' 2
      _ = C12 ^ 2 * E0 := by rw [mul_pow, Real.sq_sqrt hE0nn]
  have hsupb : ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16),
      ‖f x' - (c + A x')‖ ≤ C17 * σ * Real.sqrt E0 := by
    intro x' hx'
    refine (hsup1 x' hx').trans ?_
    have hs1 : Real.sqrt ((2 * (σ / 16))⁻¹ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16),
        ‖f y - (c + A y)‖ ^ 2) ≤ Real.sqrt (CG * C9) * σ * Real.sqrt E0 := by
      have e : Real.sqrt (CG * C9 * σ ^ 2 * E0) = Real.sqrt (CG * C9) * σ * Real.sqrt E0 := by
        rw [Real.sqrt_mul' _ hE0nn, Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
      rw [← e]
      apply Real.sqrt_le_sqrt
      calc (2 * (σ / 16))⁻¹ * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16), ‖f y - (c + A y)‖ ^ 2
          ≤ (2 * (σ / 16))⁻¹ * (CG * (ε + (1 / 4) ^ (1 + 4)) * (C9 * E0) * (σ / 4) ^ (1 + 2)) := by
            gcongr
        _ = CG * C9 * σ ^ 2 * E0 * ((ε + 1 / 1024) / 8) := by field_simp; ring
        _ ≤ CG * C9 * σ ^ 2 * E0 * 1 := by gcongr; linarith only [hε1]
        _ = CG * C9 * σ ^ 2 * E0 := mul_one _
    have hs2 : Real.sqrt (2 * (σ / 16) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16),
        ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ (fun x => f x - (c + A x)) y) (fderiv ℝ (fun x => f x - (c + A x)) y)) ≤
        Real.sqrt (CW + C12 ^ 2) * σ * Real.sqrt E0 := by
      have e : Real.sqrt ((CW + C12 ^ 2) * σ ^ 2 * E0) =
          Real.sqrt (CW + C12 ^ 2) * σ * Real.sqrt E0 := by
        rw [Real.sqrt_mul' _ hE0nn, Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]
      rw [← e]
      apply Real.sqrt_le_sqrt
      calc 2 * (σ / 16) * ∫ y in ball (0 : EuclideanSpace ℝ (Fin 1)) (σ / 16),
            ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ (fun x => f x - (c + A x)) y) (fderiv ℝ (fun x => f x - (c + A x)) y)
          ≤ 2 * (σ / 16) * (2 * (CW * E0 * σ ^ 1) + 2 * (C12 ^ 2 * E0) * (2 * (σ / 16))) := by
            gcongr
            exact hDwI.trans (by gcongr)
        _ = (CW / 4 + C12 ^ 2 / 32) * σ ^ 2 * E0 := by ring
        _ ≤ (CW + C12 ^ 2) * σ ^ 2 * E0 := by
            gcongr <;> linarith only [hCW, sq_nonneg C12]
    calc _ ≤ Real.sqrt (CG * C9) * σ * Real.sqrt E0 +
          Real.sqrt (CW + C12 ^ 2) * σ * Real.sqrt E0 := add_le_add hs1 hs2
      _ = C17 * σ * Real.sqrt E0 := by rw [hC17def]; ring
  set κ : ℝ := (1 - CP * δ) * ω with hκdef
  clear_value κ
  have hκω : ω / 2 ≤ κ := by
    rw [hκdef]
    calc ω / 2 = (1 / 2) * ω := by ring
      _ ≤ (1 - CP * δ) * ω := mul_le_mul_of_nonneg_right (by linarith only [hCPδ]) hω.le
  have hκ : 0 < κ := lt_of_lt_of_le (by positivity) hκω
  have hlowκ : ∀ x ∈ V.supportInDomain ∩ closedBall τ r, ∀ s : ℝ, 0 < s → s ≤ σ / 64 →
      ENNReal.ofReal (κ * s) ≤ V.weight (closedBall x s) := by
    intro x hx s hs hs'
    have h1 := hLow2 x hx.1 (mem_closedBall_zero_iff.1 (hBτσ hx.2)) s hs
      (by linarith only [hs', hσ])
    rw [pow_one] at h1
    calc ENNReal.ofReal (κ * s) = ENNReal.ofReal ((1 - CP * δ) * (ω * s)) := by
          rw [hκdef, mul_assoc]
      _ ≤ V.weight (closedBall x s) := h1
  have hheight2 : ∀ x ∈ V.supportInDomain ∩ closedBall τ r,
      infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (1 + ℓ)))) ≤ 2 * (σ / 64) := by
    intro x hx
    refine (hheight x hx).trans ?_
    have := mul_le_mul_of_nonneg_right hdC14 hσ.le
    linarith only [this]
  have hHS : ∀ x ∈ V.supportInDomain ∩ closedBall τ r, infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (1 + ℓ)))) ≤
      max (2 * (C17 * σ * Real.sqrt E0)) (2 * (C6' * E0 * σ ^ 1) / κ) :=
    by
      have := graph_height_sup 1 ℓ U V q f c A (σ / 2) (σ / 16) r (σ / 64)
        (C17 * σ * Real.sqrt E0) (C6' * E0 * σ ^ 1) κ (by positivity) hκ
        (by linarith only [hrσ, hσ]) (by linarith only [hcτ, htσ, hrσ, hσ]) hsupb hbad1 hlowκ
        (by rw [← hSdef]; exact hheight2)
      rwa [← hSdef] at this
  have hE0s : E0 ≤ Real.sqrt E0 := by
    calc E0 = Real.sqrt E0 * Real.sqrt E0 := (Real.mul_self_sqrt hE0nn).symm
      _ ≤ Real.sqrt E0 * 1 := by gcongr; exact Real.sqrt_le_one.2 hE01
      _ = Real.sqrt E0 := mul_one _
  have hhstar : ∀ x ∈ V.supportInDomain ∩ closedBall τ r,
      infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (1 + ℓ)))) ≤ C18 * σ * Real.sqrt E0 := by
    intro x hx
    refine (hHS x hx).trans (max_le ?_ ?_)
    · rw [hC18def]
      have : 0 ≤ 4 * C6' / ω * σ * Real.sqrt E0 := by positivity
      linarith only [this]
    · calc 2 * (C6' * E0 * σ ^ 1) / κ ≤ 2 * (C6' * E0 * σ ^ 1) / (ω / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hκω
        _ = 4 * C6' / ω * σ * E0 := by field_simp; ring
        _ ≤ 4 * C6' / ω * σ * Real.sqrt E0 := by gcongr
        _ ≤ C18 * σ * Real.sqrt E0 := by
            gcongr
            rw [hC18def]; linarith only [hC17]
  have hLA : ∫ z in closedBall τ (r / 2) ×ˢ
        (univ : Set (Grassmannian 1 (EuclideanSpace ℝ (Fin (1 + ℓ))))),
      (z.2.starProjection - S.starProjection).hilbertSchmidtInner
        (z.2.starProjection - S.starProjection) ∂V.toMeasure ≤
      K1 * (r ^ 2)⁻¹ * Q + 4 * (C18 * σ * Real.sqrt E0) * ∫ x in closedBall τ r, ‖H x‖ ∂V.weight := by
    rw [hQdef, hK1def]
    exact integral_tilt_le_height_add_l1_meanCurvature hGMC hr hBτrU ⟨S, hSdim⟩ hhstar
  have hHτ : ∫ x in closedBall τ r, ‖H x‖ ∂V.weight ≤ cω * k := by
    have h1 := hHol1 τ r (2 * (ω * r ^ 1)) (by positivity) hBτσ hμτ
    have h2 := hrpow r σ 1 hr (by linarith only [hrσ, hσ]) one_pos hp1
    have h3 : r ^ (((1 : ℕ) : ℝ) - 1) = 1 := by norm_num
    calc ∫ x in closedBall τ r, ‖H x‖ ∂V.weight
        ≤ (2 * (ω * r ^ 1)) ^ (1 - 1 / p) * σ ^ (1 * (((1 : ℕ) : ℝ) - p) / p) * k := h1
      _ ≤ cω * r ^ (((1 : ℕ) : ℝ) - 1) * k := mul_le_mul_of_nonneg_right h2 hk0
      _ = cω * k := by rw [h3, mul_one]
  have hBτr2U : closedBall τ (r / 2) ⊆ U :=
    (closedBall_subset_closedBall (by linarith only [hr])).trans hBτrU
  have hE : V.tiltExcess τ (r / 2) ⟨S, hSdim⟩ ≤
      ENNReal.ofReal ((r / 2)⁻¹ * (K1 * (r ^ 2)⁻¹ * Q + 4 * (C18 * σ * Real.sqrt E0) * (cω * k))) := by
    rw [tiltExcess_eq_ofReal_integral V (by positivity) hBτr2U ⟨S, hSdim⟩, pow_one]
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    exact hLA.trans (by gcongr)
  have hT1 : (r / 2)⁻¹ * (K1 * (r ^ 2)⁻¹ * Q) ≤ 2 * K1 * X * (16 * t) ^ 2 * E0 := by
    have hQ3 : Q ≤ X * (16 * t) ^ 2 * E0 * r ^ 3 := h20a
    rw [show (r / 2)⁻¹ * (K1 * (r ^ 2)⁻¹ * Q) = 2 * K1 * (Q / r ^ 3) by field_simp,
      show 2 * K1 * X * (16 * t) ^ 2 * E0 = 2 * K1 * (X * (16 * t) ^ 2 * E0) by ring]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    exact hQ3
  have hT2 : (r / 2)⁻¹ * (4 * (C18 * σ * Real.sqrt E0) * (cω * k)) ≤
      2 * C18 * cω * (16 * t) ^ 2 * E0 := by
    calc (r / 2)⁻¹ * (4 * (C18 * σ * Real.sqrt E0) * (cω * k))
        ≤ (r / 2)⁻¹ * (4 * (C18 * σ * Real.sqrt E0) * (cω * (Real.sqrt δ * Real.sqrt E0))) := by
          gcongr
      _ = 2 * C18 * cω * (Real.sqrt δ / t) * (Real.sqrt E0 * Real.sqrt E0) := by
          rw [hrdef]; field_simp; ring
      _ = 2 * C18 * cω * (Real.sqrt δ / t) * E0 := by rw [Real.mul_self_sqrt hE0nn]
      _ ≤ 2 * C18 * cω * (16 * t) ^ 2 * E0 := by
          gcongr
          rw [div_le_iff₀ ht]
          calc Real.sqrt δ ≤ t * (16 * t) ^ 2 := hsδt
            _ = (16 * t) ^ 2 * t := by ring
  refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
  calc (r / 2)⁻¹ * (K1 * (r ^ 2)⁻¹ * Q + 4 * (C18 * σ * Real.sqrt E0) * (cω * k))
    _ = (r / 2)⁻¹ * (K1 * (r ^ 2)⁻¹ * Q) +
        (r / 2)⁻¹ * (4 * (C18 * σ * Real.sqrt E0) * (cω * k)) := mul_add _ _ _
    _ ≤ 2 * K1 * X * (16 * t) ^ 2 * E0 + 2 * C18 * cω * (16 * t) ^ 2 * E0 := add_le_add hT1 hT2
    _ = (2 * K1 * X + 2 * C18 * cω) * (16 * t) ^ 2 * E0 := by ring
    _ ≤ C19 * (16 * t) ^ 2 * E0 := by
        gcongr
        rw [hC19def]
        have : 0 ≤ C21' * (X + cω) := by positivity
        linarith only [this]

private theorem decay_tilt_estimate
    (n ℓ : ℕ)
    (hn : 1 ≤ n)
    (p : ℝ)
    (hp : (n : ℝ) < p)
    (hn1 : 1 ≤ (n : ℝ))
    (hp1 : 1 ≤ p)
    (hhs0 : ∀ {m k : ℕ} (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)), 0 ≤ A.hilbertSchmidtInner A)
    (hhs_sub : ∀ {m k : ℕ} (B A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)),
        (B - A).hilbertSchmidtInner (B - A) ≤ 2 * B.hilbertSchmidtInner B + 2 * A.hilbertSchmidtInner A)
    (CR : ℝ)
    (CP : ℝ)
    (β6 : ℝ)
    (C21 : ℝ)
    (hTEH : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] {U : Set E} (V : Varifold n U) (H : E → E),
        V.hasMeanCurvature H →
          ∀ (ξ : E) (ρ : ℝ),
            0 < ρ →
              closedBall ξ ρ ⊆ U →
                ∀ (T : Grassmannian n E),
                  V.tiltExcess ξ (ρ / 2) T ≤
                    ENNReal.ofReal
                        (C21 * (ρ ^ n)⁻¹ *
                          ∫ (x : E) in closedBall ξ ρ, (infDist (x - ξ) ↑T.toSubmodule / ρ) ^ 2 ∂V.weight) +
                      ENNReal.ofReal (C21 * ρ ^ (2 - (n : ℝ))) * ∫⁻ (x : E) in closedBall ξ ρ, ‖H x‖ₑ ^ 2 ∂V.weight)
    (CG : ℝ)
    (hCG : 0 < CG)
    (CW : ℝ)
    (hCW : 0 < CW)
    (C6' : ℝ)
    (hC6' : 0 < C6')
    (C21' : ℝ)
    (hC21'def : C21' = max C21 1)
    (hC21' : 0 < C21')
    (ω : ℝ)
    (hωdef : ω = euclideanUnitBallVolume n)
    (hω : 0 < ω)
    (K1 : ℝ)
    (hK1def : K1 = 16 * (CutoffProfile.derivBound * (8 / 3)) ^ 2)
    (hK1 : 0 ≤ K1)
    (cω : ℝ)
    (hcω : 0 < cω)
    (hrpow : ∀ (r s q : ℝ),
        0 < r → r ≤ s → 0 < q → q ≤ p → (2 * (ω * r ^ n)) ^ (1 - q / p) * s ^ (q * ((n : ℝ) - p) / p) ≤ cω * r ^ ((n : ℝ) - q))
    (C9 : ℝ)
    (hC9def : C9 = 4 ^ n * CW)
    (hC9 : 0 < C9)
    (C8 : ℝ)
    (C12 : ℝ)
    (C14 : ℝ)
    (X : ℝ)
    (hXdef : X = 4 * √2 ^ n * CG * C9 + C14 ^ 2 * C6')
    (hX : 0 < X)
    (C17 : ℝ)
    (hC17def : C17 = √(CG * C9) + √(CW + C12 ^ 2))
    (hC17 : 0 ≤ C17)
    (C18 : ℝ)
    (hC18def : C18 = 2 * C17 + 4 * C6' / ω)
    (hC18 : 0 ≤ C18)
    (C19 : ℝ)
    (hC19def : C19 = C21' * (X + cω) + 2 * K1 * X + 2 * C18 * cω)
    (t : ℝ)
    (ht : 0 < t)
    (δε : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (V : Varifold n U)
    (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (δ ρ : ℝ)
    (hδ : 0 < δ)
    (hAH : V.allardHypotheses H p δ ρ)
    (T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))
    (hδβ : δ ≤ β6 ^ (2 * n + 2))
    (hCPδ : CP * δ ≤ 1 / 2)
    (hGMC : V.hasMeanCurvature H)
    (M : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)
    (hVM : V.isVarifoldOf M θ)
    (h0spt : 0 ∈ V.supportInDomain)
    (hBρU : closedBall 0 ρ ⊆ U)
    (hKρ : V.scaledLpNorm H p 0 ρ ≤ ENNReal.ofReal δ)
    (hδt : δ ≤ (16 * t) ^ 2)
    (hsδt : √δ ≤ t * (16 * t) ^ 2)
    (σ : ℝ)
    (hσ : 0 < σ)
    (hBσU : closedBall 0 σ ⊆ U)
    (γ : ℝ)
    (hγdef : γ = 1 / (2 * (n : ℝ) + 2))
    (d : ℝ)
    (hdtest : CW * C8 * d * 4 ^ n ≤ δε * √C9)
    (hdC14 : C14 * d ≤ 1 / 32)
    (hdY : d ^ 2 ≤ (16 * t) ^ 2 * (4 * t) ^ (n + 2))
    (ε : ℝ)
    (hε1 : ε < 1)
    (hεdef : ε = (16 * t) ^ (n + 4))
    (hCarr : μHE[n] ((V.supportInDomain ∩ ball 0 ρ) \ M) = 0)
    (hLow2 : ∀ y ∈ V.supportInDomain,
        ‖y‖ ≤ σ → ∀ (s : ℝ), 0 < s → s ≤ σ → ENNReal.ofReal ((1 - CP * δ) * (ω * s ^ n)) ≤ V.weight (closedBall y s))
    (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))
    (hPm : AEMeasurable P V.weight)
    (hVP : V.toMeasure = Measure.map (fun x ↦ (x, P x)) V.weight)
    (hlow0 : ENNReal.ofReal (ω * σ ^ n / 2) ≤ V.weight (closedBall 0 σ))
    (T' : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))
    (hT'star : V.tiltExcessStar H p δ 0 (δ * ρ) T' ≤ V.tiltExcessStar H p δ 0 (δ * ρ) T)
    (hT'E : V.tiltExcess 0 (δ * ρ) T' ≤ ENNReal.ofReal (CR * (δ ^ γ) ^ 2))
    (hT'star' : V.tiltExcessStar H p δ 0 σ T' ≤ V.tiltExcessStar H p δ 0 σ T)
    (htiltfin : V.tiltExcess 0 σ T' ≠ ∞)
    (hT'E' : (V.tiltExcess 0 σ T').toReal ≤ CR * d ^ 2)
    (hK : V.scaledLpNorm H p 0 σ ≤ ENNReal.ofReal δ)
    (k : ℝ)
    (hkdef : k = (V.scaledLpNorm H p 0 σ).toReal)
    (hk0 : 0 ≤ k)
    (hKk : V.scaledLpNorm H p 0 σ ≤ ENNReal.ofReal k)
    (hKfin : V.scaledLpNorm H p 0 σ ≠ ∞)
    (hstarfin : V.tiltExcessStar H p δ 0 σ T' ≠ ∞)
    (E0 : ℝ)
    (hE0def : E0 = (V.tiltExcessStar H p δ 0 σ T').toReal)
    (hE0star : ENNReal.ofReal E0 ≤ V.tiltExcessStar H p δ 0 σ T)
    (hE0eq : E0 = max (V.tiltExcess 0 σ T').toReal (δ⁻¹ * k ^ 2))
    (hE0a : (V.tiltExcess 0 σ T').toReal ≤ E0)
    (hE0nn : 0 ≤ E0)
    (hE01 : E0 ≤ 1)
    (hk2 : k ^ 2 ≤ δ * E0)
    (hksq : k ≤ √δ * √E0)
    (hE0pos : 0 < E0)
    (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
    (hq : rotatedPlane q = T'.toSubmodule)
    (hqT : T'.starProjection = (rotatedPlane q).starProjection)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ))
    (hfLip0 : LipschitzOnWith (Real.toNNReal 1) f (closedBall 0 (δ * ρ / 2)))
    (hfLip : LipschitzOnWith 1 f (closedBall 0 (σ / 2)))
    (hcarr : μHE[n] ((V.supportInDomain ∩ closedBall 0 σ) \ M) = 0)
    (hHol1 : ∀ (z : EuclideanSpace ℝ (Fin (n + ℓ))) (s m : ℝ),
        0 ≤ m →
          closedBall z s ⊆ closedBall 0 σ →
            V.weight (closedBall z s) ≤ ENNReal.ofReal m →
              ∫ (x : EuclideanSpace ℝ (Fin (n + ℓ))) in closedBall z s, ‖H x‖ ∂V.weight ≤
                m ^ (1 - 1 / p) * σ ^ (1 * ((n : ℝ) - p) / p) * k)
    (hHσ : ∫ (x : EuclideanSpace ℝ (Fin (n + ℓ))) in closedBall 0 (σ / 2), ‖H x‖ ∂V.weight ≤ cω * k * σ ^ (n - 1))
    (hint38 : IntegrableOn (fun x ↦ (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x)) (ball 0 (3 * σ / 8)) volume)
    (hDf : ∀ s ≤ 3 * σ / 8,
        ∫ (x : EuclideanSpace ℝ (Fin n)) in ball 0 s, (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x) ≤ CW * E0 * σ ^ n)
    (c : EuclideanSpace ℝ (Fin ℓ))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ))
    (hA : √(A.hilbertSchmidtInner A) ≤ CG * √(C9 * E0))
    (h19 : ∀ (e : ℝ),
        0 < e →
          e ≤ 1 / 4 →
            ∫ (x : EuclideanSpace ℝ (Fin n)) in ball 0 (e * (σ / 4)), ‖f x - (c + A x)‖ ^ 2 ≤
              CG * (ε + e ^ (n + 4)) * (C9 * E0) * (σ / 4) ^ (n + 2))
    (hAnn : 0 ≤ √(A.hilbertSchmidtInner A))
    (hA' : √(A.hilbertSchmidtInner A) ≤ C12 * √E0)
    (hcτ : ‖c‖ ≤ t * σ)
    (S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))))
    (hSdim : Module.finrank ℝ ↥S = n)
    (hSdef : S = Submodule.span ℝ (range fun v ↦ q (EuclideanSpace.finAddEquivProd.symm (v, A v))))
    (τ : EuclideanSpace ℝ (Fin (n + ℓ)))
    (hτdef : τ = q (EuclideanSpace.finAddEquivProd.symm (0, c)))
    (hτc : ‖τ‖ = ‖c‖)
    (htσ : t * σ ≤ σ / 128)
    (hτ : ‖τ‖ ≤ t * σ)
    (r : ℝ)
    (hrdef : r = 16 * t * (σ / 4))
    (hr : 0 < r)
    (hrσ : r ≤ σ / 32)
    (hBτr : closedBall τ r ⊆ closedBall 0 (σ / 2))
    (hBτσ : closedBall τ r ⊆ closedBall 0 σ)
    (hBσ2U : closedBall 0 (σ / 2) ⊆ U)
    (hBτrU : closedBall τ r ⊆ U)
    (hμτ : V.weight (closedBall τ r) ≤ ENNReal.ofReal (2 * (ω * r ^ n)))
    (hheight : ∀ x ∈ V.supportInDomain ∩ closedBall τ r, infDist (x - τ) ↑S ≤ C14 * d * σ)
    (hbad1 : V.weight (closedBall 0 (σ / 2) ∩ (V.supportInDomain \ ⇑q '' graphOver f (closedBall 0 (σ / 2)))) ≤
        ENNReal.ofReal (C6' * E0 * σ ^ n))
    (Q : ℝ)
    (hQdef : Q = ∫ (x : EuclideanSpace ℝ (Fin (n + ℓ))) in closedBall τ r, infDist (x - τ) ↑S ^ 2 ∂V.weight)
    (hQ0 : 0 ≤ Q)
    (ha : (16 * t) ^ (n + 4) * (σ / 4) ^ (n + 2) = (16 * t) ^ 2 * r ^ (n + 2))
    (hb : (4 * t) ^ (n + 2) * σ ^ (n + 2) = r ^ (n + 2))
    (h20a : Q ≤ X * (16 * t) ^ 2 * E0 * r ^ (n + 2)) :
    V.tiltExcess τ (r / 2) ⟨S, hSdim⟩ ≤ ENNReal.ofReal (C19 * (16 * t) ^ 2 * E0) := by
  subst hτdef
  set τ : EuclideanSpace ℝ (Fin (n + ℓ)) :=
    q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c)) with hτdef
  rcases le_or_gt 2 p with hp2 | hp2
  · have h21i := hTEH V H hGMC τ r hr hBτrU ⟨S, hSdim⟩
    set Y : ℝ := (2 * (ω * r ^ n)) ^ (1 - 2 / p) * σ ^ (2 * ((n : ℝ) - p) / p) * k ^ 2
      with hYdef
    have hY0 : 0 ≤ Y := by positivity
    clear_value Y
    have hHs : ∫⁻ x in closedBall τ r, ‖H x‖ₑ ^ 2 ∂V.weight ≤ ENNReal.ofReal Y := by
      have hb2 := lintegral_rpow_le_scaledLpNorm n ℓ U V H p 2 τ 0 r σ (2 * (ω * r ^ n))
        two_pos hp2 hσ (by positivity) hBτσ hμτ
      simp only [ENNReal.rpow_two] at hb2
      rw [hYdef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hk0]
      exact hb2.trans (by gcongr)
    have hdiv : ∫ x in closedBall τ r, (infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) / r) ^ 2 ∂V.weight =
        Q / r ^ 2 := by
      rw [hQdef]; simp_rw [div_pow]; exact integral_div _ _
    have hC21le : C21 ≤ C21' := by rw [hC21'def]; exact le_max_left _ _
    have ha0 : 0 ≤ C21' * (r ^ n)⁻¹ * (Q / r ^ 2) := by positivity
    have hb0 : 0 ≤ C21' * r ^ ((2 : ℝ) - n) * Y := by positivity
    have hE : V.tiltExcess τ (r / 2) ⟨S, hSdim⟩ ≤
        ENNReal.ofReal (C21' * (r ^ n)⁻¹ * (Q / r ^ 2) + C21' * r ^ ((2 : ℝ) - n) * Y) := by
      rw [ENNReal.ofReal_add ha0 hb0,
        ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ C21' * r ^ ((2 : ℝ) - n))]
      refine h21i.trans (add_le_add ?_ ?_)
      · rw [hdiv]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC21le (by positivity)) (by positivity))
      · exact mul_le_mul' (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right hC21le (by positivity))) hHs
    have hQr : (r ^ n)⁻¹ * (Q / r ^ 2) ≤ X * (16 * t) ^ 2 * E0 := by
      rw [show (r ^ n)⁻¹ * (Q / r ^ 2) = Q / r ^ (n + 2) by rw [pow_add]; field_simp,
        div_le_iff₀ (by positivity)]
      exact h20a
    have hrr : r ^ ((2 : ℝ) - n) * r ^ ((n : ℝ) - 2) = 1 := by
      rw [← Real.rpow_add hr, show (2 : ℝ) - n + (n - 2) = 0 by ring, Real.rpow_zero]
    have hYb : r ^ ((2 : ℝ) - n) * Y ≤ cω * (δ * E0) := by
      have h1 := hrpow r σ 2 hr (by linarith only [hrσ, hσ]) two_pos hp2
      calc r ^ ((2 : ℝ) - n) * Y ≤ r ^ ((2 : ℝ) - n) * (cω * r ^ ((n : ℝ) - 2) * k ^ 2) := by
            rw [hYdef]; gcongr
        _ = cω * k ^ 2 * (r ^ ((2 : ℝ) - n) * r ^ ((n : ℝ) - 2)) := by ring
        _ = cω * k ^ 2 := by rw [hrr, mul_one]
        _ ≤ cω * (δ * E0) := by gcongr
    refine hE.trans (ENNReal.ofReal_le_ofReal ?_)
    calc C21' * (r ^ n)⁻¹ * (Q / r ^ 2) + C21' * r ^ ((2 : ℝ) - n) * Y
      _ = C21' * ((r ^ n)⁻¹ * (Q / r ^ 2)) + C21' * (r ^ ((2 : ℝ) - n) * Y) := by ring
      _ ≤ C21' * (X * (16 * t) ^ 2 * E0) + C21' * (cω * (δ * E0)) := by gcongr
      _ ≤ C21' * (X * (16 * t) ^ 2 * E0) + C21' * (cω * ((16 * t) ^ 2 * E0)) := by gcongr
      _ = C21' * (X + cω) * (16 * t) ^ 2 * E0 := by ring
      _ ≤ C19 * (16 * t) ^ 2 * E0 := by
          gcongr
          rw [hC19def]
          have : 0 ≤ 2 * K1 * X + 2 * C18 * cω := by positivity
          linarith only [this]
  · obtain rfl : n = 1 := by
      have h2 : (n : ℝ) < 2 := hp.trans hp2
      have : n < 2 := by exact_mod_cast h2
      omega
    exact decay_tilt_estimate_one ℓ p hp1 hhs0 hhs_sub CP CG hCG CW hCW C6' hC6' C21' hC21' ω hω
      K1 hK1def hK1 cω hcω C9 hC9 C12 C14 X hX C17 hC17def hC17 C18 hC18def hC18 C19 hC19def t
      ht δ hδ hCPδ hsδt σ hσ d hdC14 ε hε1 k hk0 E0 hE0nn hE01 hksq hE0pos c hcτ htσ r hrdef hr
      hrσ Q hrpow U V H hGMC hLow2 q f hfLip hHol1 hint38 hDf A h19 hAnn hA' S hSdim hSdef hbad1
      h20a τ hτc hτ hBτr hBτσ hBτrU hμτ hheight hQdef hτdef

private theorem decay_core
    (n ℓ : ℕ)
    (hn : 1 ≤ n)
    (p : ℝ)
    (hp : (n : ℝ) < p)
    (hn1 : 1 ≤ (n : ℝ))
    (hp0 : 0 < p)
    (hp1 : 1 ≤ p)
    (hhs0 : ∀ {m k : ℕ} (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)), 0 ≤ A.hilbertSchmidtInner A)
    (hhs_sub : ∀ {m k : ℕ} (B A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)),
        (B - A).hilbertSchmidtInner (B - A) ≤ 2 * B.hilbertSchmidtInner B + 2 * A.hilbertSchmidtInner A)
    (hhsle : ∀ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)), A.hilbertSchmidtInner A ≤ (n : ℝ) * ‖A‖ ^ 2)
    (CR : ℝ)
    (hCR : 0 < CR)
    (CP δP : ℝ)
    (hCP : 0 < CP)
    (β6 C6 : ℝ)
    (C21 : ℝ)
    (hTEH : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] {U : Set E} (V : Varifold n U) (H : E → E),
        V.hasMeanCurvature H →
          ∀ (ξ : E) (ρ : ℝ),
            0 < ρ →
              closedBall ξ ρ ⊆ U →
                ∀ (T : Grassmannian n E),
                  V.tiltExcess ξ (ρ / 2) T ≤
                    ENNReal.ofReal
                        (C21 * (ρ ^ n)⁻¹ *
                          ∫ (x : E) in closedBall ξ ρ, (infDist (x - ξ) ↑T.toSubmodule / ρ) ^ 2 ∂V.weight) +
                      ENNReal.ofReal (C21 * ρ ^ (2 - (n : ℝ))) * ∫⁻ (x : E) in closedBall ξ ρ, ‖H x‖ₑ ^ 2 ∂V.weight)
    (CG : ℝ)
    (hCG : 0 < CG)
    (CW : ℝ)
    (hCW : 0 < CW)
    (C6' : ℝ)
    (hGWE : ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U) (M : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
        (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ),
        V.isVarifoldOf M θ →
          ∀ (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))),
            V.hasMeanCurvature H →
              ∀ (P : EuclideanSpace ℝ (Fin (n + ℓ)) → Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))),
                AEMeasurable P V.weight →
                  V.toMeasure = Measure.map (fun x ↦ (x, P x)) V.weight →
                    ∀ (σ : ℝ),
                      0 < σ →
                        closedBall 0 σ ⊆ U →
                          ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ)))
                            (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)),
                            LipschitzOnWith 1 f (closedBall 0 (σ / 2)) →
                              (∀ x ∈ closedBall 0 (σ / 2), ‖f x‖ ≤ σ / 16) →
                                (∀ x ∈ V.supportInDomain ∩ closedBall 0 σ, infDist x ↑(rotatedPlane q) ≤ σ / 16) →
                                  (∀ᵐ (x : EuclideanSpace ℝ (Fin (n + ℓ))) ∂V.weight,
                                      ∀ x' ∈ ball 0 (σ / 2),
                                        x = q (EuclideanSpace.finAddEquivProd.symm (x', f x')) →
                                          DifferentiableAt ℝ f x' →
                                            (P x).toSubmodule =
                                              Submodule.span ℝ
                                                (range fun v ↦
                                                  q (EuclideanSpace.finAddEquivProd.symm (v, (fderiv ℝ f x') v)))) →
                                    ∀ (κ E h : ℝ),
                                      0 ≤ κ →
                                        κ ≤ 1 →
                                          0 ≤ E →
                                            0 ≤ h →
                                              (∀ᵐ (x : EuclideanSpace ℝ (Fin (n + ℓ))) ∂V.weight,
                                                  x ∈ closedBall 0 σ → 1 ≤ θ x ∧ θ x ≤ 1 + κ) →
                                                μHE[n] ((V.supportInDomain ∩ closedBall 0 σ) \ M) = 0 →
                                                  ∫ (x : EuclideanSpace ℝ (Fin (n + ℓ))) in closedBall 0 σ,
                                                        ((P x).starProjection -
                                                              (rotatedPlane q).starProjection).hilbertSchmidtInner
                                                          ((P x).starProjection -
                                                            (rotatedPlane q).starProjection) ∂V.weight ≤
                                                      E * σ ^ n →
                                                    V.weight
                                                            (closedBall 0 (σ / 2) ∩
                                                              (V.supportInDomain \
                                                                ⇑q '' graphOver f (closedBall 0 (σ / 2)))) +
                                                          μHE[n]
                                                            (closedBall 0 (σ / 2) ∩
                                                              (⇑q '' graphOver f (closedBall 0 (σ / 2)) \
                                                                V.supportInDomain)) ≤
                                                        ENNReal.ofReal (C6' * E * σ ^ n) →
                                                      ∫ (x : EuclideanSpace ℝ (Fin (n + ℓ))) in closedBall 0 (σ / 2),
                                                            ‖H x‖ ∂V.weight ≤
                                                          h * σ ^ (n - 1) →
                                                        ∫ (x : EuclideanSpace ℝ (Fin n)) in ball 0 (3 * σ / 8),
                                                              (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x) ≤
                                                            CW * E * σ ^ n ∧
                                                          ∀ (ζ : EuclideanSpace ℝ (Fin n) → ℝ),
                                                            ContDiff ℝ 1 ζ →
                                                              HasCompactSupport ζ →
                                                                tsupport ζ ⊆ ball 0 (σ / 4) →
                                                                  ∀ (M : ℝ),
                                                                    (∀ (x : EuclideanSpace ℝ (Fin n)), ‖gradient ζ x‖ ≤ M) →
                                                                      ∀ (j : Fin ℓ),
                                                                        |∫ (x : EuclideanSpace ℝ (Fin n)) in ball 0 (σ / 4),
                                                                              inner ℝ (gradient (fun y ↦ (f y).ofLp j) x)
                                                                                (gradient ζ x)| ≤
                                                                          CW * (E + h + κ * √E) * M * σ ^ n)
    (hC6'def : C6' = max C6 1)
    (hC6' : 0 < C6')
    (C21' : ℝ)
    (hC21'def : C21' = max C21 1)
    (hC21' : 0 < C21')
    (ω : ℝ)
    (hADB : ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ →
          δ ≤ δP →
            V.allardHypotheses H p δ ρ →
              (∀ (y : EuclideanSpace ℝ (Fin (n + ℓ))),
                  ‖y‖ ≤ 3 * δ * ρ →
                    ∀ (s : ℝ),
                      0 < s → s ≤ ρ / 2 → V.weight (closedBall y s) ≤ ENNReal.ofReal ((1 + CP * δ) * (ω * s ^ n))) ∧
                (∀ y ∈ V.supportInDomain,
                    ‖y‖ ≤ 3 * δ * ρ →
                      ∀ (s : ℝ),
                        0 < s → s ≤ ρ / 2 → ENNReal.ofReal ((1 - CP * δ) * (ω * s ^ n)) ≤ V.weight (closedBall y s)) ∧
                  ∀ (M : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ),
                    V.isVarifoldOf M θ →
                      (∀ᵐ (x : EuclideanSpace ℝ (Fin (n + ℓ))) ∂V.weight, ‖x‖ ≤ 3 * δ * ρ → θ x ≤ 1 + CP * δ) ∧
                        μHE[n] ((V.supportInDomain ∩ ball 0 ρ) \ M) = 0)
    (hωdef : ω = euclideanUnitBallVolume n)
    (hω : 0 < ω)
    (K1 : ℝ)
    (hK1def : K1 = 16 * (CutoffProfile.derivBound * (8 / 3)) ^ 2)
    (hK1 : 0 ≤ K1)
    (cω : ℝ)
    (hcω : 0 < cω)
    (hrpow : ∀ (r s q : ℝ),
        0 < r → r ≤ s → 0 < q → q ≤ p → (2 * (ω * r ^ n)) ^ (1 - q / p) * s ^ (q * ((n : ℝ) - p) / p) ≤ cω * r ^ ((n : ℝ) - q))
    (C4 : ℝ)
    (hC4def : C4 = CR + 1)
    (hC4 : 0 < C4)
    (C9 : ℝ)
    (hC9def : C9 = 4 ^ n * CW)
    (hC9 : 0 < C9)
    (C8 : ℝ)
    (hC8def : C8 = √C4 + cω + CP)
    (hC8 : 0 < C8)
    (C11 : ℝ)
    (hC11def : C11 = CG * (CR + √C9 * √C4 / 4))
    (C12 : ℝ)
    (hC12def : C12 = CG * √C9)
    (hC12 : 0 < C12)
    (C14 : ℝ)
    (hC14def : C14 = CR + C12 * √C4 + C11)
    (hC14 : 0 < C14)
    (X : ℝ)
    (hXdef : X = 4 * √2 ^ n * CG * C9 + C14 ^ 2 * C6')
    (hX : 0 < X)
    (C17 : ℝ)
    (hC17def : C17 = √(CG * C9) + √(CW + C12 ^ 2))
    (hC17 : 0 ≤ C17)
    (C18 : ℝ)
    (hC18def : C18 = 2 * C17 + 4 * C6' / ω)
    (hC18 : 0 ≤ C18)
    (C19 : ℝ)
    (hC19def : C19 = C21' * (X + cω) + 2 * K1 * X + 2 * C18 * cω)
    (hC19 : 0 < C19)
    (t : ℝ)
    (ht : 0 < t)
    (ht128 : t ≤ 1 / 128)
    (h16t : 16 * t ≤ 1 / 8)
    (ε : ℝ)
    (hεdef : ε = (16 * t) ^ (n + 4))
    (hε0 : 0 < ε)
    (hε1 : ε < 1)
    (δε : ℝ)
    (hHAAε : ∀ (r E h : ℝ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)) (L : ℝ≥0),
        0 < r →
          0 < E →
            0 ≤ h →
              LipschitzOnWith L f (closedBall 0 r) →
                (∀ x ∈ ball 0 r, ‖f x‖ ≤ h) →
                  ∫ (x : EuclideanSpace ℝ (Fin n)) in ball 0 r, (fderiv ℝ f x).hilbertSchmidtInner (fderiv ℝ f x) ≤
                      E * r ^ n →
                    (∀ (ζ : EuclideanSpace ℝ (Fin n) → ℝ),
                        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ζ →
                          HasCompactSupport ζ →
                            tsupport ζ ⊆ ball 0 r →
                              ∀ (M : ℝ),
                                (∀ (x : EuclideanSpace ℝ (Fin n)), ‖gradient ζ x‖ ≤ M) →
                                  ∀ (j : Fin ℓ),
                                    |∫ (x : EuclideanSpace ℝ (Fin n)) in ball 0 r,
                                          inner ℝ (gradient (fun y ↦ (f y).ofLp j) x) (gradient ζ x)| ≤
                                      δε * √E * M * r ^ n) →
                      ∃ (a : EuclideanSpace ℝ (Fin ℓ)) (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ)),
                        √(A.hilbertSchmidtInner A) ≤ CG * √E ∧
                          ‖a‖ ≤ CG * (h + r * √(ε * E)) ∧
                            ∀ (e : ℝ),
                              0 < e →
                                e ≤ 1 / 4 →
                                  ∫ (x : EuclideanSpace ℝ (Fin n)) in ball 0 (e * r), ‖f x - (a + A x)‖ ^ 2 ≤
                                    CG * (ε + e ^ (n + 4)) * E * r ^ (n + 2))
    (U : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (V : Varifold n U)
    (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ)))
    (δ ρ : ℝ)
    (hδ : 0 < δ)
    (hAH : V.allardHypotheses H p δ ρ)
    (T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))
    (hδP' : δ ≤ δP)
    (hδβ : δ ≤ β6 ^ (2 * n + 2))
    (hδ8 : δ ≤ 1 / 8)
    (hCPδ : CP * δ ≤ 1 / 2)
    (hρ : 0 < ρ)
    (hGMC : V.hasMeanCurvature H)
    (M : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
    (θ : EuclideanSpace ℝ (Fin (n + ℓ)) → ℝ)
    (hVM : V.isVarifoldOf M θ)
    (h0spt : 0 ∈ V.supportInDomain)
    (hBρU : closedBall 0 ρ ⊆ U)
    (hKρ : V.scaledLpNorm H p 0 ρ ≤ ENNReal.ofReal δ)
    (hθ1 : ∀ᵐ (x : EuclideanSpace ℝ (Fin (n + ℓ))) ∂V.weight, 1 ≤ θ x)
    (σ : ℝ)
    (hσdef : σ = δ * ρ)
    (hσ : 0 < σ)
    (hσρ : σ ≤ ρ / 8)
    (h3σ : ∀ x ≤ σ, x ≤ 3 * δ * ρ)
    (hBσU : closedBall 0 σ ⊆ U)
    (γ : ℝ)
    (hLAL : ∀ (L K : ℝ),
        0 < L →
          L ≤ 1 →
            0 ≤ K →
              ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
                (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
                0 < δ →
                  δ ≤ (β6 * L) ^ (2 * n + 2) →
                    V.allardHypotheses H p δ ρ →
                      ∀ (q : EuclideanSpace ℝ (Fin (n + ℓ)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + ℓ))),
                        (∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)),
                            infDist x ↑(rotatedPlane q) ≤ K * δ ^ γ * (δ * ρ)) →
                          ∃ (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin ℓ)),
                            LipschitzOnWith L.toNNReal f (closedBall 0 (δ * ρ / 2)) ∧
                              (∀ x ∈ closedBall 0 (δ * ρ / 2), ‖f x‖ ≤ K * δ ^ γ * (δ * ρ)) ∧
                                V.weight
                                      (closedBall 0 (δ * ρ / 2) ∩
                                        (V.supportInDomain \ ⇑q '' graphOver f (closedBall 0 (δ * ρ / 2)))) +
                                    μHE[n]
                                      (closedBall 0 (δ * ρ / 2) ∩
                                        (⇑q '' graphOver f (closedBall 0 (δ * ρ / 2)) \ V.supportInDomain)) ≤
                                  ENNReal.ofReal
                                    (C6 * (L ^ 2)⁻¹ *
                                      ∫ (z :
                                        EuclideanSpace ℝ (Fin (n + ℓ)) × Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))) in
                                        closedBall 0 (δ * ρ) ×ˢ univ,
                                        (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
                                          (z.2.starProjection - (rotatedPlane q).starProjection) ∂V.toMeasure))
    (hSTP : ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ →
          δ ≤ 1 / 4 →
            V.allardHypotheses H p δ ρ →
              ENNReal.ofReal (ω * (δ * ρ) ^ n / 2) ≤ V.weight (closedBall 0 (δ * ρ)) →
                ∀ (T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))),
                  ∃ (T' : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ)))),
                    V.tiltExcessStar H p δ 0 (δ * ρ) T' ≤ V.tiltExcessStar H p δ 0 (δ * ρ) T ∧
                      V.tiltExcess 0 (δ * ρ) T' ≤ ENNReal.ofReal (CR * (δ ^ γ) ^ 2) ∧
                        ∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * (δ * ρ)),
                          infDist x ↑T'.toSubmodule ≤ CR * δ ^ γ * (δ * ρ))
    (hγdef : γ = 1 / (2 * (n : ℝ) + 2))
    (d : ℝ)
    (hddef : d = δ ^ γ)
    (hd0 : 0 < d)
    (hd1 : d ≤ 1)
    (hδd2 : δ ≤ d ^ 2)
    (hd2d : d ^ 2 ≤ d)
    (hδd : δ ≤ d)
    (hsδ : √δ ≤ d)
    (hdC4 : C4 * d ^ 2 ≤ 1)
    (hdCR : CR * d ≤ 1 / 16)
    (hdtest : CW * C8 * d * 4 ^ n ≤ δε * √C9)
    (hdC11 : C11 * d ≤ t)
    (hdC14 : C14 * d ≤ 1 / 32)
    (hdY : d ^ 2 ≤ (16 * t) ^ 2 * (4 * t) ^ (n + 2))
    (hδt : δ ≤ (16 * t) ^ 2)
    (hsδt : √δ ≤ t * (16 * t) ^ 2) :
    ∃ S, V.tiltExcess 0 (t * σ) S ≤ ENNReal.ofReal (2 ^ n * 256 * C19 * t ^ 2) * V.tiltExcessStar H p δ 0 σ T := by
  subst hddef
  subst hγdef
  subst hσdef
  subst hεdef
  set σ : ℝ := δ * ρ with hσdef
  set γ : ℝ := 1 / (2 * (n : ℝ) + 2) with hγdef
  set d : ℝ := δ ^ γ with hddef
  set ε : ℝ := (16 * t) ^ (n + 4) with hεdef
  obtain ⟨hUp, hLow, hMC⟩ := hADB U V H δ ρ hδ hδP' hAH
  obtain ⟨hMult, hCarr⟩ := hMC M θ hVM
  have hUp2 : ∀ y : EuclideanSpace ℝ (Fin (n + ℓ)), ‖y‖ ≤ σ → ∀ s : ℝ, 0 < s → s ≤ σ →
      V.weight (closedBall y s) ≤ ENNReal.ofReal (2 * (ω * s ^ n)) := by
    intro y hy s hs hsσ
    refine (hUp y (h3σ _ hy) s hs (by linarith only [hsσ, hσρ, hρ])).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (by linarith only [hCPδ]) (by positivity)
  have hLow2 : ∀ y ∈ V.supportInDomain, ‖y‖ ≤ σ → ∀ s : ℝ, 0 < s → s ≤ σ →
      ENNReal.ofReal ((1 - CP * δ) * (ω * s ^ n)) ≤ V.weight (closedBall y s) :=
    fun y hy hyσ s hs hsσ => hLow y hy (h3σ _ hyσ) s hs (by linarith only [hsσ, hσρ, hρ])
  have hMult2 : ∀ᵐ x ∂V.weight, ‖x‖ ≤ σ → θ x ≤ 1 + CP * δ := by
    filter_upwards [hMult] with x hx hxσ
    exact hx (h3σ _ hxσ)
  obtain ⟨P, hPm, hPt, hVP⟩ := hVM.exists_aemeasurable_toMeasure_eq_map
  have hlow0 : ENNReal.ofReal (ω * σ ^ n / 2) ≤ V.weight (closedBall 0 σ) := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_)
      (hLow2 0 h0spt (by rw [norm_zero]; exact hσ.le) σ hσ le_rfl)
    calc ω * σ ^ n / 2 = (1 / 2) * (ω * σ ^ n) := by ring
      _ ≤ (1 - CP * δ) * (ω * σ ^ n) :=
        mul_le_mul_of_nonneg_right (by linarith only [hCPδ]) (by positivity)
  obtain ⟨T', hT'star, hT'E, hT'h⟩ :=
    hSTP U V H δ ρ hδ (by linarith only [hδ8]) hAH hlow0 T
  have hT'star' : V.tiltExcessStar H p δ 0 σ T' ≤ V.tiltExcessStar H p δ 0 σ T := hT'star
  have htiltfin : V.tiltExcess 0 σ T' ≠ ⊤ := (tiltExcess_lt_top V hσ hBσU T').ne
  have hT'E' : (V.tiltExcess 0 σ T').toReal ≤ CR * d ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hT'E
  have hT'h' : ∀ x ∈ V.supportInDomain ∩ closedBall 0 (2 * σ),
      infDist x (T'.toSubmodule : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ CR * d * σ := hT'h
  have hK : V.scaledLpNorm H p 0 σ ≤ ENNReal.ofReal δ := by
    refine (scaledLpNorm_le_of_subset n ℓ U V H p 0 0 σ ρ hp0 hσ
      (by linarith only [hσρ, hρ]) (closedBall_subset_closedBall (by linarith only [hσρ, hρ]))).trans ?_
    calc ENNReal.ofReal ((σ / ρ) ^ ((p - n) / p)) * V.scaledLpNorm H p 0 ρ
        ≤ ENNReal.ofReal 1 * ENNReal.ofReal δ := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (by positivity) ?_
            (div_nonneg (sub_nonneg.2 hp.le) hp0.le))) hKρ
          rw [div_le_one hρ]; linarith only [hσρ, hρ]
      _ = ENNReal.ofReal δ := by rw [ENNReal.ofReal_one, one_mul]
  set k : ℝ := (V.scaledLpNorm H p 0 σ).toReal with hkdef
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hkδ : k ≤ δ := ENNReal.toReal_le_of_le_ofReal hδ.le hK
  have hKk : V.scaledLpNorm H p 0 σ ≤ ENNReal.ofReal k := by
    rw [hkdef, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK)]
  have hKfin : V.scaledLpNorm H p 0 σ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have hstarfin : V.tiltExcessStar H p δ 0 σ T' ≠ ⊤ := by
    rw [Varifold.tiltExcessStar]
    exact max_ne_top htiltfin (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hδ).ne')
      (ENNReal.pow_ne_top hKfin))
  set E0 : ℝ := (V.tiltExcessStar H p δ 0 σ T').toReal with hE0def
  have hE0star : ENNReal.ofReal E0 ≤ V.tiltExcessStar H p δ 0 σ T := by
    rw [hE0def, ENNReal.ofReal_toReal hstarfin]
    exact hT'star'
  have hE0eq : E0 = max (V.tiltExcess 0 σ T').toReal (δ⁻¹ * k ^ 2) := by
    rw [hE0def, Varifold.tiltExcessStar, ENNReal.toReal_max htiltfin
      (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hδ).ne')
        (ENNReal.pow_ne_top hKfin)), ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_pow]
  clear_value E0 k
  have hE0a : (V.tiltExcess 0 σ T').toReal ≤ E0 := by rw [hE0eq]; exact le_max_left _ _
  have hE0b : δ⁻¹ * k ^ 2 ≤ E0 := by rw [hE0eq]; exact le_max_right _ _
  have hE0nn : 0 ≤ E0 := le_trans (by positivity) hE0b
  have hE0C4 : E0 ≤ C4 * d ^ 2 := by
    rw [hE0eq]
    refine max_le (hT'E'.trans (mul_le_mul_of_nonneg_right
      (by rw [hC4def]; linarith only) (sq_nonneg d))) ?_
    calc δ⁻¹ * k ^ 2 ≤ δ⁻¹ * δ ^ 2 := by gcongr
      _ = δ := by field_simp
      _ ≤ d ^ 2 := hδd2
      _ ≤ C4 * d ^ 2 := le_mul_of_one_le_left (sq_nonneg d) (by rw [hC4def]; linarith only [hCR])
  have hE01 : E0 ≤ 1 := hE0C4.trans hdC4
  have hk2 : k ^ 2 ≤ δ * E0 := by
    have := mul_le_mul_of_nonneg_left hE0b hδ.le
    rwa [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at this
  have hksq : k ≤ Real.sqrt δ * Real.sqrt E0 := by
    rw [← Real.sqrt_mul hδ.le]
    exact (Real.le_sqrt hk0 (by positivity)).2 hk2
  have hsE0 : Real.sqrt E0 ≤ Real.sqrt C4 * d := by
    calc Real.sqrt E0 ≤ Real.sqrt (C4 * d ^ 2) := Real.sqrt_le_sqrt hE0C4
      _ = Real.sqrt C4 * d := by rw [Real.sqrt_mul hC4.le, Real.sqrt_sq hd0.le]
  rcases hE0nn.eq_or_lt with hE0z | hE0pos
  · refine ⟨T', ?_⟩
    have htσ : t * σ ≤ σ := mul_le_of_le_one_left hσ.le (by linarith only [ht128])
    have h1 := tiltExcess_le_of_subset (z := 0) (w := 0) V T' (by positivity : 0 < t * σ) htσ
      (closedBall_subset_closedBall htσ)
    have h0 : V.tiltExcess 0 σ T' = 0 := by
      rw [← ENNReal.ofReal_toReal htiltfin]
      have := le_antisymm (le_of_le_of_eq hE0a hE0z.symm) ENNReal.toReal_nonneg
      rw [this, ENNReal.ofReal_zero]
    rw [h0, mul_zero] at h1
    exact h1.trans zero_le
  obtain ⟨q, hq⟩ := exists_rotatedPlane_eq T'.toSubmodule T'.finrank_eq
  have hqT : T'.starProjection = (rotatedPlane q).starProjection := by
    rw [Grassmannian.starProjection]
    simp only [hq]
  obtain ⟨f, hfLip0, hfsup0, hbad0⟩ := hLAL 1 CR one_pos le_rfl hCR.le U V H δ ρ hδ
    (by rw [mul_one]; exact hδβ) hAH q (by rw [hq]; exact hT'h)
  have hfLip : LipschitzOnWith 1 f (closedBall 0 (σ / 2)) := by
    simpa only [Real.toNNReal_one] using hfLip0
  have hfsup : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (σ / 2), ‖f x‖ ≤ CR * d * σ := hfsup0
  clear_value d
  clear_value γ
  have hJt : ∫ z in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ ×ˢ
        (univ : Set (Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))))),
      (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
        (z.2.starProjection - (rotatedPlane q).starProjection) ∂V.toMeasure =
      ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ,
        ContinuousLinearMap.hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection)
          ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight :=
    setIntegral_toMeasure_eq_of_eq_map hPm hVP (fun z : EuclideanSpace ℝ (Fin (n + ℓ)) ×
        Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))) =>
      (z.2.starProjection - (rotatedPlane q).starProjection).hilbertSchmidtInner
        (z.2.starProjection - (rotatedPlane q).starProjection)) measurableSet_closedBall
  have hJ0 : 0 ≤ ∫ x in closedBall 0 σ,
      ContinuousLinearMap.hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight :=
    integral_nonneg fun x => hhs0 _
  have hJ : ∫ x in closedBall 0 σ,
      ContinuousLinearMap.hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight ≤ E0 * σ ^ n := by
    have h := hE0a
    rw [tiltExcess_eq_ofReal_integral V hσ hBσU T', hqT, hJt,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) hJ0), inv_mul_le_iff₀ (by positivity)] at h
    exact h.trans_eq (mul_comm _ _)
  have hbad : V.weight (closedBall 0 (σ / 2) ∩ (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2)))) +
      (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ))))
        (closedBall 0 (σ / 2) ∩ (q '' graphOver f (closedBall 0 (σ / 2)) \ V.supportInDomain)) ≤
      ENNReal.ofReal (C6' * E0 * σ ^ n) := by
    refine hbad0.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [one_pow, inv_one, mul_one, hJt]
    calc C6 * ∫ x in closedBall 0 σ,
          ContinuousLinearMap.hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight
        ≤ C6' * ∫ x in closedBall 0 σ,
          ContinuousLinearMap.hilbertSchmidtInner ((P x).starProjection - (rotatedPlane q).starProjection) ((P x).starProjection - (rotatedPlane q).starProjection) ∂V.weight :=
          mul_le_mul_of_nonneg_right (by rw [hC6'def]; exact le_max_left _ _) hJ0
      _ ≤ C6' * (E0 * σ ^ n) := mul_le_mul_of_nonneg_left hJ hC6'.le
      _ = C6' * E0 * σ ^ n := by ring
  clear_value σ
  have hgraph := (ae_toSubmodule_eq_span_graph_of_lipschitzOnWith hVM hPt q hfLip).mono fun x hx x' hx' h1
    (_ : DifferentiableAt ℝ f x') => hx x' hx' h1
  have hmult : ∀ᵐ x ∂V.weight, x ∈ closedBall 0 σ → 1 ≤ θ x ∧ θ x ≤ 1 + CP * δ := by
    filter_upwards [hθ1, hMult2] with x h1 h2 hx
    exact ⟨h1, h2 (mem_closedBall_zero_iff.1 hx)⟩
  have hcarr : (μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + ℓ)))) ((V.supportInDomain ∩ closedBall 0 σ) \ M) = 0 :=
    measure_mono_null (sdiff_subset_sdiff_left (inter_subset_inter_right _
      (closedBall_subset_ball (by linarith only [hσρ, hρ])))) hCarr
  have hHol1 : ∀ (z : EuclideanSpace ℝ (Fin (n + ℓ))) (s m : ℝ), 0 ≤ m → closedBall z s ⊆ closedBall 0 σ →
      V.weight (closedBall z s) ≤ ENNReal.ofReal m →
      ∫ x in closedBall z s, ‖H x‖ ∂V.weight ≤
        m ^ (1 - 1 / p) * σ ^ (1 * ((n : ℝ) - p) / p) * k := by
    intro z s m hm hsub hμ
    have hb := lintegral_rpow_le_scaledLpNorm n ℓ U V H p 1 z 0 s σ m one_pos hp1 hσ hm
      hsub hμ
    simp only [ENNReal.rpow_one] at hb
    have ha : 0 ≤ m ^ (1 - 1 / p) * σ ^ (1 * ((n : ℝ) - p) / p) := by positivity
    have hlin : ∫⁻ x in closedBall z s, ‖H x‖ₑ ∂V.weight ≤
        ENNReal.ofReal (m ^ (1 - 1 / p) * σ ^ (1 * ((n : ℝ) - p) / p) * k) := by
      rw [ENNReal.ofReal_mul ha]
      exact hb.trans (by gcongr)
    by_cases hm' : AEStronglyMeasurable (fun x => ‖H x‖) (V.weight.restrict (closedBall z s))
    · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => norm_nonneg _) hm']
      simp_rw [ofReal_norm]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
    · rw [integral_non_aestronglyMeasurable hm']
      positivity
  have hHσ : ∫ x in closedBall 0 (σ / 2), ‖H x‖ ∂V.weight ≤ cω * k * σ ^ (n - 1) := by
    have h1 := hHol1 0 (σ / 2) (2 * (ω * σ ^ n)) (by positivity)
      (closedBall_subset_closedBall (by linarith only [hσ]))
      ((measure_mono (closedBall_subset_closedBall (by linarith only [hσ]))).trans
        (hUp2 0 (by rw [norm_zero]; exact hσ.le) σ hσ le_rfl))
    have h2 := hrpow σ σ 1 hσ le_rfl one_pos hp1
    have h3 : σ ^ ((n : ℝ) - 1) = σ ^ (n - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    calc ∫ x in closedBall 0 (σ / 2), ‖H x‖ ∂V.weight
        ≤ (2 * (ω * σ ^ n)) ^ (1 - 1 / p) * σ ^ (1 * ((n : ℝ) - p) / p) * k := h1
      _ ≤ cω * σ ^ ((n : ℝ) - 1) * k := mul_le_mul_of_nonneg_right h2 hk0
      _ = cω * k * σ ^ (n - 1) := by rw [h3]; ring
  have hfσ16 : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (σ / 2), ‖f x‖ ≤ σ / 16 := fun x hx =>
    (hfsup x hx).trans (by have := mul_le_mul_of_nonneg_right hdCR hσ.le; linarith only [this])
  have hdistσ16 : ∀ x ∈ V.supportInDomain ∩ closedBall 0 σ,
      infDist x (rotatedPlane q : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ σ / 16 := by
    intro x hx
    rw [hq]
    refine (hT'h' x ⟨hx.1, closedBall_subset_closedBall (by linarith only [hσ]) hx.2⟩).trans ?_
    have := mul_le_mul_of_nonneg_right hdCR hσ.le
    linarith only [this]
  obtain ⟨h16, h15⟩ := hGWE U V M θ hVM H hGMC P hPm hVP σ hσ hBσU q f hfLip hfσ16 hdistσ16 hgraph
    (CP * δ) E0 (cω * k) (by positivity) (by linarith only [hCPδ]) hE0nn (by positivity) hmult
    hcarr hJ hbad hHσ
  have hint38 : IntegrableOn (fun x => ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x)) (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8)) := by
    have hcont : Continuous (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ) => ContinuousLinearMap.hilbertSchmidtInner A A) :=
      ContinuousLinearMap.continuous_hilbertSchmidtInner.comp (continuous_id.prodMk continuous_id)
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) (3 * σ / 8))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    refine Integrable.of_bound (hcont.measurable.comp (measurable_fderiv ℝ f)).aestronglyMeasurable
      (n * 1 ^ 2) ((ae_restrict_iff' measurableSet_ball).2 (Filter.Eventually.of_forall
        (fun x hx => ?_)))
    rw [Real.norm_eq_abs, abs_of_nonneg (hhs0 _)]
    have hx' : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 2) := ball_subset_ball (by linarith only [hσ]) hx
    have hD : ‖fderiv ℝ f x‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitzOn ℝ (closedBall_mem_nhds_of_mem hx') hfLip
    calc ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ n * ‖fderiv ℝ f x‖ ^ 2 := hhsle _
      _ ≤ n * 1 ^ 2 := by gcongr
  have hDf : ∀ s : ℝ, s ≤ 3 * σ / 8 →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) s, ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤ CW * E0 * σ ^ n := fun s hs =>
    (setIntegral_mono_set hint38 (ae_of_all _ fun x => hhs0 _)
      (ae_of_all _ (ball_subset_ball hs))).trans h16
  have htest : ∀ ζ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ → HasCompactSupport ζ →
      tsupport ζ ⊆ ball 0 (σ / 4) → ∀ M : ℝ, (∀ x, ‖gradient ζ x‖ ≤ M) → ∀ j : Fin ℓ,
      |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), inner ℝ (gradient (fun y => f y j) x) (gradient ζ x)| ≤
        δε * Real.sqrt (C9 * E0) * M * (σ / 4) ^ n := by
    intro ζ hζ hζc hζs M hM j
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine (h15 ζ (hζ.of_le (by exact_mod_cast le_top)) hζc hζs M hM j).trans ?_
    have hb1 : E0 ≤ Real.sqrt C4 * d * Real.sqrt E0 := by
      calc E0 = Real.sqrt E0 * Real.sqrt E0 := (Real.mul_self_sqrt hE0nn).symm
        _ ≤ Real.sqrt C4 * d * Real.sqrt E0 := by gcongr
    have hb2 : cω * k ≤ cω * d * Real.sqrt E0 := by
      calc cω * k ≤ cω * (Real.sqrt δ * Real.sqrt E0) := by gcongr
        _ ≤ cω * (d * Real.sqrt E0) := by gcongr
        _ = cω * d * Real.sqrt E0 := by ring
    have hb3 : CP * δ * Real.sqrt E0 ≤ CP * d * Real.sqrt E0 := by gcongr
    have hsum : E0 + cω * k + CP * δ * Real.sqrt E0 ≤ C8 * d * Real.sqrt E0 := by
      rw [hC8def]; linarith only [hb1, hb2, hb3]
    calc CW * (E0 + cω * k + CP * δ * Real.sqrt E0) * M * σ ^ n
        ≤ CW * (C8 * d * Real.sqrt E0) * M * σ ^ n := by gcongr
      _ = (CW * C8 * d * 4 ^ n) * Real.sqrt E0 * M * (σ / 4) ^ n := by
          rw [div_pow]; field_simp
      _ ≤ (δε * Real.sqrt C9) * Real.sqrt E0 * M * (σ / 4) ^ n := by gcongr
      _ = δε * Real.sqrt (C9 * E0) * M * (σ / 4) ^ n := by rw [Real.sqrt_mul hC9.le]; ring
  have hDfσ4 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (σ / 4), ContinuousLinearMap.hilbertSchmidtInner (fderiv ℝ f x) (fderiv ℝ f x) ≤
      C9 * E0 * (σ / 4) ^ n := by
    refine (hDf (σ / 4) (by linarith only [hσ])).trans (le_of_eq ?_)
    rw [hC9def, div_pow]; field_simp
  obtain ⟨c, A, hA, hc, h19⟩ := hHAAε (σ / 4) (C9 * E0) (CR * d * σ) f 1 (by positivity)
    (by positivity) (by positivity) (hfLip.mono (closedBall_subset_closedBall
      (by linarith only [hσ])))
    (fun x hx => hfsup x (closedBall_subset_closedBall (by linarith only [hσ])
      (ball_subset_closedBall hx)))
    hDfσ4 htest
  have hAnn : 0 ≤ Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) := Real.sqrt_nonneg _
  have hA' : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) ≤ C12 * Real.sqrt E0 := by
    rw [hC12def, mul_assoc, ← Real.sqrt_mul hC9.le]; exact hA
  have hc' : ‖c‖ ≤ C11 * d * σ := by
    refine hc.trans ?_
    have h1 : Real.sqrt (ε * (C9 * E0)) ≤ Real.sqrt C9 * (Real.sqrt C4 * d) := by
      calc Real.sqrt (ε * (C9 * E0)) ≤ Real.sqrt (C9 * E0) :=
            Real.sqrt_le_sqrt (mul_le_of_le_one_left (by positivity) hε1.le)
        _ = Real.sqrt C9 * Real.sqrt E0 := Real.sqrt_mul hC9.le _
        _ ≤ Real.sqrt C9 * (Real.sqrt C4 * d) := by gcongr
    calc CG * (CR * d * σ + σ / 4 * Real.sqrt (ε * (C9 * E0)))
        ≤ CG * (CR * d * σ + σ / 4 * (Real.sqrt C9 * (Real.sqrt C4 * d))) := by gcongr
      _ = C11 * d * σ := by rw [hC11def]; ring
  have hcτ : ‖c‖ ≤ t * σ :=
    hc'.trans (by have := mul_le_mul_of_nonneg_right hdC11 hσ.le; linarith only [this])
  obtain ⟨hSdim, hSdist, -, -, hτnorm⟩ := graph_plane_dist n ℓ q A
  set S : Submodule ℝ (EuclideanSpace ℝ (Fin (n + ℓ))) :=
    Submodule.span ℝ (Set.range fun v : EuclideanSpace ℝ (Fin n) => q (EuclideanSpace.finAddEquivProd.symm (v, A v))) with hSdef
  set τ : EuclideanSpace ℝ (Fin (n + ℓ)) := q (EuclideanSpace.finAddEquivProd.symm ((0 : EuclideanSpace ℝ (Fin n)), c)) with hτdef
  have hτc : ‖τ‖ = ‖c‖ := hτnorm c
  have htσ : t * σ ≤ σ / 128 := by
    have := mul_le_mul_of_nonneg_right ht128 hσ.le; linarith only [this]
  have hτ : ‖τ‖ ≤ t * σ := hτc.trans_le hcτ
  set r : ℝ := 16 * t * (σ / 4) with hrdef
  have hr : 0 < r := by positivity
  have hrσ : r ≤ σ / 32 := by rw [hrdef]; linarith only [htσ]
  have hBτr : closedBall τ r ⊆ closedBall 0 (σ / 2) :=
    closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith only [hrσ, hτ, htσ, hσ])
  have hBτσ : closedBall τ r ⊆ closedBall 0 σ :=
    hBτr.trans (closedBall_subset_closedBall (by linarith only [hσ]))
  have hBσ2U : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) (σ / 2) ⊆ U :=
    (closedBall_subset_closedBall (by linarith only [hσ])).trans hBσU
  have hBτrU : closedBall τ r ⊆ U := hBτσ.trans hBσU
  have hμτ : V.weight (closedBall τ r) ≤ ENNReal.ofReal (2 * (ω * r ^ n)) :=
    hUp2 τ (by linarith only [hτ, htσ, hσ]) r hr (by linarith only [hrσ, hσ])
  have hheight : ∀ x ∈ V.supportInDomain ∩ closedBall τ r,
      infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ C14 * d * σ := by
    intro x hx
    have hxσ : ‖x‖ ≤ σ := mem_closedBall_zero_iff.1 (hBτσ hx.2)
    have h1 : infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ≤ infDist x (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) + ‖τ‖ := by
      have := infDist_le_infDist_add_dist (s := (S : Set (EuclideanSpace ℝ (Fin (n + ℓ))))) (x := x - τ) (y := x)
      rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
    have h2 := hSdist x
    rw [hq] at h2
    have h3 := hT'h' x ⟨hx.1, mem_closedBall_zero_iff.2 (by linarith only [hxσ, hσ])⟩
    have h4 : Real.sqrt (ContinuousLinearMap.hilbertSchmidtInner A A) * ‖x‖ ≤ C12 * (Real.sqrt C4 * d) * σ :=
      mul_le_mul (hA'.trans (by gcongr)) hxσ (norm_nonneg _) (by positivity)
    calc infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ))))
        ≤ CR * d * σ + C12 * (Real.sqrt C4 * d) * σ + C11 * d * σ := by
          linarith only [h1, h2, h3, h4, hτc, hc']
      _ = C14 * d * σ := by rw [hC14def]; ring
  have hmult2 : ∀ᵐ x ∂V.weight, x ∈ closedBall τ r → θ x ≤ 2 := by
    filter_upwards [hMult2] with x hx hxB
    have := hx (mem_closedBall_zero_iff.1 (hBτσ hxB))
    linarith only [this, hCPδ]
  have hbad1 : V.weight (closedBall 0 (σ / 2) ∩
      (V.supportInDomain \ q '' graphOver f (closedBall 0 (σ / 2)))) ≤ ENNReal.ofReal (C6' * E0 * σ ^ n) :=
    le_trans le_self_add hbad
  set Q : ℝ := ∫ x in closedBall τ r, infDist (x - τ) (S : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) ^ 2 ∂V.weight with hQdef
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => sq_nonneg _
  have hGHE : Q ≤ 2 * Real.sqrt 2 ^ n * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖f x - (c + A x)‖ ^ 2) +
      (C14 * d * σ) ^ 2 * (C6' * E0 * σ ^ n) :=
    graph_height_excess n ℓ U V M θ hVM q f c A (σ / 2) r (C14 * d * σ) (C6' * E0 * σ ^ n)
      hr (by linarith only [hrσ, hσ]) hBσ2U hfLip hBτr (by positivity) hmult2 hheight hbad1
  clear_value Q
  have h19e : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖f x - (c + A x)‖ ^ 2 ≤
      CG * (ε + ε) * (C9 * E0) * (σ / 4) ^ (n + 2) :=
    h19 (16 * t) (by positivity) (by linarith only [h16t])
  clear_value r ε
  have ha : (16 * t) ^ (n + 4) * (σ / 4) ^ (n + 2) = (16 * t) ^ 2 * r ^ (n + 2) := by
    calc (16 * t) ^ (n + 4) * (σ / 4) ^ (n + 2)
        = (16 * t) ^ 2 * ((16 * t) ^ (n + 2) * (σ / 4) ^ (n + 2)) := by ring
      _ = (16 * t) ^ 2 * r ^ (n + 2) := by rw [hrdef, ← mul_pow]
  have hb : (4 * t) ^ (n + 2) * σ ^ (n + 2) = r ^ (n + 2) := by
    rw [← mul_pow, hrdef]; congr 1; ring
  have h20a : Q ≤ X * (16 * t) ^ 2 * E0 * r ^ (n + 2) := by
    calc Q ≤ 2 * Real.sqrt 2 ^ n * (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r, ‖f x - (c + A x)‖ ^ 2) +
          (C14 * d * σ) ^ 2 * (C6' * E0 * σ ^ n) := hGHE
      _ ≤ 2 * Real.sqrt 2 ^ n * (CG * (ε + ε) * (C9 * E0) * (σ / 4) ^ (n + 2)) +
          (C14 * d * σ) ^ 2 * (C6' * E0 * σ ^ n) := by gcongr
      _ = 4 * Real.sqrt 2 ^ n * CG * C9 * (16 * t) ^ 2 * E0 * r ^ (n + 2) +
          C14 ^ 2 * C6' * d ^ 2 * E0 * σ ^ (n + 2) := by
          rw [hεdef]; linear_combination (4 * Real.sqrt 2 ^ n * CG * C9 * E0) * ha
      _ ≤ 4 * Real.sqrt 2 ^ n * CG * C9 * (16 * t) ^ 2 * E0 * r ^ (n + 2) +
          C14 ^ 2 * C6' * ((16 * t) ^ 2 * (4 * t) ^ (n + 2)) * E0 * σ ^ (n + 2) := by gcongr
      _ = X * (16 * t) ^ 2 * E0 * r ^ (n + 2) := by
          rw [hXdef]; linear_combination (C14 ^ 2 * C6' * (16 * t) ^ 2 * E0) * hb
  have h20 : V.tiltExcess τ (r / 2) ⟨S, hSdim⟩ ≤ ENNReal.ofReal (C19 * (16 * t) ^ 2 * E0) :=
    decay_tilt_estimate n ℓ hn p hp hn1 hp1 hhs0 hhs_sub CR CP β6 C21 hTEH CG hCG CW hCW C6'
      hC6' C21' hC21'def hC21' ω hωdef hω K1 hK1def hK1 cω hcω hrpow C9 hC9def hC9 C8 C12 C14 X
      hXdef hX C17 hC17def hC17 C18 hC18def hC18 C19 hC19def t ht δε U V H δ ρ hδ hAH T hδβ hCPδ
      hGMC M θ hVM h0spt hBρU hKρ hδt hsδt σ hσ hBσU γ hγdef d hdtest hdC14 hdY ε hε1 hεdef
      hCarr hLow2 P hPm hVP hlow0 T' hT'star hT'E hT'star' htiltfin hT'E' hK k hkdef hk0 hKk
      hKfin hstarfin E0 hE0def hE0star hE0eq hE0a hE0nn hE01 hk2 hksq hE0pos q hq hqT f hfLip0
      hfLip hcarr hHol1 hHσ hint38 hDf c A hA h19 hAnn hA' hcτ S hSdim hSdef τ hτdef hτc htσ hτ
      r hrdef hr hrσ hBτr hBτσ hBσ2U hBτrU hμτ hheight hbad1 Q hQdef hQ0 ha hb h20a
  refine ⟨⟨S, hSdim⟩, ?_⟩
  have hr2 : r / 2 = 2 * (t * σ) := by rw [hrdef]; ring
  have htσ0 : 0 < t * σ := by positivity
  have hmono := tiltExcess_le_of_subset (z := 0) (w := τ) (s := t * σ) (t := r / 2) V ⟨S, hSdim⟩ htσ0
    (by rw [hr2]; linarith only [htσ0])
    (closedBall_subset_closedBall' (by rw [hr2, dist_zero_left]; linarith only [hτ]))
  rw [show r / 2 / (t * σ) = 2 by rw [hr2]; field_simp] at hmono
  calc V.tiltExcess 0 (t * σ) ⟨S, hSdim⟩ ≤ ENNReal.ofReal (2 ^ n) * V.tiltExcess τ (r / 2) ⟨S, hSdim⟩ :=
        hmono
    _ ≤ ENNReal.ofReal (2 ^ n) * ENNReal.ofReal (C19 * (16 * t) ^ 2 * E0) := by gcongr
    _ = ENNReal.ofReal (2 ^ n * 256 * C19 * t ^ 2) * ENNReal.ofReal E0 := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (2 ^ n * 256 * C19 * t ^ 2) * V.tiltExcessStar H p δ 0 σ T := by gcongr

theorem tiltExcess_decay_at_origin {n ℓ : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : (n : ℝ) < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 / 128 → ∃ δ₁ : ℝ, 0 < δ₁ ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin (n + ℓ)))) (V : Varifold n U)
        (H : EuclideanSpace ℝ (Fin (n + ℓ)) → EuclideanSpace ℝ (Fin (n + ℓ))) (δ ρ : ℝ),
        0 < δ → δ ≤ δ₁ → V.allardHypotheses H p δ ρ →
        ∀ T : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
        ∃ S : Grassmannian n (EuclideanSpace ℝ (Fin (n + ℓ))),
          V.tiltExcess 0 (t * (δ * ρ)) S ≤
            ENNReal.ofReal (C * t ^ 2) * V.tiltExcessStar H p δ 0 (δ * ρ) T := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg n) hp
  have hp1 : 1 ≤ p := by linarith only [hn1, hp]
  have hhs0 : ∀ {m k : ℕ} (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      0 ≤ ContinuousLinearMap.hilbertSchmidtInner A A := fun A => hilbertSchmidtInner_self_nonneg A
  have hhs_sub : ∀ {m k : ℕ} (B A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin k)),
      ContinuousLinearMap.hilbertSchmidtInner (B - A) (B - A) ≤
        2 * ContinuousLinearMap.hilbertSchmidtInner B B + 2 * ContinuousLinearMap.hilbertSchmidtInner A A :=
    fun B A => hilbertSchmidtInner_sub_self_le B A
  have hhsle : ∀ A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin ℓ),
      ContinuousLinearMap.hilbertSchmidtInner A A ≤ n * ‖A‖ ^ 2 := fun A => by
    have h := ContinuousLinearMap.hilbertSchmidtInner_self_le_finrank_mul_norm_sq A
    rwa [finrank_euclideanSpace_fin] at h
  obtain ⟨CR, hCR, hSTP⟩ := small_tilt_plane n ℓ hn p hp
  obtain ⟨CP, δP, hCP, hδP, hδP8, hCPδP, hADB⟩ :=
    density_and_multiplicity_bounds_of_allardHypotheses ℓ hn hp
  obtain ⟨β6, C6, hβ6, -, hLAL⟩ := lipschitz_approximation (ℓ := ℓ) hn hp
  obtain ⟨C21, hTEH⟩ := tiltExcess_le_height_add_l2_meanCurvature n
  obtain ⟨CG, hCG, hHAA⟩ := harmonic_affine_approx n ℓ hn
  obtain ⟨CW, hCW, hGWE⟩ :=
    graph_weak_equation n ℓ hn (max C6 1) (le_trans zero_le_one (le_max_right _ _))
  set C6' : ℝ := max C6 1 with hC6'def
  have hC6' : 0 < C6' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set C21' : ℝ := max C21 1 with hC21'def
  have hC21' : 0 < C21' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ω : ℝ := euclideanUnitBallVolume n with hωdef
  have hω : 0 < ω := euclideanUnitBallVolume_pos n
  set K1 : ℝ := 16 * (Analysis.CutoffProfile.derivBound * (8 / 3)) ^ 2 with hK1def
  have hK1 : 0 ≤ K1 := by positivity
  set cω : ℝ := max 1 (2 * ω) with hcωdef
  have hcω : 0 < cω := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hrpow : ∀ r s q : ℝ, 0 < r → r ≤ s → 0 < q → q ≤ p →
      (2 * (ω * r ^ n)) ^ (1 - q / p) * s ^ (q * ((n : ℝ) - p) / p) ≤ cω * r ^ ((n : ℝ) - q) := by
    intro r s q hr hrs hq hqp
    have hs : 0 < s := hr.trans_le hrs
    have ha0 : 0 ≤ 1 - q / p := by rw [sub_nonneg, div_le_one hp0]; exact hqp
    have ha1 : 1 - q / p ≤ 1 := by linarith only [div_pos hq hp0]
    have hb0 : 0 ≤ q - q * n / p := by
      rw [sub_nonneg, mul_div_assoc]
      exact mul_le_of_le_one_right hq.le ((div_le_one hp0).2 hp.le)
    have e1 : (2 * (ω * r ^ n)) ^ (1 - q / p) =
        (2 * ω) ^ (1 - q / p) * (r ^ ((n : ℝ) - q) * r ^ (q - q * n / p)) := by
      rw [show 2 * (ω * r ^ n) = (2 * ω) * r ^ n by ring, Real.mul_rpow (by positivity)
        (by positivity), ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 2
      field_simp
      ring
    have e2 : s ^ (q * ((n : ℝ) - p) / p) = (s ^ (q - q * n / p))⁻¹ := by
      rw [← Real.rpow_neg hs.le]
      congr 1
      field_simp
      ring
    have hrs' : r ^ (q - q * n / p) / s ^ (q - q * n / p) ≤ 1 := by
      rw [← Real.div_rpow hr.le hs.le]
      exact Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hrs hs.le) hb0
    have h2ω : (2 * ω) ^ (1 - q / p) ≤ cω := by
      rcases le_total (2 * ω) 1 with h | h
      · exact (Real.rpow_le_one (by positivity) h ha0).trans (le_max_left _ _)
      · calc (2 * ω) ^ (1 - q / p) ≤ (2 * ω) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h ha1
          _ = 2 * ω := Real.rpow_one _
          _ ≤ cω := le_max_right _ _
    rw [e1, e2]
    calc (2 * ω) ^ (1 - q / p) * (r ^ ((n : ℝ) - q) * r ^ (q - q * n / p)) *
          (s ^ (q - q * n / p))⁻¹
        = (2 * ω) ^ (1 - q / p) * r ^ ((n : ℝ) - q) *
            (r ^ (q - q * n / p) / s ^ (q - q * n / p)) := by ring
      _ ≤ cω * r ^ ((n : ℝ) - q) * 1 := by gcongr
      _ = cω * r ^ ((n : ℝ) - q) := mul_one _
  clear_value cω ω
  set C4 : ℝ := CR + 1 with hC4def
  have hC4 : 0 < C4 := by positivity
  set C9 : ℝ := 4 ^ n * CW with hC9def
  have hC9 : 0 < C9 := by positivity
  set C8 : ℝ := Real.sqrt C4 + cω + CP with hC8def
  have hC8 : 0 < C8 := by positivity
  set C11 : ℝ := CG * (CR + Real.sqrt C9 * Real.sqrt C4 / 4) with hC11def
  have hC11 : 0 < C11 := by positivity
  set C12 : ℝ := CG * Real.sqrt C9 with hC12def
  have hC12 : 0 < C12 := by positivity
  set C14 : ℝ := CR + C12 * Real.sqrt C4 + C11 with hC14def
  have hC14 : 0 < C14 := by positivity
  set X : ℝ := 4 * Real.sqrt 2 ^ n * CG * C9 + C14 ^ 2 * C6' with hXdef
  have hX : 0 < X := by positivity
  set C17 : ℝ := Real.sqrt (CG * C9) + Real.sqrt (CW + C12 ^ 2) with hC17def
  have hC17 : 0 ≤ C17 := by positivity
  set C18 : ℝ := 2 * C17 + 4 * C6' / ω with hC18def
  have hC18 : 0 ≤ C18 := by positivity
  set C19 : ℝ := C21' * (X + cω) + 2 * K1 * X + 2 * C18 * cω with hC19def
  have hC19 : 0 < C19 := by positivity
  clear_value C19 C18 C17 X C14 C12 C11 C8 C9 C4 C21' C6' K1
  refine ⟨2 ^ n * 256 * C19, by positivity, fun t ht ht128 => ?_⟩
  have h16t : 16 * t ≤ 1 / 8 := by linarith only [ht128]
  set ε : ℝ := (16 * t) ^ (n + 4) with hεdef
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    calc ε = (16 * t) ^ (n + 4) := rfl
      _ ≤ (16 * t) ^ 1 :=
        pow_le_pow_of_le_one (by positivity) (by linarith only [h16t]) (by omega)
      _ < 1 := by rw [pow_one]; linarith only [h16t]
  obtain ⟨δε, hδε, hHAAε⟩ := hHAA ε hε0 hε1
  clear hHAA
  set κ₀ : ℝ := min (1 / C4) (min (1 / (16 * CR)) (min (δε * Real.sqrt C9 / (4 ^ n * CW * C8))
    (min (t / C11) (min (1 / (32 * C14)) (min ((16 * t) ^ 2 * (4 * t) ^ (n + 2))
      (t * (16 * t) ^ 2)))))) with hκ₀def
  have hκ₀ : 0 < κ₀ := by
    simp only [hκ₀def, lt_min_iff]
    exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity⟩
  have hκ1 : κ₀ ≤ 1 / C4 := min_le_left _ _
  have hκ2 : κ₀ ≤ 1 / (16 * CR) := (min_le_right _ _).trans (min_le_left _ _)
  have hκ3 : κ₀ ≤ δε * Real.sqrt C9 / (4 ^ n * CW * C8) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ4 : κ₀ ≤ t / C11 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hκ5 : κ₀ ≤ 1 / (32 * C14) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hκ6 : κ₀ ≤ (16 * t) ^ 2 * (4 * t) ^ (n + 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hκ7 : κ₀ ≤ t * (16 * t) ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  clear_value κ₀
  refine ⟨min δP (min (β6 ^ (2 * n + 2)) (κ₀ ^ (2 * n + 2))), by positivity, ?_⟩
  intro U V H δ ρ hδ hδ₁ hAH T
  have hδP' : δ ≤ δP := hδ₁.trans (min_le_left _ _)
  have hδβ : δ ≤ β6 ^ (2 * n + 2) := hδ₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδκ : δ ≤ κ₀ ^ (2 * n + 2) := hδ₁.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ8 : δ ≤ 1 / 8 := hδP'.trans hδP8
  have hδ1 : δ ≤ 1 := by linarith only [hδ8]
  have hCPδ : CP * δ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hδP' hCP.le).trans hCPδP
  clear hδ₁ hCPδP hδP8
  obtain ⟨hρ, hGMC, ⟨M, θ, hVM, hθ1M⟩, h0spt, hBρU, -, hKρ⟩ := id hAH
  have hθ1 : ∀ᵐ x ∂V.weight, 1 ≤ θ x := hVM.ae_of_ae_restrict hθ1M
  set σ : ℝ := δ * ρ with hσdef
  have hσ : 0 < σ := mul_pos hδ hρ
  have hσρ : σ ≤ ρ / 8 := by
    have := mul_le_mul_of_nonneg_right hδ8 hρ.le
    rw [hσdef]; linarith only [this]
  have h3σ : ∀ x : ℝ, x ≤ σ → x ≤ 3 * δ * ρ := fun x hx => by
    have : 3 * δ * ρ = 3 * σ := by rw [hσdef]; ring
    rw [this]; linarith only [hx, hσ]
  have hBσU : closedBall (0 : EuclideanSpace ℝ (Fin (n + ℓ))) σ ⊆ U :=
    (closedBall_subset_closedBall (by linarith only [hσρ, hρ])).trans hBρU
  set γ : ℝ := 1 / (2 * (n : ℝ) + 2) with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγ2 : γ * 2 ≤ 1 := by
    rw [hγdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith only [hn1]
  set d : ℝ := δ ^ γ with hddef
  have hd0 : 0 < d := Real.rpow_pos_of_pos hδ γ
  have hd1 : d ≤ 1 := Real.rpow_le_one hδ.le hδ1 hγ0.le
  have hδd2 : δ ≤ d ^ 2 := by
    rw [hddef, ← Real.rpow_mul_natCast hδ.le]
    calc δ = δ ^ (1 : ℝ) := (Real.rpow_one δ).symm
      _ ≤ δ ^ (γ * ((2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by push_cast; linarith only [hγ2])
  have hd2d : d ^ 2 ≤ d := by rw [sq]; exact mul_le_of_le_one_right hd0.le hd1
  have hδd : δ ≤ d := hδd2.trans hd2d
  have hsδ : Real.sqrt δ ≤ d := by
    rw [Real.sqrt_eq_rpow, hddef]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hγ2])
  have hdκ : d ≤ κ₀ := by
    calc d = δ ^ γ := rfl
      _ ≤ (κ₀ ^ (2 * n + 2)) ^ γ := Real.rpow_le_rpow hδ.le hδκ hγ0.le
      _ = κ₀ := by
        rw [show γ = ((2 * n + 2 : ℕ) : ℝ)⁻¹ by rw [hγdef]; push_cast; ring]
        exact Real.pow_rpow_inv_natCast hκ₀.le (by omega)
  have hdC4 : C4 * d ^ 2 ≤ 1 := by
    calc C4 * d ^ 2 ≤ C4 * d := by gcongr
      _ ≤ C4 * (1 / C4) := by gcongr; exact hdκ.trans hκ1
      _ = 1 := by field_simp
  have hdCR : CR * d ≤ 1 / 16 := by
    calc CR * d ≤ CR * (1 / (16 * CR)) := by gcongr; exact hdκ.trans hκ2
      _ = 1 / 16 := by field_simp
  have hdtest : CW * C8 * d * 4 ^ n ≤ δε * Real.sqrt C9 := by
    calc CW * C8 * d * 4 ^ n = (4 ^ n * CW * C8) * d := by ring
      _ ≤ (4 ^ n * CW * C8) * (δε * Real.sqrt C9 / (4 ^ n * CW * C8)) := by
          gcongr; exact hdκ.trans hκ3
      _ = δε * Real.sqrt C9 := by field_simp
  have hdC11 : C11 * d ≤ t := by
    calc C11 * d ≤ C11 * (t / C11) := by gcongr; exact hdκ.trans hκ4
      _ = t := by field_simp
  have hdC14 : C14 * d ≤ 1 / 32 := by
    calc C14 * d ≤ C14 * (1 / (32 * C14)) := by gcongr; exact hdκ.trans hκ5
      _ = 1 / 32 := by field_simp
  have hdY : d ^ 2 ≤ (16 * t) ^ 2 * (4 * t) ^ (n + 2) := hd2d.trans (hdκ.trans hκ6)
  have hδt : δ ≤ (16 * t) ^ 2 :=
    hδd.trans (hdκ.trans (hκ7.trans
      (mul_le_of_le_one_left (by positivity) (by linarith only [ht128]))))
  have hsδt : Real.sqrt δ ≤ t * (16 * t) ^ 2 := hsδ.trans (hdκ.trans hκ7)
  clear hdκ hδκ hκ1 hκ2 hκ3 hκ4 hκ5 hκ6 hκ7 hκ₀ hκ₀def κ₀ hγ0 hγ2
  exact decay_core n ℓ hn p hp hn1 hp0 hp1 hhs0 hhs_sub hhsle CR hCR CP δP hCP β6 C6 C21 hTEH CG
    hCG CW hCW C6' hGWE hC6'def hC6' C21' hC21'def hC21' ω hADB hωdef hω K1 hK1def hK1 cω hcω
    hrpow C4 hC4def hC4 C9 hC9def hC9 C8 hC8def hC8 C11 hC11def C12 hC12def hC12 C14 hC14def
    hC14 X hXdef hX C17 hC17def hC17 C18 hC18def hC18 C19 hC19def hC19 t ht ht128 h16t ε hεdef
    hε0 hε1 δε hHAAε U V H δ ρ hδ hAH T hδP' hδβ hδ8 hCPδ hρ hGMC M θ hVM h0spt hBρU hKρ hθ1 σ
    hσdef hσ hσρ h3σ hBσU γ hLAL hSTP hγdef d hddef hd0 hd1 hδd2 hd2d hδd hsδ hdC4 hdCR hdtest
    hdC11 hdC14 hdY hδt hsδt

end DifferentialGeometry.Analysis.GeometricMeasure.Allard

end
