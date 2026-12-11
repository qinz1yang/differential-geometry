module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor


private theorem s16j_metricTensorField_cyl_sub {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    metricTensorField (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) a) -
        metricTensorField (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) b) =
      (2 * (b - a)) • (metricTensorField (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) 0) -
        metricTensorField (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (1 / 2))) := by
  ext x v
  simp only [ContMDiffSection.coe_sub, ContMDiffSection.coe_smul, Pi.sub_apply, Pi.smul_apply]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply,
    metricTensorField_apply, metricTensorField_apply, metricTensorField_apply,
    metricTensorField_apply, shrinkingCylinderMetric_inner ha, shrinkingCylinderMetric_inner hb,
    shrinkingCylinderMetric_inner (by norm_num : (0 : ℝ) < 1),
    shrinkingCylinderMetric_inner (by norm_num : (1 / 2 : ℝ) < 1), smul_eq_mul]
  ring

theorem metricDerivNorm_shrinkingCylinder_slices (q : ℕ) {a b : ℝ} (ha : a < 1)
    (hb : b < 1) (R : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
    (z : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) :
    metricDerivNorm q (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) a)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) b) R z =
      |2 * (b - a)| * metricDerivNorm q (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) 0)
        (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (1 / 2)) R z := by
  have key (f₁ f₂ : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) :
      Convergence.CovariantDerivative.metricCovDeriv f₁ R q z - Convergence.CovariantDerivative.metricCovDeriv f₂ R q z =
        (Convergence.CovariantDerivative.covDerivOfField R (metricTensorField f₁ - metricTensorField f₂) q) z := by
    rw [Convergence.CovariantDerivative.covDerivOfField_sub, Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField f₁ R q,
      Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField f₂ R q]
    rfl
  unfold metricDerivNorm metricDiffCovDerivAt
  rw [key, key, s16j_metricTensorField_cyl_sub ha hb, Convergence.CovariantDerivative.covDerivOfField_smul]
  exact TensorInner.Tensor0S.sqrt_normSq0S_smul R z (q + 2) _ _

theorem StandardSolution.exists_far_radial_cylinder_close
    {Θ : ℝ} (hΘ : Θ < 1) (p : ℕ) {η : ℝ} (hη : 0 < η) (L : ℝ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (S : StandardSolution) (T : ℝ), T ∈ Icc 0 Θ →
      ∀ x : EuclideanSpace ℝ (Fin 3), D ≤ ‖x‖ →
      ∃ (F : PartialDiffeomorph DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (𝓡 3) DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder
          (EuclideanSpace ℝ (Fin 3)) ∞)
        (G : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder)
        (U : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder),
        (∀ z, F z = (‖x‖ + z.2) • Geometry.Neck.StandardCap.pointedInitialRotation x z.1.val) ∧
        IsOpen U ∧ (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) ×ˢ Icc (-L) L ⊆ U ∧ U ⊆ F.source ∧
        (∀ z ∈ U, ∀ v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel z,
          G.inner z v w = (S.val.metric T).inner (F z)
            (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (𝓡 3) F z v)
            (mfderiv DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (𝓡 3) F z w)) ∧
        ∀ q ≤ p, ∀ z ∈ (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) ×ˢ Icc (-L) L,
          metricDerivNorm q G (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) T)
            (shrinkingCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) T) z < η := by
  by_contra hcon
  push Not at hcon
  choose S t ht x hx hbad using fun n : ℕ => hcon ((n : ℝ) + 1) (by positivity)
  obtain ⟨s, hsI, φ, hφ, hlim⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) Θ)).tendsto_subseq ht
  have hτ : 0 < max Θ (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hτ1 : max Θ (1 / 2) < 1 := max_lt hΘ (by norm_num)
  have htime : ∀ n, (t ∘ φ) n ∈ Icc 0 (max Θ (1 / 2)) := fun n =>
    Icc_subset_Icc_right (le_max_left _ _) (ht (φ n))
  have hescape : Tendsto (fun n => (riemannianEDistOf ((S (φ n)).val.metric 0) 0
      (x (φ n))).toReal) atTop atTop := by
    have heq : ∀ n, (riemannianEDistOf ((S (φ n)).val.metric 0) 0 (x (φ n))).toReal =
        ‖x (φ n)‖ := by
      intro n
      rw [(S (φ n)).val.initial, Geometry.Neck.StandardCap.distance_zero]
    simp only [heq]
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h1 := hx (φ n)
    have h2 : (n : ℝ) ≤ φ n := by exact_mod_cast hφ.id_le n
    linarith
  obtain ⟨ψ, G, F, hψ, hconv, hFform, hloc⟩ :=
    exists_standard_cylinder_metric_subsequence_at_tendsto_time hτ hτ1 (S ∘ φ) (x ∘ φ)
      (t ∘ φ) htime hlim hescape
  have hs1 : s < 1 := lt_of_le_of_lt hsI.2 hΘ
  let cs := shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) s
  have hconv' := hconv.change_reference cs
  let K : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) ×ˢ Icc (-L) L
  let K' : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) ×ˢ Icc (-(L + 1)) (L + 1)
  let u : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := (univ : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) ×ˢ Ioo (-(L + 1)) (L + 1)
  have hK : IsCompact K := isCompact_univ.prod isCompact_Icc
  have hK' : IsCompact K' := isCompact_univ.prod isCompact_Icc
  have hu : IsOpen u := isOpen_univ.prod isOpen_Ioo
  have huK' : u ⊆ K' := prod_mono subset_rfl Ioo_subset_Icc_self
  have hKu : K ⊆ u := prod_mono subset_rfl (Icc_subset_Ioo (by linarith) (by linarith))
  obtain ⟨δ, hδ, hδ1, hδdim, hδbud⟩ :=
    Convergence.CovariantDerivative.Norm.exists_metric_reference_change_delta (E := EuclideanSpace ℝ (Fin 2) × ℝ) p (half_pos hη)
  obtain ⟨n0, hn0⟩ := hconv' K' hK' p δ hδ
  obtain ⟨B, hB, hBb⟩ := Convergence.CovariantDerivative.metricDerivNorm_bddOn hK' p (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) 0)
    (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (1 / 2)) cs
  have htend : Tendsto (fun n => t (φ (ψ n))) atTop (𝓝 s) := hlim.comp hψ.tendsto_atTop
  obtain ⟨n1, hn1⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp htend) (δ / (2 * (B + 1))) (by positivity))
  obtain ⟨n2, hn2⟩ := eventually_atTop.mp (hloc K hK)
  let n := max n0 (max n1 n2)
  obtain ⟨U, hU, hKU, hUs, hGU⟩ := hn2 n ((le_max_right _ _).trans (le_max_right _ _))
  let m := φ (ψ n)
  have htm : t m < 1 := (ht m).2.trans_lt hΘ
  obtain ⟨q, hq, z, hz, hbig⟩ := hbad m (F n) (G n) U (hFform n) hU hKU hUs hGU
  have hA : ∀ y ∈ u, ∀ j, j ≤ p → metricDerivNorm j (G n) cs cs y ≤ δ := fun y hy j hj =>
    (Convergence.CovariantDerivative.derivNorm_le_sup hK' hj _ _ _ (huK' hy)).trans (hn0 n (le_max_left _ _)).le
  have hdt : |t m - s| < δ / (2 * (B + 1)) := by
    have := hn1 n ((le_max_left _ _).trans (le_max_right _ _))
    rwa [Real.dist_eq] at this
  have hInf : ∀ y ∈ u, ∀ j, j ≤ p →
      metricDerivNorm j (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (t m)) cs cs y ≤ δ := by
    intro y hy j hj
    rw [metricDerivNorm_shrinkingCylinder_slices j htm hs1]
    have h2 : |2 * (s - t m)| = 2 * |t m - s| := by
      rw [abs_mul, abs_of_pos two_pos, abs_sub_comm]
    have hb := hBb j hj y (huK' hy)
    have hn : 0 ≤ metricDerivNorm j (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) 0)
        (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (1 / 2)) cs y := Real.sqrt_nonneg _
    have hfrac : δ / (2 * (B + 1)) * (2 * B) ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    rw [h2]
    calc 2 * |t m - s| * metricDerivNorm j (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) 0)
          (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (1 / 2)) cs y
        ≤ 2 * (δ / (2 * (B + 1))) * B :=
          mul_le_mul (by linarith) hb hn (by positivity)
      _ ≤ δ := by linarith
  have hfin := Convergence.CovariantDerivative.Norm.metric_deriv_norm_reference_change_le hu (G n)
    (shrinkingCylinderMetric (E := (EuclideanSpace ℝ (Fin 3))) (t m)) cs p hδ.le hδ1.le hδdim hδbud hA hInf z
    (hKu hz) q hq
  linarith

end DifferentialGeometry.RicciFlow
