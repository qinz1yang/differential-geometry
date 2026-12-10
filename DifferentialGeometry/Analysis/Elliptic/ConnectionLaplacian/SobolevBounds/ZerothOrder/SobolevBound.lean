module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Components.Measurability
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartRepresentationBounds.Euclidean.DerivativeComparison
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Defs
public import DifferentialGeometry.Analysis.Sobolev.Tensor.PartitionOfUnity.WeightedNorm
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.RawConnLapL2SobolevBounds.RawTensorConnLapWtwokTwoZeroSquaredAggregate
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.FirstDerivativeRepresentation
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.SmoothCoefficientFormula
public import DifferentialGeometry.Analysis.Elliptic.BoundedCoefficientEstimate
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.PointwiseBounds.UniformChartCoefficients
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.PartitionOfUnityL2
public import DifferentialGeometry.Analysis.Calculus.Manifold.AtlasUniformBounds
public import DifferentialGeometry.Analysis.Sobolev.Tensor.Chart.Components
public import DifferentialGeometry.Geometry.Metric.Coordinates.LowerAllUpperIndices

@[expose] public section

section SectionUniformChartCoefficientsSource
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.WeakSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

omit [BoundarylessManifold I M] in
theorem rawTensorConnLap_chartα_coeffs_uniform_bound_on_pouTsupport_T0_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (idx : Fin r → Fin (Module.finrank ℝ E))
    (jdx : Fin s → Fin (Module.finrank ℝ E)) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T₀ : SmoothCcTensor g r s),
        ∀ (b : M),
          b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
            chartLeviCivitaGoodSet (I := I) α →
          (tensorChartComponentRaw (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b) ^ 2 ≤
            K * (∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
                  ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
                    ((‖iteratedFDeriv ℝ 2
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T₀ α Idx' Jdx'))
                        ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
                    (‖fderiv ℝ
                        (Integration.Measure.Chart.chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T₀ α Idx' Jdx'))
                        ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
                    (Integration.Measure.Chart.chartPushedRaw I α
                       (tensorChartComponentRaw (I := I) (M := M) g r s
                         T₀ α Idx' Jdx')
                       ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2)) := by
  classical
  let n : ℕ := Module.finrank ℝ E
  let cardI : ℕ := Fintype.card (Fin r → Fin (Module.finrank ℝ E))
  let cardJ : ℕ := Fintype.card (Fin s → Fin (Module.finrank ℝ E))
  let K_set : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    (fun b : M => (toEuclidean (E := E)) ((extChartAt I α) b)) ''
      tsupport (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  have hK_compact : IsCompact K_set :=
    pouTsupport_image_isCompact (I := I) (M := M) α
  have hK_sub : K_set ⊆ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α :=
    pouTsupport_image_subset_chartTargetEuclid (I := I) (M := M) α
  obtain ⟨C_2, C_1, C_0, hC2_cd, hC1_cd, hC0_cd, hformula⟩ :=
    rawTensorConnLap_chartα_raw_eq_T₀_linear_formula
      (I := I) (M := M) g r s α idx jdx
  have h_each_C2 : ∀ kl : Fin n × Fin n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ K_set, |C_2 kl.1 kl.2 y| ≤ C := by
    intro kl
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (hC2_cd kl.1 kl.2)
  choose C2_fn hC2_fn_nn hC2_fn_bd using h_each_C2
  have h_each_C1 : ∀ (q : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) ×
    Fin n),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ K_set, |C_1 q.1 q.2.1 q.2.2 y| ≤ C := by
    intro q
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (hC1_cd q.1 q.2.1 q.2.2)
  choose C1_fn hC1_fn_nn hC1_fn_bd using h_each_C1
  have h_each_C0 : ∀ (p : (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ y ∈ K_set, |C_0 p.1 p.2 y| ≤ C := by
    intro p
    exact exists_sup_bound_of_contDiffOn_on_compact_subset hK_compact hK_sub
      (hC0_cd p.1 p.2)
  choose C0_fn hC0_fn_nn hC0_fn_bd using h_each_C0
  let B2 : ℝ :=
    (Finset.univ : Finset (Fin n × Fin n)).sup' Finset.univ_nonempty C2_fn
  have hB2_nn : 0 ≤ B2 := by
    rcases Finset.univ_nonempty (α := Fin n × Fin n) with ⟨kl₀, _⟩
    exact (hC2_fn_nn kl₀).trans
      (Finset.le_sup'_of_le C2_fn (Finset.mem_univ kl₀) (le_refl _))
  have hB2_bd : ∀ k l : Fin n, ∀ y ∈ K_set, |C_2 k l y| ≤ B2 := by
    intro k l y hy
    have h := hC2_fn_bd ⟨k, l⟩ y hy
    exact h.trans
      (Finset.le_sup'_of_le C2_fn (Finset.mem_univ (⟨k, l⟩ : Fin n × Fin n))
        (le_refl _))
  let B1 : ℝ :=
    ((Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))
      × Fin n))).sup'
      Finset.univ_nonempty C1_fn
  have hB1_nn : 0 ≤ B1 := by
    rcases Finset.univ_nonempty
      (α := (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) × Fin n) with
        ⟨q₀, _⟩
    exact (hC1_fn_nn q₀).trans
      (Finset.le_sup'_of_le C1_fn (Finset.mem_univ q₀) (le_refl _))
  have hB1_bd : ∀ (I' : Fin r → Fin (Module.finrank ℝ E)) (J' : Fin s → Fin (Module.finrank ℝ E))
    (m : Fin n),
      ∀ y ∈ K_set, |C_1 I' J' m y| ≤ B1 := by
    intro I' J' m y hy
    have h := hC1_fn_bd ⟨I', J', m⟩ y hy
    exact h.trans
      (Finset.le_sup'_of_le C1_fn
        (Finset.mem_univ (⟨I', J', m⟩ :
          (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E)) × Fin n))
            (le_refl _))
  let B0 : ℝ :=
    ((Finset.univ : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))))).sup'
      Finset.univ_nonempty C0_fn
  have hB0_nn : 0 ≤ B0 := by
    rcases Finset.univ_nonempty
      (α := (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))) with ⟨p₀, _⟩
    exact (hC0_fn_nn p₀).trans
      (Finset.le_sup'_of_le C0_fn (Finset.mem_univ p₀) (le_refl _))
  have hB0_bd : ∀ (I' : Fin r → Fin (Module.finrank ℝ E)) (J' : Fin s → Fin (Module.finrank ℝ E)),
      ∀ y ∈ K_set, |C_0 I' J' y| ≤ B0 := by
    intro I' J' y hy
    have h := hC0_fn_bd ⟨I', J'⟩ y hy
    exact h.trans
      (Finset.le_sup'_of_le C0_fn
        (Finset.mem_univ (⟨I', J'⟩ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E))))
        (le_refl _))
  refine ⟨3 * ((n : ℝ) ^ 4 * B2 ^ 2 +
      (cardI : ℝ) * (cardJ : ℝ) * (n : ℝ) ^ 2 * B1 ^ 2 +
      (cardI : ℝ) * (cardJ : ℝ) * B0 ^ 2),
    mul_nonneg (by norm_num)
      (add_nonneg
        (add_nonneg
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) 4) (sq_nonneg B2))
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg cardI) (Nat.cast_nonneg cardJ))
              (sq_nonneg (n : ℝ)))
            (sq_nonneg B1)))
        (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg cardI) (Nat.cast_nonneg cardJ))
          (sq_nonneg B0))), ?_⟩
  intro T₀ b hb_inter
  let y := (toEuclidean (E := E)) ((extChartAt I α) b)
  have hy_K : y ∈ K_set := ⟨b, hb_inter.1, rfl⟩
  have hy_mem_nhds : Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α ∈ nhds y :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).mem_nhds (hK_sub hy_K)
  have hf : ContDiffAt ℝ 2
      (Integration.Measure.Chart.chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx)) y :=
    ((chartPushedRaw_tensorChartComponentRaw_contDiffOn
      (I := I) (M := M) g r s T₀ α idx jdx).contDiffAt hy_mem_nhds).of_le (by decide)
  rw [hformula T₀ hb_inter]
  simp only [DifferentialGeometry.Geometry.Coordinates.euclidPartial]
  exact bounded_coefficient_second_order_operator_sq_le_jet_norm
    (fun k l => C_2 k l y) (fun I' J' m => C_1 I' J' m y)
    (fun I' J' => C_0 I' J' y) B2 B1 B0 hB2_nn hB1_nn
    (fun k l => hB2_bd k l y hy_K)
    (fun I' J' m => hB1_bd I' J' m y hy_K)
    (fun I' J' => hB0_bd I' J' y hy_K)
    (fun I' J' => Integration.Measure.Chart.chartPushedRaw I α
      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y idx jdx hf

end Elliptic
end Analysis
end DifferentialGeometry

end
end SectionUniformChartCoefficientsSource

section L2BoundSource
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open MeasureTheory
open scoped Manifold Topology Bundle ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance ConnectionLaplacian.SobolevBounds.ZerothOrder.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def chartSobolevSectionNormPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    ℝ≥0∞ :=
  ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
    ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
      ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
        ENNReal.ofReal
          (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
            (fun b : M => T.toSection b) y)
      ∂(volume : Measure EuclN)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
@[simp] lemma chartSobolevSectionNormPou_def
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    chartSobolevSectionNormPou (I := I) (M := M) g r s T =
      ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
            ENNReal.ofReal
              (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
                (fun b : M => T.toSection b) y)
          ∂(volume : Measure EuclN) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma normSq_section_le_card_mul_sum_pou_sq_mul_normSq
    {r s : ℕ} (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    (‖T x‖ ^ 2 : ℝ) ≤
      ((Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)).card : ℝ) *
        ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
          ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
            ‖T x‖ ^ 2 := by
  classical
  set v : ℝ := ‖T x‖ with hv_def
  set sset : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) with hs_def
  have h_sum :=
    Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) x
  have hv_sq_eq :
      v ^ 2 = (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := by
    have heq : ∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v = v := by
      rw [← Finset.sum_mul, h_sum, one_mul]
    rw [heq]
  have hCS : (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 ≤
      (sset.card : ℝ) *
        ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := by
    have hbase := Finset.sum_mul_sq_le_sq_mul_sq sset
      (fun _ : M => (1 : ℝ))
      (fun α : M => (chartAtlasPOU I M α : M → ℝ) x * v)
    simp only [one_mul, one_pow] at hbase
    have h_sum_one : (∑ _α ∈ sset, (1 : ℝ)) = (sset.card : ℝ) := by simp
    rw [h_sum_one] at hbase
    exact hbase
  have h_factor_eq : ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 =
      ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 * v ^ 2 :=
    Finset.sum_congr rfl (fun α _ => by ring)
  rw [h_factor_eq] at hCS
  calc (‖T x‖ ^ 2 : ℝ)
      = v ^ 2 := rfl
    _ = (∑ α ∈ sset, (chartAtlasPOU I M α : M → ℝ) x * v) ^ 2 := hv_sq_eq
    _ ≤ (sset.card : ℝ) *
          ∑ α ∈ sset, ((chartAtlasPOU I M α : M → ℝ) x) ^ 2 * v ^ 2 := hCS

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma manifold_lintegral_pou_sq_section_normSq_eq_chartTarget
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g r s)
    (hsec_meas :
      Measurable (fun x : M => ‖T.toSection x‖ ^ 2))
    (α : M) :
    ∫⁻ x,
        ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
            ‖T.toSection x‖ ^ 2)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
        ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
              (Integration.Measure.Chart.chartDensity g α
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2 *
                ‖T.toSection
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ^ 2)
          ∂(volume : Measure EuclN) := by
  classical
  set F : M → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
      ‖T.toSection x‖ ^ 2) with hF_def
  have hF_meas : Measurable F := by
    rw [hF_def]
    exact ENNReal.measurable_ofReal.comp
      ((((chartAtlasPOU I M α)).contMDiff.continuous.measurable.pow_const 2).mul hsec_meas)
  have hF_support : ∀ x : M, x ∉ (chartAt H α).source → F x = 0 := by
    intro x hx
    have hρ_zero : (chartAtlasPOU I M α : M → ℝ) x = 0 := by
      have hsub : tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆ (chartAt H α).source :=
        chartAtlasPOU_isSubordinate (I := I) (M := M) α
      have hx_notsupp : x ∉ tsupport
          ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := fun hc => hx (hsub hc)
      exact image_eq_zero_of_notMem_tsupport hx_notsupp
    change ENNReal.ofReal (((chartAtlasPOU I M α : M → ℝ) x) ^ 2 *
      ‖T.toSection x‖ ^ 2) = 0
    rw [hρ_zero]
    simp
  rw [show riemannianVolumeMeasure (I := I) (M := M) g =
      riemannianMeasure (I := I) g (chartAtlasPOU I M) from rfl]
  rw [Integration.Measure.Chart.riemannianMeasure_lintegral_eq_chartLocalMeasure_of_supportIn
      (I := I) (M := M) g α hF_meas hF_support]
  rw [Integration.Measure.Chart.chartLocalMeasure_lintegral_eq_chartTargetEuclid
      (I := I) (M := M) g α hF_meas]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma section_normSq_apply_eq_pushedNormSq
    {r s : ℕ} (g : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g r s)
    (α : M) {y : EuclN}
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    (‖T.toSection ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))‖ ^ 2
        : ℝ) =
      Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
        (fun b : M => T.toSection b) y := by
  classical
  rw [Integration.Chart.Measure.tensorTrivProjPushedNormSq_apply_of_mem
      (I := I) (M := M) r s α
      (fun b : M => T.toSection b) hy]
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem tensorSection_L2NormSq_le_chartSobolevSectionNormPou
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (T : SmoothCcTensor g r s),
        Measurable (fun x : M => ‖T.toSection x‖ ^ 2) →
          ∫⁻ x, (‖T.toSection x‖ₑ : ℝ≥0∞) ^ 2
              ∂(riemannianVolumeMeasure (I := I) (M := M) g) ≤
            ENNReal.ofReal
                (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) *
              chartSobolevSectionNormPou (I := I) (M := M) g r s T := by
  classical
  refine ⟨chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g,
    chartSobolevRawNormPouBridgeConstant_nonneg (I := I) (M := M) g, ?_⟩
  intro T hsec_meas
  let μ : Measure M := riemannianVolumeMeasure (I := I) (M := M) g
  let Sfin : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)
  let cE : ℝ := (Integration.Measure.Chart.euclideanHaarFactor E : ℝ)
  let D : M → ℝ := fun α => chartDensitySupPou (I := I) (M := M) g α + 1
  let f : M → ℝ := fun x => ‖T.toSection x‖ ^ 2
  let ρ : M → M → ℝ := fun α x => (chartAtlasPOU I M α : M → ℝ) x
  let X : M → EuclN → M := fun α y =>
    (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  let W : M → M → ℝ := fun α x => (ρ α x) ^ 2 * f x
  let Q : M → EuclN → ℝ≥0∞ := fun α y =>
    ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) ^ 2) *
      ENNReal.ofReal
        (Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
          (fun b : M => T.toSection b) y)
  let J : M → ℝ≥0∞ := fun α =>
    ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α, Q α y
      ∂(volume : Measure EuclN)
  let K : ℝ := cE * ∑ α ∈ Sfin, D α
  have hcE_nn : 0 ≤ cE := (Integration.Measure.Chart.euclideanHaarFactor_pos (E := E)).le
  have hD_nn : ∀ α, 0 ≤ D α := fun α =>
    add_nonneg (chartDensitySupPou_nonneg (I := I) (M := M) g α) zero_le_one
  have hW_nn : ∀ α x, 0 ≤ W α x := fun α x =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hW_meas : ∀ α, Measurable (fun x => ENNReal.ofReal (W α x)) := by
    intro α
    have hρ_meas : Measurable (fun x : M => (chartAtlasPOU I M α : M → ℝ) x) :=
      (chartAtlasPOU I M α).contMDiff.continuous.measurable
    exact ENNReal.measurable_ofReal.comp ((hρ_meas.pow_const 2).mul hsec_meas)
  have henorm_sq :
      (fun x : M => (‖T.toSection x‖ₑ : ℝ≥0∞) ^ 2) =
        (fun x : M => ENNReal.ofReal (‖T.toSection x‖ ^ 2)) := by
    funext x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [henorm_sq]
  have hpointwise : ∀ x : M,
      ENNReal.ofReal (f x) ≤
        ENNReal.ofReal (Sfin.card : ℝ) *
          ∑ α ∈ Sfin, ENNReal.ofReal (W α x) := by
    intro x
    exact (ENNReal.ofReal_le_ofReal
      (normSq_section_le_card_mul_sum_pou_sq_mul_normSq
        (I := I) (M := M) (r := r) (s := s) (fun b => T.toSection b) x)).trans_eq
      ((ENNReal.ofReal_mul (Nat.cast_nonneg _)).trans
        (congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Sfin.card : ℝ) * z)
          (ENNReal.ofReal_sum_of_nonneg (fun α _ => hW_nn α x))))
  have hman :
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
        ENNReal.ofReal (Sfin.card : ℝ) *
          ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (W α x) ∂μ := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (Sfin.card : ℝ) *
          ∑ α ∈ Sfin, ENNReal.ofReal (W α x) ∂μ := lintegral_mono hpointwise
      _ = ENNReal.ofReal (Sfin.card : ℝ) *
          ∫⁻ x, ∑ α ∈ Sfin, ENNReal.ofReal (W α x) ∂μ := by
        apply MeasureTheory.lintegral_const_mul'
        exact ENNReal.ofReal_ne_top
      _ = _ := congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (Sfin.card : ℝ) * z)
        (lintegral_finsetSum _ (fun α _ => hW_meas α))
  have hchart : ∀ α ∈ Sfin,
      ∫⁻ x, ENNReal.ofReal (W α x) ∂μ ≤ ENNReal.ofReal (cE * D α) * J α := by
    intro α hα
    have h_support_ne : (tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ)).Nonempty := by
      change α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) at hα
      rw [Integration.Measure.Family.chartAtlasPOU_finset_mem] at hα
      exact hα.mono (subset_tsupport _)
    let F : EuclN → ℝ≥0∞ := fun y =>
      ENNReal.ofReal (Integration.Measure.Chart.chartDensity g α (X α y)) * ENNReal.ofReal (W α (X α y))
    have hpt : ∀ y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
        F y ≤ ENNReal.ofReal (D α) * Q α y := by
      intro y hy
      have hnorm :
          Integration.Chart.Measure.tensorTrivProjPushedNormSq (I := I) (M := M) r s α
            (fun b : M => T.toSection b) y = f (X α y) :=
        (section_normSq_apply_eq_pushedNormSq
          (I := I) (M := M) (r := r) (s := s) g T α hy).symm
      have hQ : Q α y = ENNReal.ofReal ((ρ α (X α y)) ^ 2) *
          ENNReal.ofReal (f (X α y)) :=
        congrArg (fun z : ℝ => ENNReal.ofReal ((ρ α (X α y)) ^ 2) *
          ENNReal.ofReal z) hnorm
      change ENNReal.ofReal (Integration.Measure.Chart.chartDensity g α (X α y)) *
          ENNReal.ofReal ((ρ α (X α y)) ^ 2 * f (X α y)) ≤ _
      exact (ofReal_mul_le_of_mul_le_mul_right
        (Real.sqrt_nonneg _) (sq_nonneg _) (hD_nn α)
        (chartDensity_mul_chartAtlasPOU_sq_le (I := I) (M := M) g α h_support_ne hy)).trans_eq
          (congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (D α) * z) hQ.symm)
    have hint :
        ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α, F y
            ∂(volume : Measure EuclN) ≤
          ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (D α) * Q α y ∂(volume : Measure EuclN) :=
      MeasureTheory.setLIntegral_mono_ae'
        (Integration.Measure.Chart.chartTargetEuclid_measurableSet (I := I) (M := M) α)
        (Filter.Eventually.of_forall hpt)
    calc
      _ = (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α, F y
            ∂(volume : Measure EuclN) :=
        manifold_lintegral_pou_sq_section_normSq_eq_chartTarget
          (I := I) (M := M) g T hsec_meas α
      _ ≤ (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) *
          ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal (D α) * Q α y ∂(volume : Measure EuclN) :=
        mul_le_mul_right hint _
      _ = ((Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) * ENNReal.ofReal (D α)) * J α := by
        have hpull :
            (∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal (D α) * Q α y ∂(volume : Measure EuclN)) =
                ENNReal.ofReal (D α) * J α := by
          apply MeasureTheory.lintegral_const_mul'
          exact ENNReal.ofReal_ne_top
        exact (congrArg (fun z : ℝ≥0∞ => (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) * z)
          hpull).trans (mul_assoc _ _ _).symm
      _ = _ := by
        have hcoe : ENNReal.ofReal cE = (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) :=
          ENNReal.ofReal_coe_nnreal
        have hc : (Integration.Measure.Chart.euclideanHaarFactor E : ℝ≥0∞) * ENNReal.ofReal (D α) =
            ENNReal.ofReal (cE * D α) :=
          (congrArg (fun z : ℝ≥0∞ => z * ENNReal.ofReal (D α))
            hcoe.symm).trans
              (ENNReal.ofReal_mul hcE_nn).symm
        exact congrArg (fun z : ℝ≥0∞ => z * J α) hc
  have hterm : ∀ α ∈ Sfin, cE * D α ≤ K := by
    intro α hα
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun β _ => hD_nn β) hα) hcE_nn
  have hsum :
      ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (W α x) ∂μ ≤
        ENNReal.ofReal K * ∑ α ∈ Sfin, J α := by
    calc
      _ ≤ ∑ α ∈ Sfin, ENNReal.ofReal K * J α := by
        refine Finset.sum_le_sum ?_
        intro α hα
        exact (hchart α hα).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hterm α hα)) _)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hconstant : ENNReal.ofReal (Sfin.card : ℝ) * ENNReal.ofReal K =
      ENNReal.ofReal (chartSobolevRawNormPouBridgeConstant (I := I) (M := M) g) := by
    exact (ENNReal.ofReal_mul (Nat.cast_nonneg _)).symm
  have hJ : (∑ α ∈ Sfin, J α) =
      chartSobolevSectionNormPou (I := I) (M := M) g r s T := rfl
  calc
    _ ≤ ENNReal.ofReal (Sfin.card : ℝ) *
        ∑ α ∈ Sfin, ∫⁻ x, ENNReal.ofReal (W α x) ∂μ := hman
    _ ≤ ENNReal.ofReal (Sfin.card : ℝ) *
        (ENNReal.ofReal K * ∑ α ∈ Sfin, J α) := mul_le_mul_right hsum _
    _ = _ := (mul_assoc _ _ _).symm.trans
      (congrArg₂ (fun a b : ℝ≥0∞ => a * b) hconstant hJ)

end Elliptic
end Analysis
end DifferentialGeometry

end
end L2BoundSource

open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter MeasureTheory
open scoped Manifold Topology Bundle ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.Coordinates.Tensor.Components
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Analysis.Sobolev.Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

local notation "EuclN" =>
  EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private noncomputable def tensorPouSobolevNormSqAgg
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) : ℝ≥0∞ :=
  ∑' α : M,
    ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      ∑ j ∈ Finset.range 3,
        ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
          ENNReal.ofReal
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ‖iteratedFDeriv ℝ j
                  (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                    ∘ (extChartAt I α).symm)
                  ((toEuclidean (E := E)).symm y)‖ ^ 2)
          ∂(volume : Measure EuclN)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma tensorPouSobolevNorm_one_sq_eq_agg
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) :
    (tensorPouSobolevNorm (I := I) (M := M) g 1 T) ^ 2 =
      tensorPouSobolevNormSqAgg (I := I) (M := M) g T := by
  classical
  rw [tensorPouSobolevNorm_eq]
  set BigSum : ℝ≥0∞ :=
    ∑' α : M,
      ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range (2 * 1 + 1),
          ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)
            ∂(volume : Measure EuclN) with hBigSum_def
  have hBigSum_eq : BigSum = tensorPouSobolevNormSqAgg (I := I) (M := M) g T := by
    rw [hBigSum_def]; simp only [tensorPouSobolevNormSqAgg]
  have h_pow : (BigSum ^ (1 / 2 : ℝ)) ^ 2 = BigSum := by
    rw [← ENNReal.rpow_natCast (BigSum ^ (1 / 2 : ℝ)) 2, ← ENNReal.rpow_mul]
    have h1 : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by push_cast; ring
    rw [h1]; exact ENNReal.rpow_one BigSum
  rw [h_pow, hBigSum_eq]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
private lemma tensorPouSobolevNormSqAgg_eq_finset_sum
    (g : SmoothRiemannianMetric I M) {r s : ℕ}
    (T : SmoothCcTensor g r s) :
    tensorPouSobolevNormSqAgg (I := I) (M := M) g T =
      ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∑ IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)
              ∂(volume : Measure EuclN) := by
  classical
  unfold tensorPouSobolevNormSqAgg
  rw [tsum_eq_sum (s := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M))]
  intro α hα
  have hρ_zero : ∀ x : M,
      (chartAtlasPOU I M α : M → ℝ) x = 0 := fun x =>
    Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hα x
  refine Finset.sum_eq_zero (fun IJ _ => ?_)
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h_integrand_zero : ∀ y : EuclN,
      ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2) = 0 := by
    intro y; rw [hρ_zero]; simp
  have heq : (fun y : EuclN =>
      ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2)) = (fun _ => 0) := by
    funext y; exact h_integrand_zero y
  rw [heq]; simp

omit [BoundarylessManifold I M] in
private lemma wtwokTwoNorm_zero_rawTensorConnLap_collapsed
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s) :
    wtwokTwoNorm (I := I) (M := M) g 0
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) =
      ∑ α ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
        ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
          ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
            eLpNorm
              (tensorChartComp (I := I) (M := M) g r s
                (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx) 2
              ((volume : Measure EuclN).restrict
                (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  rw [wtwokTwoNorm_eq_tsum (I := I) (M := M) g 0
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T)]
  rw [show (2 * 0 : ℕ) = 0 from by norm_num]
  rw [tsum_eq_sum
    (s := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M))
    (f := fun α : M =>
      ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          iteratedWeakSobolevNorm (d := Module.finrank ℝ E) 0 2
            (tensorChartComp (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx)
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))]
  · refine Finset.sum_congr rfl (fun α _ => ?_)
    refine Finset.sum_congr rfl (fun Idx _ => ?_)
    refine Finset.sum_congr rfl (fun Jdx _ => ?_)
    exact wkpNorm_zero (d := Module.finrank ℝ E) 2
      (tensorChartComp (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx)
      (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
  · intro α hα
    refine Finset.sum_eq_zero ?_
    intro Idx _
    refine Finset.sum_eq_zero ?_
    intro Jdx _
    have hPOU_zero : ∀ x : M,
        (chartAtlasPOU I M α : M → ℝ) x = 0 := fun x =>
      Integration.Measure.Family.chartAtlasPOU_weight_zero_of_notMem (I := I) (M := M) hα x
    have h_comp_zero :
        tensorChartComp (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx =
          (fun _ => (0 : ℝ)) := by
      funext y
      by_cases hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
      · rw [tensorChartComp_apply_of_mem (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx hy]
        unfold tensorChartComponentPou
        rw [hPOU_zero _]
        ring
      · exact tensorChartComp_apply_of_notMem (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx hy
    rw [h_comp_zero]
    exact wkpNorm_zero_fun_zero (d := Module.finrank ℝ E) (by norm_num)
      (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α)

private noncomputable def chainLmax : ℝ :=
  max 1 (‖((toEuclidean (E := E)).symm :
      EuclN ≃L[ℝ] E).toContinuousLinearMap‖ ^ 4)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chainLmax_nonneg : (0 : ℝ) ≤ chainLmax (E := E) := by
  unfold chainLmax
  exact le_trans (by linarith : (0 : ℝ) ≤ 1) (le_max_left _ _)

omit [NeZero (Module.finrank ℝ E)] in
private lemma one_le_chainLmax : (1 : ℝ) ≤ chainLmax (E := E) := by
  unfold chainLmax; exact le_max_left _ _

omit [NeZero (Module.finrank ℝ E)] in
private lemma chain_Lop_two_le_Lmax :
    ‖((toEuclidean (E := E)).symm :
        EuclN ≃L[ℝ] E).toContinuousLinearMap‖ ^ 2 ≤ chainLmax (E := E) := by
  set Lop : ℝ := ‖((toEuclidean (E := E)).symm :
      EuclN ≃L[ℝ] E).toContinuousLinearMap‖ with hLop_def
  have hLop_nn : 0 ≤ Lop := by rw [hLop_def]; exact norm_nonneg _
  by_cases h_Lop_le_one : Lop ≤ 1
  · have h_Lop2_le_one : Lop ^ 2 ≤ 1 := by
      have h_sq : Lop ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hLop_nn h_Lop_le_one 2
      simpa using h_sq
    exact le_trans h_Lop2_le_one (one_le_chainLmax (E := E))
  · have h_one_lt_Lop : (1 : ℝ) < Lop := lt_of_not_ge h_Lop_le_one
    have h_one_le_Lop : (1 : ℝ) ≤ Lop := le_of_lt h_one_lt_Lop
    have h_Lop2_le_Lop4 : Lop ^ 2 ≤ Lop ^ 4 :=
      pow_le_pow_right₀ h_one_le_Lop (by norm_num : 2 ≤ 4)
    unfold chainLmax
    exact le_trans h_Lop2_le_Lop4 (le_max_right _ _)

omit [NeZero (Module.finrank ℝ E)] in
private lemma chain_Lop_four_le_Lmax :
    ‖((toEuclidean (E := E)).symm :
        EuclN ≃L[ℝ] E).toContinuousLinearMap‖ ^ 4 ≤ chainLmax (E := E) := by
  unfold chainLmax; exact le_max_right _ _

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma chartPushedRaw_sq_derivatives_le_chainLmax
    (α : M) (u : M → ℝ) (y : EuclN)
    (hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :
    ‖iteratedFDeriv ℝ 2 (Integration.Measure.Chart.chartPushedRaw I α u) y‖ ^ 2 +
        ‖fderiv ℝ (Integration.Measure.Chart.chartPushedRaw I α u) y‖ ^ 2 +
        (Integration.Measure.Chart.chartPushedRaw I α u y) ^ 2 ≤
      chainLmax (E := E) *
        ∑ j ∈ Finset.range 3,
          ‖iteratedFDeriv ℝ j (u ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
  let F : EuclN → ℝ := Integration.Measure.Chart.chartPushedRaw I α u
  let f : E → ℝ := u ∘ (extChartAt I α).symm
  let x : E := (toEuclidean (E := E)).symm y
  let L : ℝ := chainLmax (E := E)
  change ‖iteratedFDeriv ℝ 2 F y‖ ^ 2 + ‖fderiv ℝ F y‖ ^ 2 + F y ^ 2 ≤
    L * ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ j f x‖ ^ 2
  have h0 : F y ^ 2 = f x ^ 2 :=
    chartPushedRaw_sq_eq_compositionSq (I := I) (M := M) (E := E) (α := α) u hy
  have h1 : ‖fderiv ℝ F y‖ ^ 2 ≤
      ‖((toEuclidean (E := E)).symm :
        EuclN ≃L[ℝ] E).toContinuousLinearMap‖ ^ 2 * ‖fderiv ℝ f x‖ ^ 2 :=
    fderiv_chartPushedRaw_sq_le_compFderivSq (I := I) (M := M) (E := E) α u hy
  have h2 : ‖iteratedFDeriv ℝ 2 F y‖ ^ 2 ≤
      ‖((toEuclidean (E := E)).symm :
        EuclN ≃L[ℝ] E).toContinuousLinearMap‖ ^ 4 *
          ‖iteratedFDeriv ℝ 2 f x‖ ^ 2 :=
    iteratedFDeriv_two_chartPushedRaw_sq_le_compIterSq
      (I := I) (M := M) (E := E) α u hy
  have h0_le : F y ^ 2 ≤ L * ‖iteratedFDeriv ℝ 0 f x‖ ^ 2 := by
    calc
      F y ^ 2 = ‖iteratedFDeriv ℝ 0 f x‖ ^ 2 := by
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]
        exact h0
      _ = 1 * ‖iteratedFDeriv ℝ 0 f x‖ ^ 2 := (one_mul _).symm
      _ ≤ L * ‖iteratedFDeriv ℝ 0 f x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (one_le_chainLmax (E := E)) (sq_nonneg _)
  have h1_le : ‖fderiv ℝ F y‖ ^ 2 ≤ L * ‖iteratedFDeriv ℝ 1 f x‖ ^ 2 := by
    rw [norm_iteratedFDeriv_one]
    exact le_trans h1
      (mul_le_mul_of_nonneg_right (chain_Lop_two_le_Lmax (E := E)) (sq_nonneg _))
  have h2_le : ‖iteratedFDeriv ℝ 2 F y‖ ^ 2 ≤ L * ‖iteratedFDeriv ℝ 2 f x‖ ^ 2 :=
    le_trans h2
      (mul_le_mul_of_nonneg_right (chain_Lop_four_le_Lmax (E := E)) (sq_nonneg _))
  calc
    ‖iteratedFDeriv ℝ 2 F y‖ ^ 2 + ‖fderiv ℝ F y‖ ^ 2 + F y ^ 2 ≤
        L * ‖iteratedFDeriv ℝ 2 f x‖ ^ 2 +
          L * ‖iteratedFDeriv ℝ 1 f x‖ ^ 2 +
          L * ‖iteratedFDeriv ℝ 0 f x‖ ^ 2 :=
      add_le_add (add_le_add h2_le h1_le) h0_le
    _ = L * ∑ j ∈ Finset.range 3, ‖iteratedFDeriv ℝ j f x‖ ^ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring

private lemma pou_sq_mul_le_of_sq_le
    (K L ρ a P Q : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hQ : 0 ≤ Q)
    (ha : a ^ 2 ≤ K * P) (hP : P ≤ L * Q) :
    (ρ * a) ^ 2 ≤ K * L * 3 * (ρ * Q) := by
  have hρsq : ρ ^ 2 ≤ ρ := by
    simpa only [sq, mul_one] using (mul_le_mul_of_nonneg_left hρ1 hρ)
  have hthree : K * L ≤ K * L * 3 := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (by norm_num : (1 : ℝ) ≤ 3) (mul_nonneg hK hL))
  calc
    (ρ * a) ^ 2 = ρ ^ 2 * a ^ 2 := mul_pow _ _ _
    _ ≤ ρ ^ 2 * (K * P) := mul_le_mul_of_nonneg_left ha (sq_nonneg _)
    _ ≤ ρ ^ 2 * (K * (L * Q)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hK) (sq_nonneg _)
    _ = K * L * (ρ ^ 2 * Q) := by ring
    _ ≤ K * L * (ρ * Q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hρsq hQ) (mul_nonneg hK hL)
    _ ≤ K * L * 3 * (ρ * Q) :=
      mul_le_mul_of_nonneg_right hthree (mul_nonneg hρ hQ)

omit [BoundarylessManifold I M] in
theorem tensorChartComp_rawConnLap_sq_le_pou_pouSobolev_summand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)) (y : EuclN),
        (tensorChartComp (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2 ≤
          K *
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
                ∑ j ∈ Finset.range 3,
                  ‖iteratedFDeriv ℝ j
                      ((tensorChartComponentRaw (I := I) (M := M) g r s
                            T α IJ'.1 IJ'.2)
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2) := by
  classical
  set n : ℕ := Module.finrank ℝ E
  have h_each := fun (idx : Fin r → Fin n) (jdx : Fin s → Fin n) =>
    rawTensorConnLap_chartα_coeffs_uniform_bound_on_pouTsupport_T0_uniform
      (I := I) (M := M) g r s α idx jdx
  choose K_pt hK_pt_nn hK_pt_le using h_each
  set K_max : ℝ :=
    (Finset.univ : Finset ((Fin r → Fin n) × (Fin s → Fin n))).sup'
      Finset.univ_nonempty (fun p => K_pt p.1 p.2) with hK_max_def
  have hK_max_nn : 0 ≤ K_max := by
    rw [hK_max_def]
    obtain ⟨p₀, hp₀⟩ :=
      (Finset.univ_nonempty : (Finset.univ : Finset
        ((Fin r → Fin n) × (Fin s → Fin n))).Nonempty)
    exact le_trans (hK_pt_nn p₀.1 p₀.2)
      (Finset.le_sup' (f := fun p => K_pt p.1 p.2) hp₀)
  have hK_pt_le_max : ∀ idx jdx, K_pt idx jdx ≤ K_max := by
    intro idx jdx
    rw [hK_max_def]
    exact Finset.le_sup' (f := fun p => K_pt p.1 p.2)
      (Finset.mem_univ (⟨idx, jdx⟩ : (Fin r → Fin n) × (Fin s → Fin n)))
  set Lmax : ℝ := chainLmax (E := E) with hLmax_def
  have hLmax_nn : 0 ≤ Lmax := chainLmax_nonneg
  refine ⟨K_max * Lmax * 3,
    mul_nonneg (mul_nonneg hK_max_nn hLmax_nn) (by norm_num : (0 : ℝ) ≤ 3), ?_⟩
  intro T Idx Jdx y
  set b : M := (extChartAt I α).symm ((toEuclidean (E := E)).symm y) with hb_def
  set ρ : ℝ := (chartAtlasPOU I M α : M → ℝ) b with hρ_def
  have hρ_nn : 0 ≤ ρ := (chartAtlasPOU I M).nonneg α b
  have hρ_le_one : ρ ≤ 1 := (chartAtlasPOU I M).le_one α b
  set RHS_pouSobolev : ℝ :=
    ∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
      ∑ j ∈ Finset.range 3,
        ‖iteratedFDeriv ℝ j
            ((tensorChartComponentRaw (I := I) (M := M) g r s
                  T α IJ'.1 IJ'.2)
              ∘ (extChartAt I α).symm)
            ((toEuclidean (E := E)).symm y)‖ ^ 2 with hRHS_def
  have hRHS_nn : 0 ≤ RHS_pouSobolev := by
    rw [hRHS_def]
    refine Finset.sum_nonneg (fun _ _ => ?_)
    refine Finset.sum_nonneg (fun _ _ => ?_)
    exact sq_nonneg _
  by_cases hy : y ∈ Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α
  swap
  · have h_zero :
        tensorChartComp (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y = 0 :=
      tensorChartComp_apply_of_notMem (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx hy
    rw [h_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine mul_nonneg ?_ (mul_nonneg hρ_nn hRHS_nn)
    exact mul_nonneg (mul_nonneg hK_max_nn hLmax_nn) (by norm_num : (0 : ℝ) ≤ 3)
  have hb_chart_source : b ∈ (chartAt H α).source := by
    rw [hb_def]
    have h_in_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm] at hy
      exact hy
    have h_ext : (extChartAt I α).symm ((toEuclidean (E := E)).symm y) ∈
        (extChartAt I α).source := (extChartAt I α).map_target h_in_target
    rwa [extChartAt_source] at h_ext
  have hb_extSource : b ∈ (extChartAt I α).source := by
    rw [extChartAt_source]; exact hb_chart_source
  have hb_good : b ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α]
    exact hb_extSource
  have h_lhs_eq :
      tensorChartComp (I := I) (M := M) g r s
          (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y =
        ρ * tensorChartComponentRaw (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx b := by
    rw [tensorChartComp_apply_of_mem (I := I) (M := M) g r s
      (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx hy]
    unfold tensorChartComponentPou
    rfl
  by_cases hb_support : b ∈ tsupport
      (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  swap
  · have hρ_zero : ρ = 0 := image_eq_zero_of_notMem_tsupport hb_support
    rw [h_lhs_eq, hρ_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    nlinarith [hK_max_nn, hLmax_nn]
  have hb_inter : b ∈ tsupport
        (fun x : M => ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
        chartLeviCivitaGoodSet (I := I) α := ⟨hb_support, hb_good⟩
  have h_raw_sq_bound := hK_pt_le Idx Jdx T b hb_inter
  have h_extAt_b : (extChartAt I α) b = (toEuclidean (E := E)).symm y := by
    rw [hb_def]
    have h_in_target : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
      rw [Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm] at hy
      exact hy
    exact (extChartAt I α).right_inv h_in_target
  have h_to_b : (toEuclidean (E := E)) ((extChartAt I α) b) = y := by
    rw [h_extAt_b]
    exact (toEuclidean (E := E)).apply_symm_apply y
  have h_per_pair : ∀ Idx' : Fin r → Fin n, ∀ Jdx' : Fin s → Fin n,
      (‖iteratedFDeriv ℝ 2
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              T α Idx' Jdx'))
          ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
      (‖fderiv ℝ
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s
              T α Idx' Jdx'))
          ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
      (Integration.Measure.Chart.chartPushedRaw I α
         (tensorChartComponentRaw (I := I) (M := M) g r s
           T α Idx' Jdx')
         ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2 ≤
      Lmax *
        ∑ j ∈ Finset.range 3,
          ‖iteratedFDeriv ℝ j
              ((tensorChartComponentRaw (I := I) (M := M) g r s
                  T α Idx' Jdx')
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
    intro Idx' Jdx'
    rw [h_to_b]
    exact chartPushedRaw_sq_derivatives_le_chainLmax (I := I) (M := M) α
      (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx') y hy
  let Spairs : ℝ :=
    ∑ Idx' : Fin r → Fin n, ∑ Jdx' : Fin s → Fin n,
      (‖iteratedFDeriv ℝ 2
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx'))
          ((toEuclidean (E := E)) ((extChartAt I α) b))‖ ^ 2 +
        ‖fderiv ℝ
          (Integration.Measure.Chart.chartPushedRaw I α
            (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx'))
          ((toEuclidean (E := E)) ((extChartAt I α) b))‖ ^ 2 +
        (Integration.Measure.Chart.chartPushedRaw I α
          (tensorChartComponentRaw (I := I) (M := M) g r s T α Idx' Jdx')
          ((toEuclidean (E := E)) ((extChartAt I α) b))) ^ 2)
  have h_sum_pairs : Spairs ≤ Lmax * RHS_pouSobolev := by
    have h_sum :=
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r → Fin n)))
        (fun Idx' _ =>
          Finset.sum_le_sum (s := (Finset.univ : Finset (Fin s → Fin n)))
            (fun Jdx' _ => h_per_pair Idx' Jdx'))
    refine le_trans h_sum ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hLmax_nn
    rw [hRHS_def, ← Finset.sum_product']
    exact le_refl _
  have h_Spairs_nn : 0 ≤ Spairs := by
    dsimp only [Spairs]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)))
  have h_raw_sq_bound_max :
      (tensorChartComponentRaw (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx b) ^ 2 ≤
          K_max * Spairs :=
    le_trans h_raw_sq_bound
      (mul_le_mul_of_nonneg_right (hK_pt_le_max Idx Jdx) h_Spairs_nn)
  rw [h_lhs_eq]
  exact pou_sq_mul_le_of_sq_le K_max Lmax ρ _ Spairs RHS_pouSobolev
    hK_max_nn hLmax_nn hρ_nn hρ_le_one hRHS_nn h_raw_sq_bound_max h_sum_pairs

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [CompactSpace M] in
private lemma pouWeightedSummand_aemeasurable_on_chartTarget
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (T : SmoothCcTensor g r s)
    (α : M)
    (IJ : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)))
    (j : ℕ) :
    AEMeasurable
      (fun y : EuclN => ENNReal.ofReal
        (((chartAtlasPOU I M α : M → ℝ)
            ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2
                ∘ (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2))
      ((volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_iterFD_cont :
      ContinuousOn
        (fun y' : E => iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
            (extChartAt I α).symm)
          y')
        ((extChartAt I α).target) :=
    iteratedFDeriv_tensorChartComponentRaw_comp_symm_continuousOn
      (I := I) (M := M) g r s T α IJ.1 IJ.2 j
  have h_toEucl_symm_cont : Continuous ((toEuclidean (E := E)).symm) :=
    (toEuclidean (E := E)).symm.continuous
  have h_eq_preimage :
      Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α =
        (toEuclidean (E := E)).symm ⁻¹' (extChartAt I α).target :=
    Integration.Measure.Chart.chartTargetEuclid_eq_preimage_symm (I := I) (M := M) α
  have h_maps :
      Set.MapsTo (fun y : EuclN => (toEuclidean (E := E)).symm y)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) ((extChartAt I α).target) := by
    intro y hy
    rw [h_eq_preimage] at hy
    exact hy
  have h_iterFD_comp_cont :
      ContinuousOn
        (fun y : EuclN => iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
            (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    h_iterFD_cont.comp h_toEucl_symm_cont.continuousOn h_maps
  have h_norm_sq_cont :
      ContinuousOn
        (fun y : EuclN => ‖iteratedFDeriv ℝ j
          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
            (extChartAt I α).symm)
          ((toEuclidean (E := E)).symm y)‖ ^ 2)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    h_iterFD_comp_cont.norm.pow 2
  have h_pou_cont : Continuous (fun b : M => (chartAtlasPOU I M α : M → ℝ) b) :=
    (chartAtlasPOU I M α).contMDiff.continuous
  have h_extSymm_cont :
      ContinuousOn (fun y : E => (extChartAt I α).symm y) ((extChartAt I α).target) :=
    continuousOn_extChartAt_symm (I := I) α
  have h_pou_comp_cont :
      ContinuousOn
        (fun y : EuclN => (chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) := by
    have h_inner_cont :
        ContinuousOn
          (fun y : EuclN => (extChartAt I α).symm ((toEuclidean (E := E)).symm y))
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
      h_extSymm_cont.comp h_toEucl_symm_cont.continuousOn h_maps
    exact h_pou_cont.comp_continuousOn h_inner_cont
  have h_prod_cont :
      ContinuousOn
        (fun y : EuclN =>
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2)
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    h_pou_comp_cont.mul h_norm_sq_cont
  have h_meas_set :
      MeasurableSet (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α) :=
    (Sobolev.Chart.chartTargetEuclid_isOpen (I := I) (M := M) α).measurableSet
  have h_prod_aemeas :
      AEMeasurable
        (fun y : EuclN =>
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
          ‖iteratedFDeriv ℝ j
              (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ.1 IJ.2 ∘
                (extChartAt I α).symm)
              ((toEuclidean (E := E)).symm y)‖ ^ 2)
        ((volume : Measure EuclN).restrict
          (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :=
    h_prod_cont.aemeasurable h_meas_set
  exact ENNReal.measurable_ofReal.comp_aemeasurable h_prod_aemeas

omit [BoundarylessManifold I M] in
private lemma sq_eLpNorm_tensorChartComp_le_pou_summand
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g r s)
        (Idx : Fin r → Fin (Module.finrank ℝ E))
        (Jdx : Fin s → Fin (Module.finrank ℝ E)),
        (eLpNorm
            (tensorChartComp (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx) 2
            ((volume : Measure EuclN).restrict
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) ^ 2 ≤
          ENNReal.ofReal K *
            (∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
                  ENNReal.ofReal
                    (((chartAtlasPOU I M α : M → ℝ)
                        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                      ‖iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2
                            ∘ (extChartAt I α).symm)
                          ((toEuclidean (E := E)).symm y)‖ ^ 2)
                  ∂(volume : Measure EuclN)) := by
  classical
  obtain ⟨K, hK_nn, hK_bound⟩ :=
    tensorChartComp_rawConnLap_sq_le_pou_pouSobolev_summand
      (I := I) (M := M) g r s α
  refine ⟨K, hK_nn, ?_⟩
  intro T Idx Jdx
  have h_sq_eLp :
      (eLpNorm
          (tensorChartComp (I := I) (M := M) g r s
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx) 2
          ((volume : Measure EuclN).restrict
            (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) ^ 2 =
      ∫⁻ y, ENNReal.ofReal
          ((tensorChartComp (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2)
          ∂((volume : Measure EuclN).restrict
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) :=
    sq_eLpNorm_two_eq_lintegral_ofReal_sq _ _
      ((tensorChartComp_continuous (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx).measurable.aestronglyMeasurable)
  rw [h_sq_eLp]
  set μ : Measure EuclN :=
    (volume : Measure EuclN).restrict (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)
    with hμ_def
  have h_pt : ∀ y : EuclN,
      ENNReal.ofReal
          ((tensorChartComp (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2) ≤
        ENNReal.ofReal
          (K *
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
                ∑ j ∈ Finset.range 3,
                  ‖iteratedFDeriv ℝ j
                      ((tensorChartComponentRaw (I := I) (M := M) g r s
                            T α IJ'.1 IJ'.2)
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)) := by
    intro y
    exact ENNReal.ofReal_le_ofReal (hK_bound T Idx Jdx y)
  have h_int_le :
      ∫⁻ y, ENNReal.ofReal
          ((tensorChartComp (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx y) ^ 2) ∂μ ≤
      ∫⁻ y, ENNReal.ofReal
          (K *
            (((chartAtlasPOU I M α : M → ℝ)
                ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
              ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                  (Fin s → Fin (Module.finrank ℝ E)),
                ∑ j ∈ Finset.range 3,
                  ‖iteratedFDeriv ℝ j
                      ((tensorChartComponentRaw (I := I) (M := M) g r s
                            T α IJ'.1 IJ'.2)
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)) ∂μ :=
    lintegral_mono h_pt
  refine le_trans h_int_le ?_
  have h_pou_nn : ∀ y : EuclN,
      0 ≤ (chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := fun y =>
    (chartAtlasPOU I M).nonneg α _
  have h_ofReal_mul : ∀ y : EuclN,
      ENNReal.ofReal
        (K *
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)) =
      ENNReal.ofReal K *
        ENNReal.ofReal
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) := fun y =>
    ENNReal.ofReal_mul hK_nn
  have h_distrib : ∀ y : EuclN,
      ((chartAtlasPOU I M α : M → ℝ)
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
        ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 =
      ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        ∑ j ∈ Finset.range 3,
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 := fun y => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun IJ' _ => ?_)
    rw [Finset.mul_sum]
  have h_inner_summand_nn : ∀ y : EuclN, ∀ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E)), ∀ j ∈ Finset.range 3,
      0 ≤ ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 :=
    fun y IJ' j _ => mul_nonneg (h_pou_nn y) (sq_nonneg _)
  have h_integrand_eq : ∀ y : EuclN,
      ENNReal.ofReal
        (K *
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)) =
      ENNReal.ofReal K *
        ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) := by
    intro y
    rw [h_ofReal_mul y, h_distrib y]
    have h_outer_nn : ∀ IJ' ∈ (Finset.univ :
        Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)))),
        0 ≤ ∑ j ∈ Finset.range 3,
          ((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ‖iteratedFDeriv ℝ j
                ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                  ∘ (extChartAt I α).symm)
                ((toEuclidean (E := E)).symm y)‖ ^ 2 := by
      intro IJ' _
      refine Finset.sum_nonneg (fun j hj => ?_)
      exact h_inner_summand_nn y IJ' j hj
    rw [ENNReal.ofReal_sum_of_nonneg h_outer_nn]
    refine congrArg (fun z => ENNReal.ofReal K * z) ?_
    refine Finset.sum_congr rfl (fun IJ' _ => ?_)
    refine (ENNReal.ofReal_sum_of_nonneg (fun j hj =>
      h_inner_summand_nn y IJ' j hj))
  rw [show
      (fun y : EuclN => ENNReal.ofReal
        (K *
          (((chartAtlasPOU I M α : M → ℝ)
              ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
            ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              ∑ j ∈ Finset.range 3,
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2))) =
      (fun y : EuclN => ENNReal.ofReal K *
        ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2)) from by
    funext y; exact h_integrand_eq y]
  rw [lintegral_const_mul' (ENNReal.ofReal K) _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have h_swap_IJ :
      ∫⁻ y, ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∑ j ∈ Finset.range 3,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) ∂μ =
        ∑ IJ' : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ∫⁻ y,
            ∑ j ∈ Finset.range 3,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2) ∂μ := by
    refine lintegral_finsetSum' _ (fun IJ' _ => ?_)
    refine Finset.aemeasurable_fun_sum _ (fun j _ => ?_)
    exact pouWeightedSummand_aemeasurable_on_chartTarget
      (I := I) (M := M) g r s T α IJ' j
  rw [h_swap_IJ]
  refine Finset.sum_le_sum (fun IJ' _ => ?_)
  have h_swap_j :
      ∫⁻ y, ∑ j ∈ Finset.range 3,
            ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) ∂μ =
        ∑ j ∈ Finset.range 3,
          ∫⁻ y, ENNReal.ofReal
              (((chartAtlasPOU I M α : M → ℝ)
                  ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                ‖iteratedFDeriv ℝ j
                    ((tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2)
                      ∘ (extChartAt I α).symm)
                    ((toEuclidean (E := E)).symm y)‖ ^ 2) ∂μ := by
    refine lintegral_finsetSum' _ (fun j _ => ?_)
    exact pouWeightedSummand_aemeasurable_on_chartTarget
      (I := I) (M := M) g r s T α IJ' j
  rw [h_swap_j]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [BoundarylessManifold I M] in
theorem wtwokTwoNorm_zero_rawTensorConnLap_le_tensorPouSobolevNorm_one
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ (T : SmoothCcTensor g r s),
        wtwokTwoNorm (I := I) (M := M) g 0
            (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) ≤
          C * tensorPouSobolevNorm (I := I) (M := M) g 1 T := by
  classical
  set n := Module.finrank ℝ E with hn_def
  set S : Finset M := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M) with hS_def
  have h_each : ∀ α : M, ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : SmoothCcTensor g r s)
        (Idx : Fin r → Fin n)
        (Jdx : Fin s → Fin n),
        (eLpNorm
            (tensorChartComp (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx) 2
            ((volume : Measure EuclN).restrict
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α))) ^ 2 ≤
          ENNReal.ofReal K *
            (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
              ∑ j ∈ Finset.range 3,
                ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
                  ENNReal.ofReal
                    (((chartAtlasPOU I M α : M → ℝ)
                        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                      ‖iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s T α IJ'.1 IJ'.2
                            ∘ (extChartAt I α).symm)
                          ((toEuclidean (E := E)).symm y)‖ ^ 2)
                  ∂(volume : Measure EuclN)) := fun α =>
    sq_eLpNorm_tensorChartComp_le_pou_summand (I := I) (M := M) g r s α
  choose K_pt hK_pt_nn hK_pt_bound using h_each
  set K_max : ℝ := if hSne : S.Nonempty then S.sup' hSne K_pt else 1 with hK_max_def
  have hK_max_nn : 0 ≤ K_max := by
    rw [hK_max_def]
    by_cases hSne : S.Nonempty
    · rw [dite_eq_left hSne]
      obtain ⟨α₀, hα₀⟩ := hSne
      exact le_trans (hK_pt_nn α₀) (Finset.le_sup' K_pt hα₀)
    · rw [dite_eq_right hSne]; linarith
  have hK_le_max : ∀ α ∈ S, K_pt α ≤ K_max := by
    intro α hα
    rw [hK_max_def]
    have hSne : S.Nonempty := ⟨α, hα⟩
    rw [dite_eq_left hSne]
    exact Finset.le_sup' K_pt hα
  set nIJ : ℕ :=
    Fintype.card ((Fin r → Fin n) × (Fin s → Fin n)) with hnIJ_def
  set Nflat : ℕ := S.card * nIJ with hNflat_def
  set C_sq : ℝ := (Nflat : ℝ) * (nIJ : ℝ) * K_max with hC_sq_def
  have hC_sq_nn : 0 ≤ C_sq := by
    rw [hC_sq_def]
    refine mul_nonneg (mul_nonneg ?_ ?_) hK_max_nn
    · exact Nat.cast_nonneg _
    · exact Nat.cast_nonneg _
  set C : ℝ := Real.sqrt C_sq with hC_def
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
  intro T
  set LHS : ℝ≥0∞ := wtwokTwoNorm (I := I) (M := M) g 0
    (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) with hLHS_def
  set W₁ : ℝ≥0∞ := tensorPouSobolevNorm (I := I) (M := M) g 1 T with hW₁_def
  set FS : ℝ≥0∞ :=
    ∑ α ∈ S,
      ∑ Idx : Fin r → Fin n,
        ∑ Jdx : Fin s → Fin n,
          eLpNorm
            (tensorChartComp (I := I) (M := M) g r s
              (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) α Idx Jdx) 2
            ((volume : Measure EuclN).restrict
              (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α)) with hFS_def
  have hLHS_eq : LHS = FS := by
    rw [hLHS_def, hFS_def]
    exact wtwokTwoNorm_zero_rawTensorConnLap_collapsed
      (I := I) (M := M) g r s T
  set f : M × ((Fin r → Fin n) × (Fin s → Fin n)) → ℝ≥0∞ := fun p =>
    eLpNorm
      (tensorChartComp (I := I) (M := M) g r s
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g r s T) p.1 p.2.1 p.2.2) 2
      ((volume : Measure EuclN).restrict
        (Sobolev.Chart.chartTargetEuclid (I := I) (M := M) p.1)) with hf_def
  have hFS_flat :
      FS = ∑ p ∈ (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))), f p := by
    rw [hFS_def, hf_def]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    rw [show (Finset.univ : Finset ((Fin r → Fin n) × (Fin s → Fin n))) =
        (Finset.univ : Finset (Fin r → Fin n)) ×ˢ
          (Finset.univ : Finset (Fin s → Fin n)) from rfl]
    rw [Finset.sum_product]
  have h_card_flat :
      (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))).card =
        Nflat := by
    rw [Finset.card_product, hNflat_def, hnIJ_def]
    rfl
  have h_CS : FS ^ 2 ≤ (Nflat : ℝ≥0∞) *
      ∑ p ∈ (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))), (f p) ^ 2 := by
    rw [hFS_flat]
    have hCS_pre := ennreal_sq_finset_sum_le_card_mul_finset_sum_sq
      (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))) f
    rw [h_card_flat] at hCS_pre
    exact hCS_pre
  have h_per_p : ∀ p ∈ (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))),
      (f p) ^ 2 ≤
        ENNReal.ofReal K_max *
          (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) p.1,
                ENNReal.ofReal
                  (((chartAtlasPOU I M p.1 : M → ℝ)
                      ((extChartAt I p.1).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s
                          T p.1 IJ'.1 IJ'.2
                          ∘ (extChartAt I p.1).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN)) := by
    intro p hp
    rw [Finset.mem_product] at hp
    obtain ⟨hα, _⟩ := hp
    have h_bound := hK_pt_bound p.1 T p.2.1 p.2.2
    have h_K_le : ENNReal.ofReal (K_pt p.1) ≤ ENNReal.ofReal K_max :=
      ENNReal.ofReal_le_ofReal (hK_le_max p.1 hα)
    refine le_trans h_bound ?_
    refine mul_le_mul_left h_K_le _
  have h_sum_p_bd : ∑ p ∈ (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))), (f p) ^ 2 ≤
        ∑ p ∈ (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))),
          ENNReal.ofReal K_max *
            (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
              ∑ j ∈ Finset.range 3,
                ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) p.1,
                  ENNReal.ofReal
                    (((chartAtlasPOU I M p.1 : M → ℝ)
                        ((extChartAt I p.1).symm ((toEuclidean (E := E)).symm y))) *
                      ‖iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T p.1 IJ'.1 IJ'.2
                            ∘ (extChartAt I p.1).symm)
                          ((toEuclidean (E := E)).symm y)‖ ^ 2)
                  ∂(volume : Measure EuclN)) :=
    Finset.sum_le_sum h_per_p
  have h_pull_K :
      ∑ p ∈ (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))),
          ENNReal.ofReal K_max *
            (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
              ∑ j ∈ Finset.range 3,
                ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) p.1,
                  ENNReal.ofReal
                    (((chartAtlasPOU I M p.1 : M → ℝ)
                        ((extChartAt I p.1).symm ((toEuclidean (E := E)).symm y))) *
                      ‖iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T p.1 IJ'.1 IJ'.2
                            ∘ (extChartAt I p.1).symm)
                          ((toEuclidean (E := E)).symm y)‖ ^ 2)
                  ∂(volume : Measure EuclN)) =
      ENNReal.ofReal K_max *
        ∑ p ∈ (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))),
          (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) p.1,
                ENNReal.ofReal
                  (((chartAtlasPOU I M p.1 : M → ℝ)
                      ((extChartAt I p.1).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s
                          T p.1 IJ'.1 IJ'.2
                          ∘ (extChartAt I p.1).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN)) := by
    rw [Finset.mul_sum]
  have h_sum_collapse_p :
      ∑ p ∈ (S ×ˢ (Finset.univ :
            Finset ((Fin r → Fin n) × (Fin s → Fin n)))),
          (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) p.1,
                ENNReal.ofReal
                  (((chartAtlasPOU I M p.1 : M → ℝ)
                      ((extChartAt I p.1).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s
                          T p.1 IJ'.1 IJ'.2
                          ∘ (extChartAt I p.1).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN)) =
      (nIJ : ℝ≥0∞) *
        ∑ α ∈ S,
          (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s
                          T α IJ'.1 IJ'.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN)) := by
    rw [Finset.sum_product]
    have h_inner : ∀ α : M,
        (∑ _IJ : (Fin r → Fin n) × (Fin s → Fin n),
          (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s
                          T α IJ'.1 IJ'.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN))) =
          (nIJ : ℝ≥0∞) *
            (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
              ∑ j ∈ Finset.range 3,
                ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
                  ENNReal.ofReal
                    (((chartAtlasPOU I M α : M → ℝ)
                        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                      ‖iteratedFDeriv ℝ j
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T α IJ'.1 IJ'.2
                            ∘ (extChartAt I α).symm)
                          ((toEuclidean (E := E)).symm y)‖ ^ 2)
                  ∂(volume : Measure EuclN)) := by
      intro α
      rw [Finset.sum_const, Finset.card_univ, ← hnIJ_def, nsmul_eq_mul]
    rw [show
        (fun α : M => ∑ _IJ : (Fin r → Fin n) × (Fin s → Fin n),
          (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s
                          T α IJ'.1 IJ'.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN))) =
        (fun α : M => (nIJ : ℝ≥0∞) *
          (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
            ∑ j ∈ Finset.range 3,
              ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
                ENNReal.ofReal
                  (((chartAtlasPOU I M α : M → ℝ)
                      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                    ‖iteratedFDeriv ℝ j
                        (tensorChartComponentRaw (I := I) (M := M) g r s
                          T α IJ'.1 IJ'.2
                          ∘ (extChartAt I α).symm)
                        ((toEuclidean (E := E)).symm y)‖ ^ 2)
                ∂(volume : Measure EuclN))) from by
      funext α; exact h_inner α]
    rw [← Finset.mul_sum]
  have h_inner_eq :
      ∑ α ∈ S,
        (∑ IJ' : (Fin r → Fin n) × (Fin s → Fin n),
          ∑ j ∈ Finset.range 3,
            ∫⁻ y in Sobolev.Chart.chartTargetEuclid (I := I) (M := M) α,
              ENNReal.ofReal
                (((chartAtlasPOU I M α : M → ℝ)
                    ((extChartAt I α).symm ((toEuclidean (E := E)).symm y))) *
                  ‖iteratedFDeriv ℝ j
                      (tensorChartComponentRaw (I := I) (M := M) g r s
                        T α IJ'.1 IJ'.2
                        ∘ (extChartAt I α).symm)
                      ((toEuclidean (E := E)).symm y)‖ ^ 2)
              ∂(volume : Measure EuclN)) =
      W₁ ^ 2 := by
    rw [hW₁_def, tensorPouSobolevNorm_one_sq_eq_agg (I := I) (M := M) g T,
        tensorPouSobolevNormSqAgg_eq_finset_sum (I := I) (M := M) g T, ← hS_def]
  have h_FS_sq_le : FS ^ 2 ≤
      (Nflat : ℝ≥0∞) * (ENNReal.ofReal K_max *
        ((nIJ : ℝ≥0∞) * W₁ ^ 2)) := by
    refine le_trans h_CS ?_
    refine mul_le_mul_right ?_ _
    refine le_trans h_sum_p_bd ?_
    rw [h_pull_K, h_sum_collapse_p, h_inner_eq]
  have h_rearrange :
      (Nflat : ℝ≥0∞) * (ENNReal.ofReal K_max *
          ((nIJ : ℝ≥0∞) * W₁ ^ 2)) =
        ENNReal.ofReal C_sq * W₁ ^ 2 := by
    have h_C_sq_ofReal :
        ENNReal.ofReal C_sq =
          (Nflat : ℝ≥0∞) * (nIJ : ℝ≥0∞) * ENNReal.ofReal K_max := by
      rw [hC_sq_def]
      rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      rw [ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [h_C_sq_ofReal]
    ring
  rw [h_rearrange] at h_FS_sq_le
  have h_C_sq_eq : C_sq = C ^ 2 := by
    rw [hC_def, sq, Real.mul_self_sqrt hC_sq_nn]
  have h_ofReal_C_sq : ENNReal.ofReal C_sq = (ENNReal.ofReal C) ^ 2 := by
    rw [h_C_sq_eq, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
  rw [h_ofReal_C_sq] at h_FS_sq_le
  have h_mul_sq : (ENNReal.ofReal C) ^ 2 * W₁ ^ 2 =
      (ENNReal.ofReal C * W₁) ^ 2 := by
    rw [mul_pow]
  rw [h_mul_sq] at h_FS_sq_le
  rw [hLHS_eq]
  exact (ENNReal.pow_le_pow_left_iff (a := FS)
    (b := ENNReal.ofReal C * W₁) (n := 2) (by norm_num)).mp h_FS_sq_le

end Elliptic
end Analysis
end DifferentialGeometry

end
