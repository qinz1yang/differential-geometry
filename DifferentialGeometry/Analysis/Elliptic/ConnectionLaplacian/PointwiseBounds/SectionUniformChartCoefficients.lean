module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.ChartCoordinateExpansion.CoordinateFormula.SmoothCoefficientFormula
public import DifferentialGeometry.Analysis.Elliptic.BoundedCoefficientEstimate
public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.PointwiseBounds.UniformChartCoefficients

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Elliptic

open DifferentialGeometry.Tensor
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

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
              (rawTensorConnLapSmooth (I := I) g r s T₀) α idx jdx b) ^ 2 ≤
            K * (∑ Idx' : Fin r → Fin (Module.finrank ℝ E),
                  ∑ Jdx' : Fin s → Fin (Module.finrank ℝ E),
                    ((‖iteratedFDeriv ℝ 2
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T₀ α Idx' Jdx'))
                        ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
                    (‖fderiv ℝ
                        (chartPushedRaw I α
                          (tensorChartComponentRaw (I := I) (M := M) g r s
                            T₀ α Idx' Jdx'))
                        ((toEuclidean (E := E)) ((extChartAt I α) b))‖) ^ 2 +
                    (chartPushedRaw I α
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
  have hK_sub : K_set ⊆ chartTargetEuclid (I := I) (M := M) α :=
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
  have hy_mem_nhds : chartTargetEuclid (I := I) (M := M) α ∈ nhds y :=
    (DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid_isOpen
      (I := I) (M := M) α).mem_nhds (hK_sub hy_K)
  have hf : ContDiffAt ℝ 2
      (chartPushedRaw I α
        (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α idx jdx)) y :=
    ((chartPushedRaw_tensorChartComponentRaw_contDiffOn
      (I := I) (M := M) g r s T₀ α idx jdx).contDiffAt hy_mem_nhds).of_le (by decide)
  rw [hformula T₀ hb_inter]
  simp only [euclidPartial]
  exact bounded_coefficient_second_order_operator_sq_le_jet_norm
    (fun k l => C_2 k l y) (fun I' J' m => C_1 I' J' m y)
    (fun I' J' => C_0 I' J' y) B2 B1 B0 hB2_nn hB1_nn
    (fun k l => hB2_bd k l y hy_K)
    (fun I' J' m => hB1_bd I' J' m y hy_K)
    (fun I' J' => hB0_bd I' J' y hy_K)
    (fun I' J' => chartPushedRaw I α
      (tensorChartComponentRaw (I := I) (M := M) g r s T₀ α I' J')) y idx jdx hf

end Elliptic
end Analysis
end DifferentialGeometry

end
