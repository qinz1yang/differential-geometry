module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Chart.Representation
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.ChartTransition.TensorChartTransition
public import DifferentialGeometry.Analysis.Estimates.WeightedSumBounds
public import DifferentialGeometry.Analysis.Matrix.EntrywiseOperatorBound

@[expose] public section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set IsManifold ContinuousLinearMap Filter
open MeasureTheory
open scoped Manifold Topology Bundle ContDiff BigOperators ENNReal NNReal

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.PouComponentBound




open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] in
theorem sum_raw_α_sq_le_sum_raw_β_sq_on_pouInter
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ K_swap : ℝ, 0 ≤ K_swap ∧
      ∀ (T : SmoothCcTensor g r s) (α β : M),
        ∀ b : M,
          b ∈ tsupport (fun x : M =>
              ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) ∩
            tsupport (fun x : M =>
              ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) →
          (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b) ^ 2) ≤
            K_swap *
              ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
                ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                  (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Idx Jdx b) ^ 2 := by
  classical
  set N : ℝ := ((Finset.univ : Finset
        ((Fin r → Fin (Module.finrank ℝ E)) ×
         (Fin s → Fin (Module.finrank ℝ E)))).card : ℝ) with hN_def
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨K_trans, hK_trans_nn, hK_trans_le⟩ :=
    ChartTransition.transitionCoeff_le_uniform_on_pouTsupport (E := E) (I := I) (M := M) r s
  refine ⟨N * (N * K_trans ^ 2), ?_, ?_⟩
  · exact mul_nonneg hN_nn (mul_nonneg hN_nn (sq_nonneg _))
  intro T α β b hb
  set V : Finset ((Fin r → Fin (Module.finrank ℝ E)) ×
      (Fin s → Fin (Module.finrank ℝ E))) := Finset.univ with hV_def
  have hbα : b ∈ (chartAt H α).source :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M α hb.1
  have hbβ : b ∈ (chartAt H β).source :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.chartAtlasPOU_isSubordinate I M β hb.2
  have hb_inter_βα : b ∈ (chartAt H β).source ∩ (chartAt H α).source := ⟨hbβ, hbα⟩
  have h_trans : ∀ (P : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E))),
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α P.1 P.2 b =
        ∑ Q ∈ V,
          ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s β α P Q b *
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b := by
    intro P
    have h_sum := ChartTransition.tensorChartComponentRaw_eq_transitionCoeff_sum
      (E := E) (I := I) (M := M) g r s T β α P hb_inter_βα
    convert h_sum using 1
  have h_trans' : ∀ P : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α P.1 P.2 b =
        ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s β α P Q b *
            DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b := by
    intro P
    simpa [V, hV_def] using h_trans P
  have h_matrix := Matrix.sum_sq_mulVec_le
      (ι := (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)))
      (κ := (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)))
      (fun P Q => ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s β α P Q b)
      (fun Q => DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b)
      (K := K_trans) (fun P Q => hK_trans_le β α P Q b ⟨hb.2, hb.1⟩)
  have h_α_pair_sum :
      (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b) ^ 2) =
        ∑ P ∈ V,
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α P.1 P.2 b) ^ 2 := by
    rw [show V = (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))) ×ˢ
        (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))) from
      Finset.univ_product_univ.symm]
    rw [Finset.sum_product
      (f := fun P : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) =>
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α P.1 P.2 b) ^ 2)]
  have h_β_pair_sum :
      (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
        ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Idx Jdx b) ^ 2) =
        ∑ Q ∈ V,
          (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b) ^ 2 := by
    rw [show V = (Finset.univ : Finset (Fin r → Fin (Module.finrank ℝ E))) ×ˢ
        (Finset.univ : Finset (Fin s → Fin (Module.finrank ℝ E))) from
      Finset.univ_product_univ.symm]
    rw [Finset.sum_product
      (f := fun Q : (Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E)) =>
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b) ^ 2)]
  have h_α_written :
      (∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
          (Fin s → Fin (Module.finrank ℝ E)),
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α P.1 P.2 b) ^ 2) =
        ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          (∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s β α P Q b *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b) ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro P _
    rw [h_trans' P]
  have h_card : (Fintype.card ((Fin r → Fin (Module.finrank ℝ E)) ×
        (Fin s → Fin (Module.finrank ℝ E))) : ℝ) = N := by
    simp [N, hN_def, V, Fintype.card_prod]
  calc
    (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α Idx Jdx b) ^ 2)
        = ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T α P.1 P.2 b) ^ 2 :=
          h_α_pair_sum
    _ = ∑ P : (Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E)),
          (∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
            ChartTransition.TensorChartTransition.transitionCoeff (E := E) (I := I) (M := M) r s β α P Q b *
              DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b) ^ 2 :=
          h_α_written
    _ ≤ (Fintype.card ((Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E))) : ℝ) *
          (Fintype.card ((Fin r → Fin (Module.finrank ℝ E)) ×
            (Fin s → Fin (Module.finrank ℝ E))) : ℝ) *
          K_trans ^ 2 *
            ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
                (Fin s → Fin (Module.finrank ℝ E)),
              (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b) ^ 2 :=
          h_matrix
    _ = N * (N * K_trans ^ 2) *
          ∑ Q : (Fin r → Fin (Module.finrank ℝ E)) ×
              (Fin s → Fin (Module.finrank ℝ E)),
            (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Q.1 Q.2 b) ^ 2 := by
      rw [h_card]
      ring
    _ = N * (N * K_trans ^ 2) *
          (∑ Idx : Fin r → Fin (Module.finrank ℝ E),
            ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Idx Jdx b) ^ 2) := by
      rw [← h_β_pair_sum]

private theorem finite_pou_weighted_square_bound {ι : Type*}
    (S : Finset ι) (ρ : ι → ℝ) (v a : ℝ) (q : ι → ℝ) (C : ℝ)
    (h_sum : ∑ i ∈ S, ρ i = 1) (ha : a ≤ 1) (hv : 0 ≤ v)
    (h_bound : ∀ i ∈ S, (ρ i) ^ 2 * v ≤ C * q i) :
    a * v ≤ (S.card : ℝ) * C * ∑ i ∈ S, q i := by
  exact Finset.weighted_sq_le_card_mul_sum S h_sum ha hv h_bound

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem pointwise_α_repr_le_sum_β_componentPou_sq
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ K_pt : ℝ, 0 ≤ K_pt ∧
      ∀ (T : SmoothCcTensor g r s) (α : M) (b : M),
        (chartAtlasPOU I M α : M → ℝ) b *
          ‖tensorRSChartESectionRepr (I := I) r s α
              (fun z : M => T.toSection z) b‖ ^ 2 ≤
          K_pt *
            ∑ β ∈ Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M),
              ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
                ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
                  (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s T β Idx Jdx b) ^ 2 := by
  classical
  set N : ℝ := ((Finset.univ : Finset
        ((Fin r → Fin (Module.finrank ℝ E)) ×
         (Fin s → Fin (Module.finrank ℝ E)))).card : ℝ) with hN_def
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  set Bnorm : ℝ := DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartBasisNormConstant (E := E) r s with hBnorm_def
  have hBnorm_nn : 0 ≤ Bnorm := DifferentialGeometry.Geometry.Coordinates.Tensor.tensorChartBasisNormConstant_nonneg (E := E) r s
  set N_pou : ℝ := ((Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)).card : ℝ)
    with hN_pou_def
  have hN_pou_nn : 0 ≤ N_pou := Nat.cast_nonneg _
  obtain ⟨K_swap, hK_swap_nn, hK_swap_le⟩ :=
    sum_raw_α_sq_le_sum_raw_β_sq_on_pouInter
      (E := E) (I := I) (M := M) g r s
  refine ⟨N_pou * (N * Bnorm ^ 2) * K_swap, ?_, ?_⟩
  · exact mul_nonneg
      (mul_nonneg hN_pou_nn (mul_nonneg hN_nn (sq_nonneg _))) hK_swap_nn
  intro T α b
  let S := Integration.Measure.Family.chartAtlasPOUFinset (I := I) (M := M)
  let ρ : M → ℝ := fun β => (chartAtlasPOU I M β : M → ℝ) b
  let R : M → ℝ := fun β =>
    ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g r s T β Idx Jdx b) ^ 2
  let Q : M → ℝ := fun β =>
    ∑ Idx : Fin r → Fin (Module.finrank ℝ E),
      ∑ Jdx : Fin s → Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou (I := I) (M := M) g r s T β Idx Jdx b) ^ 2
  let V : ℝ := ‖tensorRSChartESectionRepr (I := I) r s α
    (fun z : M => T.toSection z) b‖
  let A : ℝ := N * Bnorm ^ 2
  have hA_nn : 0 ≤ A := mul_nonneg hN_nn (sq_nonneg _)
  have hQ_nn : ∀ β, 0 ≤ Q β := by
    intro β
    exact Finset.sum_nonneg (fun Idx _ =>
      Finset.sum_nonneg (fun Jdx _ => sq_nonneg _))
  have hQ : ∀ β, (ρ β) ^ 2 * R β = Q β := by
    intro β
    dsimp only [ρ, R, Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Idx _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun Jdx _ => ?_)
    unfold DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentPou
    exact (mul_pow _ _ 2).symm
  have hρ_zero : ∀ β,
      b ∉ tsupport (fun x : M =>
        ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x) → ρ β = 0 := by
    intro β hb
    by_contra hn
    exact hb (subset_tsupport _ hn)
  change ρ α * V ^ 2 ≤ N_pou * A * K_swap * ∑ β ∈ S, Q β
  by_cases hbα :
      b ∈ tsupport (fun x : M =>
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
  · have h_repr : V ^ 2 ≤ A * R α :=
      reprNormSq_le_sum_components_sq (I := I) (M := M) g r s T α b
    have h_bound : ∀ β ∈ S, (ρ β) ^ 2 * V ^ 2 ≤ (A * K_swap) * Q β := by
      intro β _
      by_cases hbβ :
          b ∈ tsupport (fun x : M =>
            ((chartAtlasPOU I M β : C^∞⟮I, M; ℝ⟯) : M → ℝ) x)
      · have h_swap : R α ≤ K_swap * R β :=
          hK_swap_le T α β b ⟨hbα, hbβ⟩
        have h_chain : V ^ 2 ≤ (A * K_swap) * R β := by
          calc V ^ 2
              ≤ A * R α := h_repr
            _ ≤ A * (K_swap * R β) := mul_le_mul_of_nonneg_left h_swap hA_nn
            _ = (A * K_swap) * R β := (mul_assoc _ _ _).symm
        rw [← hQ β]
        calc (ρ β) ^ 2 * V ^ 2
            ≤ (ρ β) ^ 2 * ((A * K_swap) * R β) :=
              mul_le_mul_of_nonneg_left h_chain (sq_nonneg _)
          _ = (A * K_swap) * ((ρ β) ^ 2 * R β) := mul_left_comm _ _ _
      · simp only [← hQ β, hρ_zero β hbβ, zero_pow (by decide : 2 ≠ 0),
          zero_mul, mul_zero, le_refl]
    have h_total := finite_pou_weighted_square_bound S ρ (V ^ 2) (ρ α) Q
      (A * K_swap) (Integration.Measure.Chart.chartAtlasPOU_finset_sum_eq_one (I := I) (M := M) b)
      ((chartAtlasPOU I M).le_one α b) (sq_nonneg V) h_bound
    simpa only [S, hN_pou_def, mul_assoc] using h_total
  · rw [hρ_zero α hbα, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg hN_pou_nn hA_nn) hK_swap_nn)
      (Finset.sum_nonneg (fun β _ => hQ_nn β))




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.PouComponentBound

end
