module

public import DifferentialGeometry.Analysis.InnerProductSpace.TwoStratumGraphRank
public import DifferentialGeometry.Geometry.Metric.Approximation.OrthogonalAnchorAlignment
public import DifferentialGeometry.Geometry.Metric.CircleCoordinateEnclosure

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric

namespace DifferentialGeometry.Geometry.Metric.Approximation

theorem plane_circle_coordinate_enclosure (q : WithLp 2 (EuclideanSpace ℝ (Fin 2) × Unit))
    (hq : ‖q.fst‖ ≤ 8) : dist q (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), ())) < 10 :=
  dist_lt_ten_of_circle_coordinate id (fun x => x.fst) rfl (by simp) (by simp) (by simp) hq

def unitPlaneSplitting :
    KleinerLottApproximation.KleinerLottApprox (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), ()))
      (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), ())) (1 / 4) :=
  (IsometryEquiv.refl _).toKleinerLottApprox rfl (by norm_num) (by norm_num)

theorem unitPlaneSplitting_compatible :
    SplittingCompatible unitPlaneSplitting unitPlaneSplitting (1 / 10) := by
  let : Unique (EuclideanSpace ℝ (Fin (2 - 2))) :=
    { default := 0
      uniq := fun v => by ext i; exact absurd i.isLt (by simp) }
  apply splittingCompatible_of_exact_factorization unitPlaneSplitting unitPlaneSplitting le_rfl
    (by norm_num) (by norm_num)
    (LinearIsometryEquiv.withLpProdUnique 2 ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin (2 - 2)))).symm
    ((IsometryEquiv.withLpUniqueProd 2 (EuclideanSpace ℝ (Fin (2 - 2))) Unit))
    rfl
  intro x _
  rfl

theorem unitPlaneSplitting_orthogonal_alignment :
    ∃ Aₒ : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ x ∈ ball (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), ())) (1 / 10)⁻¹,
        ‖(unitPlaneSplitting.toFun x).fst‖ ≤ (1 / 10)⁻¹ / 2 →
          ‖(unitPlaneSplitting.toFun x).fst - Aₒ (unitPlaneSplitting.toFun x).fst‖ ≤
            (24 * ((2 : ℕ) : ℝ) + 1) * (1 / 10) :=
  exists_orthogonal_alignment_of_splittingCompatible_equal_rank unitPlaneSplitting
    unitPlaneSplitting unitPlaneSplitting_compatible (by norm_num)

end DifferentialGeometry.Geometry.Metric.Approximation

namespace ContinuousLinearMap

theorem identity_reference_projected_rank :
    let P := (ContinuousLinearMap.id ℝ ℝ).range.orthogonalProjectionOnto.comp
      (ContinuousLinearMap.id ℝ ℝ)
    Function.Surjective P ∧
      ‖ContinuousLinearMap.id ℝ ℝ - (ContinuousLinearMap.id ℝ ℝ).range.subtypeL.comp P‖ ≤ 0 ∧
      ∀ v ∈ P.kerᗮ, 1 / 2 * ‖v‖ ≤ ‖P v‖ ∧ ‖P v‖ ≤ 3 * 1 * ‖v‖ :=
  projected_rank_of_reference_graph (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) (fun z => by simp) (norm_id_le)
    (fun z => by rw [adjoint_id, id_apply]; nlinarith [norm_nonneg z])
    (norm_id_le.trans (by norm_num)) (by simp) (by norm_num) zero_le_one

end ContinuousLinearMap
