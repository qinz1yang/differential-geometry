module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Estimates.TensorProductNorm
public import DifferentialGeometry.Geometry.TensorField.Reindexing.CovariantSlot

public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.Estimates

open _root_.Bundle Manifold
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem normSq0S_covGradBundleEquiv_smulRight
    (g : SmoothRiemannianMetric I M) (x : M) {r s : ℕ}
    (α : TangentSpace I x →L[ℝ] ℝ)
    (T : TensorField.TensorRSSpace r s I x) (D : TensorField.Tensor0SSpace r I x) :
    FiberMetric.normSq0S (I := I) g x (s + 1)
      ((TensorField.Reindexing.CovariantSlot.covGradBundleEquiv (I := I) r s x
        (α.smulRight T))
        D) =
      FiberMetric.normSq0S (I := I) g x 1 (TensorInner.Cotangent.dualToCotangent (I := I) α.toLinearMap) *
        FiberMetric.normSq0S (I := I) g x s (T D) := by
  classical
  let A := TensorInner.Cotangent.dualToCotangent (I := I) α.toLinearMap
  let e : Fin (1 + s) ≃ Fin (s + 1) := finCongr (Nat.add_comm 1 s)
  have heq :
      (TensorField.Reindexing.CovariantSlot.covGradBundleEquiv (I := I) r s x
        (α.smulRight T)) D =
      (TensorField.Tensor0SSpace.product A (T D)).domDomCongr e := by
    apply TensorField.tensor0SSpace_ext
    intro v
    change TensorField.Tensor0SSpace.eval
      ((TensorField.Reindexing.CovariantSlot.covGradBundleEquiv (I := I) r s x
        (α.smulRight T))
        D) v = _
    rw [TensorField.Reindexing.covGradBundleEquiv_apply_eval, ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply]
    change α (v 0) * (T D) (Matrix.vecTail v) = _
    rw [TensorField.Tensor0SSpace.domDomCongr_apply, TensorField.Tensor0SSpace.product_apply]
    have hhead : (fun i : Fin 1 => v (e (Fin.castAdd s i))) = fun _ => v 0 := by
      funext i
      fin_cases i
      rfl
    have htail : (fun i : Fin s => v (e (Fin.natAdd 1 i))) = Matrix.vecTail v := by
      funext i
      change v (e (Fin.natAdd 1 i)) = v i.succ
      congr 1
      apply Fin.ext
      simp [e]
    change α (v 0) * (T D) (Matrix.vecTail v) =
      A (fun i => v (e (Fin.castAdd s i))) * (T D) (fun i => v (e (Fin.natAdd 1 i)))
    rw [hhead, htail]
    simp [A]
  obtain ⟨basis, hON⟩ := Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have hinv := Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON
  rw [heq, normSq0S_domDomCongr (I := I) g x basis hinv e,
    normSq0S_prod (I := I) g x basis hinv]

end DifferentialGeometry.Geometry.Metric.TensorInner.Estimates
