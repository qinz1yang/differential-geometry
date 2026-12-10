module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval

public section

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Integration.L2.Tensor



open DifferentialGeometry.Geometry.Metric.PointwiseInner
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensorInnerPointwise_eq_sum_unitModel
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : SmoothSections.SmoothCcTensor g 0 s) (x : M) {n : ℕ}
    (e : Fin n → TangentSpace I x)
    (bse : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hn : n = Module.finrank ℝ E) (hbse : ∀ i, bse i = e i)
    (horth : ∀ a b, g.inner x (e a) (e b) =
      if a = b then (1 : ℝ) else 0) :
    tensorInnerPointwise (I := I) (M := M) g 0 s x (A.toFun x) (B.toFun x) =
      ∑ J : Fin s → Fin n,
        unitModel (I := I) (M := M) g s A x
            (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) *
          unitModel (I := I) (M := M) g s B x
            (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
  classical
  rw [SmoothSections.SmoothCcTensor.toFun_apply, SmoothSections.SmoothCcTensor.toFun_apply]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.tensorInnerPointwise_eq_sum_componentS_mul
    (I := I) (M := M) g 0 s x e bse hn hbse horth
    (A.toSection x) (B.toSection x)]
  have hcomp : ∀ (T : SmoothSections.SmoothCcTensor g 0 s)
      (K : Fin 0 → Fin n)
      (J : Fin s → Fin n),
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 s
          (T.toSection x) n e K J =
        unitModel (I := I) (M := M) g s T x
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
    intro T K J
    rw [show DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.fiberNormSqComponent (I := I) (M := M) g x 0 s
        (T.toSection x) n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          T.toSection x) (DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.coframeS (I := I) (M := M) g x 0 e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) from rfl]
    rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.coframeS_zero_eq_unitZeroSec (I := I) (M := M) g x e K]
    rfl
  have hK : ∀ F : (Fin 0 → Fin n) → ℝ,
      (∑ K : Fin 0 → Fin n, F K) = F Fin.elim0 := by
    intro F
    rw [Finset.sum_eq_single Fin.elim0]
    · intro q _ hq
      exact absurd (Subsingleton.elim q Fin.elim0) hq
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hK]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [hcomp A Fin.elim0 J, hcomp B Fin.elim0 J]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma tensorInnerPointwise_domDomCongr
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : SmoothSections.SmoothCcTensor g 0 s) (σ : Equiv.Perm (Fin s)) (x : M) :
    tensorInnerPointwise (I := I) (M := M) g 0 s x (A.toFun x)
        ((Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ B).toFun x) =
      tensorInnerPointwise (I := I) (M := M) g 0 s x
        ((Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ.symm A).toFun x) (B.toFun x) := by
  classical
  obtain ⟨basis, horth⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  rw [tensorInnerPointwise_eq_sum_unitModel (I := I) (M := M) g s A
      (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ B) x basis basis rfl (fun _ => rfl) horth,
    tensorInnerPointwise_eq_sum_unitModel (I := I) (M := M) g s
      (Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ.symm A) B x basis basis rfl
      (fun _ => rfl) horth]
  simp_rw [Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection_unitModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  let tau : (Fin s → Fin (Module.finrank ℝ E)) ≃
      (Fin s → Fin (Module.finrank ℝ E)) :=
    Equiv.arrowCongr σ.symm (Equiv.refl (Fin (Module.finrank ℝ E)))
  refine Fintype.sum_equiv tau
    (fun J =>
      unitModel (I := I) (M := M) g s A x
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (basis (J k))) *
        unitModel (I := I) (M := M) g s B x
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (basis (J (σ k)))))
    (fun J =>
      unitModel (I := I) (M := M) g s A x
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (basis (J (σ.symm k)))) *
        unitModel (I := I) (M := M) g s B x
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x
            (basis (J k))))
    (fun J => ?_)
  have htau : tau J = fun k => J (σ k) := by
    funext k
    simp [tau, Equiv.arrowCongr]
  rw [htau]
  simp [Equiv.apply_symm_apply]

theorem tensorL2Inner_domDomCongr
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : SmoothSections.SmoothCcTensor g 0 s) (σ : Equiv.Perm (Fin s)) :
    Pairing.tensorL2Inner (I := I) (M := M) g 0 s A.toFun
        ((Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ B).toFun) =
      Pairing.tensorL2Inner (I := I) (M := M) g 0 s
        ((Spectral.Tensor.CovGrad.RicciDeTurck.domDomCongrSection (I := I) g σ.symm A).toFun) B.toFun := by
  unfold Pairing.tensorL2Inner
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      tensorInnerPointwise_domDomCongr (I := I) (M := M) g A B σ x)



end DifferentialGeometry.Analysis.Integration.L2.Tensor

end
