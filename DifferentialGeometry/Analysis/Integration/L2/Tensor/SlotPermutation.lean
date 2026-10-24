import DifferentialGeometry.Analysis.Integration.L2.Pairing.Algebra
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricCongr
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotCurry.Parseval

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Integral
namespace L2

open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensorInnerPointwise_eq_sum_unitModel
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (A B : SmoothCcTensor g 0 s) (x : M) {n : ℕ}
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
  rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply]
  rw [tensorInnerPointwise_eq_sum_componentS_mul
    (I := I) (M := M) g 0 s x e bse hn hbse horth
    (A.toSection x) (B.toSection x)]
  have hcomp : ∀ (T : SmoothCcTensor g 0 s)
      (K : Fin 0 → Fin n)
      (J : Fin s → Fin n),
      fiberNormSqComponent (I := I) (M := M) g x 0 s
          (T.toSection x) n e K J =
        unitModel (I := I) (M := M) g s T x
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) := by
    intro T K J
    rw [show fiberNormSqComponent (I := I) (M := M) g x 0 s
        (T.toSection x) n e K J =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from
          T.toSection x) (coframeS (I := I) (M := M) g x 0 e K))
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) from rfl]
    rw [coframeS_zero_eq_unitZeroSec (I := I) (M := M) g x e K]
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
    (A B : SmoothCcTensor g 0 s) (σ : Equiv.Perm (Fin s)) (x : M) :
    tensorInnerPointwise (I := I) (M := M) g 0 s x (A.toFun x)
        ((domDomCongrSection (I := I) g σ B).toFun x) =
      tensorInnerPointwise (I := I) (M := M) g 0 s x
        ((domDomCongrSection (I := I) g σ.symm A).toFun x) (B.toFun x) := by
  classical
  obtain ⟨basis, horth⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g x
  rw [tensorInnerPointwise_eq_sum_unitModel (I := I) (M := M) g s A
      (domDomCongrSection (I := I) g σ B) x basis basis rfl (fun _ => rfl) horth,
    tensorInnerPointwise_eq_sum_unitModel (I := I) (M := M) g s
      (domDomCongrSection (I := I) g σ.symm A) B x basis basis rfl
      (fun _ => rfl) horth]
  simp_rw [domDomCongrSection_unitModel,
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
    (A B : SmoothCcTensor g 0 s) (σ : Equiv.Perm (Fin s)) :
    tensorL2Inner (I := I) (M := M) g 0 s A.toFun
        ((domDomCongrSection (I := I) g σ B).toFun) =
      tensorL2Inner (I := I) (M := M) g 0 s
        ((domDomCongrSection (I := I) g σ.symm A).toFun) B.toFun := by
  unfold tensorL2Inner
  exact MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x =>
      tensorInnerPointwise_domDomCongr (I := I) (M := M) g A B σ x)

end L2
end Integral
end DifferentialGeometry

end
