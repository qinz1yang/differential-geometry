module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import DifferentialGeometry.Analysis.Elliptic.Operator.Variational

@[expose] public section

section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Scalar



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

noncomputable def resolventL2 (g : SmoothRiemannianMetric I M) :
    Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g) :=
  (Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g).comp (Elliptic.Operator.resolvent (I := I) (M := M) g)

@[simp] lemma resolventL2_apply (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    resolventL2 (I := I) (M := M) g f =
      Elliptic.Regularity.LaplacianDomain.H1ComplToLp (I := I) (M := M) g (Elliptic.Operator.resolvent (I := I) (M := M) g f) := rfl

private lemma inner_resolventL2_eq_inner_resolvent
    (g : SmoothRiemannianMetric I M)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ⟪resolventL2 (I := I) (M := M) g f, h⟫_ℝ =
      ⟪Elliptic.Operator.resolvent (I := I) (M := M) g f,
        Elliptic.Operator.resolvent (I := I) (M := M) g h⟫_ℝ := by
  rw [resolventL2_apply]
  have hvar := Elliptic.Operator.resolvent_inner_eq_lpFunctional (I := I) (M := M) g h
    (Elliptic.Operator.resolvent (I := I) (M := M) g f)
  rw [← hvar]
  exact real_inner_comm _ _

theorem resolventL2_symm
    (g : SmoothRiemannianMetric I M)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure (I := I) (M := M) g)) :
    ⟪resolventL2 (I := I) (M := M) g f, h⟫_ℝ =
      ⟪f, resolventL2 (I := I) (M := M) g h⟫_ℝ := by
  rw [inner_resolventL2_eq_inner_resolvent (I := I) (M := M) g f h]
  rw [show ⟪f, resolventL2 (I := I) (M := M) g h⟫_ℝ =
      ⟪resolventL2 (I := I) (M := M) g h, f⟫_ℝ from real_inner_comm _ _]
  rw [inner_resolventL2_eq_inner_resolvent (I := I) (M := M) g h f]
  exact real_inner_comm _ _

theorem resolventL2_isSelfAdjoint (g : SmoothRiemannianMetric I M) :
    IsSelfAdjoint (resolventL2 (I := I) (M := M) g) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f h
  exact resolventL2_symm (I := I) (M := M) g f h



end DifferentialGeometry.Analysis.Spectral.Scalar

end
