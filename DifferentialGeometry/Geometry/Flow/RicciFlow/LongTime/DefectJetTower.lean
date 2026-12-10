module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DuhamelWindow
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Succ

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.LongTime

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def nablaRicField (g h : SmoothRiemannianMetric I M) (p : ℕ) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (p + 2) :=
  Tensor0SField.domDomCongr (∞ : WithTop ℕ∞) (DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.acEquiv p) (Bounds.ricCovTower (I := I) g h p)

def defectJetField (g h : SmoothRiemannianMetric I M) (j : ℕ) (r : ℝ) :
    Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (j + 2) :=
  metricCovDeriv (I := I) g h j + (2 * r) • nablaRicField g h j

omit [CompleteSpace E] in
theorem nablaRicField_apply (gSeq : ℕ → ℝ → SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I M) (p i : ℕ) (s : ℝ) (x : M) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.nablaRicReal (I := I) gSeq h p i s x = nablaRicField (gSeq i s) h p x := by
  rw [nablaRicField, Tensor0SField.domDomCongr_apply]
  rfl

theorem defectJet_eq_field (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (h : SmoothRiemannianMetric I M) (j : ℕ) (r : ℝ) (x : M) :
    defectJet S h j r x = defectJetField (S.metric r) h j r x := by
  have := nablaRicField_apply (I := I) (fun _ s => S.metric s) h j 0 r x
  simp only [defectJet, defectJetField, this]
  rfl

theorem nablaRicField_succ_apply [IsManifold I 1 M] [IsManifold I 2 M]
    (g h : SmoothRiemannianMetric I M) (p : ℕ) (x : M) :
    nablaRicField g h (p + 1) x =
      TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (p + 2)
        (leviCivitaConnection (I := I) h) (nablaRicField g h p) x := by
  unfold nablaRicField
  rw [Tensor0SField.domDomCongr_apply, TensorNabla.Naturality.totalNabla0SFun_domDomCongr]
  have h1 : Bounds.ricCovTower (I := I) g h (p + 1) x =
      covStep (I := I) h (2 + p) (Bounds.ricCovTower (I := I) g h p) x := rfl
  rw [h1, covStep_apply]
  rfl

theorem defectJetField_succ_apply [IsManifold I 1 M] [IsManifold I 2 M]
    (g h : SmoothRiemannianMetric I M) (j : ℕ) (r : ℝ) (x : M) :
    defectJetField g h (j + 1) r x =
      TensorNabla.Iterated.totalNabla0SFun (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (j + 2)
        (leviCivitaConnection (I := I) h) (defectJetField g h j r) x := by
  have e1 : defectJetField g h (j + 1) r x =
      metricCovDeriv (I := I) g h (j + 1) x + (2 * r) • nablaRicField g h (j + 1) x := rfl
  rw [e1, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_succ_apply, nablaRicField_succ_apply]
  unfold defectJetField
  rw [TensorNabla.Iterated.totalNabla0SFun_add, TensorNabla.Iterated.totalNabla0SFun_smul]

end DifferentialGeometry.RicciFlow.LongTime
