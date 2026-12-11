module

public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Topology.Covering.Basepoint
public import DifferentialGeometry.Geometry.Metric.UniversalCover.Metric
public import DifferentialGeometry.Topology.Covering.Smooth.LocalDiffeomorph

public section

set_option autoImplicit false
noncomputable section
open scoped _root_.Manifold ContDiff

namespace DifferentialGeometry.Topology.Covering.UniversalCover
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M]
  {a b : M}

theorem pullbackMetric_changeBasepointDiffeomorph
    (g : SmoothRiemannianMetric I M) (γ : Path.Homotopic.Quotient b a) :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (let _ : Inhabited M := ⟨b⟩; liftedMetric g) (changeBasepointDiffeomorph I γ) =
      (let _ : Inhabited M := ⟨a⟩; liftedMetric g) := by
  let Phi := changeBasepointDiffeomorph I γ
  have hd (x : @UniversalCover M _ ⟨a⟩) :
      mfderiv I I Phi x = ContinuousLinearMap.id ℝ E := by
    let _ : Inhabited M := ⟨a⟩
    have ha := (proj_hasMFDerivAt_id (I := I) x).mfderiv
    let _ : Inhabited M := ⟨b⟩
    have hb := proj_hasMFDerivAt_id (I := I) (Phi x)
    have hc := mfderiv_comp x hb.mdifferentiableAt
      (Phi.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0) x)
    rw [hb.mfderiv] at hc
    erw [ContinuousLinearMap.id_comp] at hc
    exact hc.symm.trans ha
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner]
  change g.inner x.1 (mfderiv I I Phi x v) (mfderiv I I Phi x w) = g.inner x.1 v w
  rw [hd]
  rfl

end DifferentialGeometry.Topology.Covering.UniversalCover
