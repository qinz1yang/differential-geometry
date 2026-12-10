module

public import DifferentialGeometry.Geometry.Metric.Product
public import DifferentialGeometry.Topology.Diffeomorph.Product

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph

open Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace Real F]
  [FiniteDimensional Real F]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {G : Type*} [TopologicalSpace G]
variable {J : ModelWithCorners Real F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N]
variable [T2Space M] [T2Space N]

theorem pullbackMetricCross_prodCongrCross
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace Real E']
    [FiniteDimensional Real E']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace Real F']
    [FiniteDimensional Real F']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners Real E' H'}
    {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners Real F' G'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    [T2Space M']
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' ∞ N']
    [T2Space N']
    (g : SmoothRiemannianMetric I' M') (h : SmoothRiemannianMetric J' N')
    (Phi : M ≃ₘ⟮I, I'⟯ M') (Psi : N ≃ₘ⟮J, J'⟯ N') :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.prod h) (Phi.prodCongrCross Psi) =
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi).prod
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Psi) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hPhi : MDiffAt (Phi : M → M') x.1 :=
    Phi.contMDiff.mdifferentiableAt (by simp)
  have hPsi : MDiffAt (Psi : N → N') x.2 :=
    Psi.contMDiff.mdifferentiableAt (by simp)
  unfold DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross SmoothRiemannianMetric.prod
  unfold DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackInnerCross localPullInner
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    add_apply, mfderiv_fst, mfderiv_snd]
  rw [Diffeomorph.coe_prodCongrCross]
  rw [mfderiv_prodMap hPhi hPsi]
  simp [ContinuousLinearMap.prodMap]
  rfl

theorem pullbackMetricCross_prodCongr
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace Real E']
    [FiniteDimensional Real E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners Real E' H'}
    {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners Real F G'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    [T2Space M']
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' ∞ N']
    [T2Space N']
    (g : SmoothRiemannianMetric I' M') (h : SmoothRiemannianMetric J' N')
    (Phi : M ≃ₘ⟮I, I'⟯ M') (Psi : N ≃ₘ⟮J, J'⟯ N') :
    DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g.prod h) (Phi.prodCongr Psi) =
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Phi).prod
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross h Psi) := by
  simpa only [Diffeomorph.prodCongrCross_eq_prodCongr] using
    Diffeomorph.pullbackMetricCross_prodCongrCross g h Phi Psi

theorem pullbackMetric_prodCongr
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Phi : M ≃ₘ⟮I, I⟯ M) (Psi : N ≃ₘ⟮J, J⟯ N) :
    Diffeomorph.pullbackMetric (g.prod h) (Phi.prodCongr Psi) =
      (Diffeomorph.pullbackMetric g Phi).prod
        (Diffeomorph.pullbackMetric h Psi) := by
  simpa only [Diffeomorph.pullbackMetricCross_eq_pullbackMetric] using
    Diffeomorph.pullbackMetricCross_prodCongr g h Phi Psi

end DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph
