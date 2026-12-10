module

public import DifferentialGeometry.Geometry.Curvature.Riemann.FiniteMetric
public import DifferentialGeometry.Geometry.Metric.Pullback.FiniteRegularityProof
public import DifferentialGeometry.Topology.Manifold.TransportedCarrier

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.Pullback

open DifferentialGeometry.Topology

section Metric

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX}
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

def metric {r : ℕ∞} (F : X ≃ₘ^r⟮IX, I⟯ N) {m n : WithTop ℕ∞}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _)) (hmn : m ≤ n)
    (hmr : m + 1 ≤ r) :
    ContMDiffRiemannianMetric IX m EX
      (TangentSpace IX : TransportedCarrier F.toHomeomorph → Type _) :=
  finitePullbackMetric g (TransportedCarrier.identity F) hmn hmr

omit [FiniteDimensional ℝ E] in
@[simp] theorem metric_inner {r : ℕ∞} (F : X ≃ₘ^r⟮IX, I⟯ N)
    {m n : WithTop ℕ∞} (g : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _))
    (hmn : m ≤ n) (hmr : m + 1 ≤ r) (y : TransportedCarrier F.toHomeomorph)
    (v w : TangentSpace IX y) :
    (DifferentialGeometry.Geometry.Metric.Pullback.metric F g hmn hmr).inner y v w =
      g.inner y.point (mfderiv IX I (TransportedCarrier.identity F) y v)
        (mfderiv IX I (TransportedCarrier.identity F) y w) :=
  rfl

omit [FiniteDimensional ℝ E] in
theorem metric_eq_pullback {r : ℕ∞} (F : X ≃ₘ^r⟮IX, I⟯ N)
    {m n : WithTop ℕ∞} (g : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _))
    (hmn : m ≤ n) (hmr : m + 1 ≤ r) :
    DifferentialGeometry.Geometry.Metric.Pullback.metric F g hmn hmr =
      Bundle.ContMDiffRiemannianMetric.pullback g (TransportedCarrier.identity F)
        (TransportedCarrier.identity F).contMDiff
        (fun y => by
          have hr : (↑r : WithTop ℕ∞) ≠ 0 := withTop_ne_zero_of_add_one_le hmr
          rw [← (TransportedCarrier.identity F).mfderivToContinuousLinearEquiv_coe hr]
          exact ((TransportedCarrier.identity F).mfderivToContinuousLinearEquiv hr y).injective)
        hmn hmr := by
  exact finitePullbackMetric_eq_pullback g (TransportedCarrier.identity F) hmn hmr

end Metric

section Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {HX : Type*} [TopologicalSpace HX] {IX : ModelWithCorners ℝ E HX} [IX.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

def identityThree {r : ℕ∞} (F : X ≃ₘ^r⟮IX, I⟯ N) (hr : 3 ≤ r) :
    TransportedCarrier F.toHomeomorph ≃ₘ^3⟮IX, I⟯ N where
  toEquiv := (TransportedCarrier.identity F).toEquiv
  contMDiff_toFun := (TransportedCarrier.identity F).contMDiff.of_le (WithTop.coe_le_coe.mpr hr)
  contMDiff_invFun :=
    (TransportedCarrier.identity F).symm.contMDiff.of_le (WithTop.coe_le_coe.mpr hr)

theorem metric_sectionalCurvature {r : ℕ∞} (F : X ≃ₘ^r⟮IX, I⟯ N)
    {m n : WithTop ℕ∞} (g : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _))
    (hmn : m ≤ n) (hmr : m + 1 ≤ r) (hr : 3 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (y : TransportedCarrier F.toHomeomorph) (v w : TangentSpace IX y) :
    (DifferentialGeometry.Geometry.Metric.Pullback.metric F g hmn hmr).sectionalCurvature y v w =
      g.sectionalCurvature y.point (mfderiv IX I (TransportedCarrier.identity F) y v)
        (mfderiv IX I (TransportedCarrier.identity F) y w) :=
  ContMDiffRiemannianMetric.sectionalCurvature_eq_of_pullback
    (DifferentialGeometry.Geometry.Metric.Pullback.metric F g hmn hmr) g hm hn
    (DifferentialGeometry.Geometry.Metric.Pullback.identityThree F hr) (fun _ _ _ => rfl) y v w

theorem metric_sectionalCurvature_nonneg {r : ℕ∞} (F : X ≃ₘ^r⟮IX, I⟯ N)
    {m n : WithTop ℕ∞} (g : ContMDiffRiemannianMetric I n E (TangentSpace I : N → Type _))
    (hmn : m ≤ n) (hmr : m + 1 ≤ r) (hr : 3 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hsec : ∀ (x : N) (v w : TangentSpace I x), 0 ≤ g.sectionalCurvature x v w)
    (y : TransportedCarrier F.toHomeomorph) (v w : TangentSpace IX y) :
    0 ≤ (DifferentialGeometry.Geometry.Metric.Pullback.metric F g hmn hmr).sectionalCurvature y v w := by
  rw [DifferentialGeometry.Geometry.Metric.Pullback.metric_sectionalCurvature F g hmn hmr hr hm hn]
  exact hsec _ _ _

end Sectional

end DifferentialGeometry.Geometry.Metric.Pullback
