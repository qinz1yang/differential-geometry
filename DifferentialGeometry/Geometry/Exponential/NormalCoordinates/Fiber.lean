import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
import DifferentialGeometry.Geometry.Exponential.PathLifting
import DifferentialGeometry.Geometry.Exponential.RadialGeodesic
import DifferentialGeometry.Geometry.Exponential.RadialPath
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Path.Reparametrization
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift
import DifferentialGeometry.Topology.Covering.FiberMonotonicity

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem nonempty_embedding_fiber_framedExpMap
    (g : SmoothRiemannianMetric I M) {p q : M} {R r s : ℝ}
    (hqs : riemannianEDistOf g p q < ENNReal.ofReal s)
    (hfit : r + s < R)
    (hdom : ∀ z ∈ Metric.ball (0 : E) R,
      normalFrame g p z ∈ expDomain g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R)) :
    Nonempty
      ({u : E | u ∈ Metric.ball (0 : E) r ∧ framedExpMap g p u = p} ↪
        {u : E | u ∈ Metric.ball (0 : E) (r + s) ∧ framedExpMap g p u = q}) := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hrad : ∀ {x : E} {η : ℝ → E} {a b : ℝ}, a ≤ b →
      ContDiffOn ℝ 1 η (Icc a b) → η a = x →
      (∀ t ∈ Icc a b, η t ∈ Metric.ball (0 : E) R) →
      ENNReal.ofReal (‖η b‖ - ‖η a‖) ≤
        Manifold.pathELength I (framedExpMap g p ∘ η) a b := by
    intro x η a b hab hη hηa hηmem
    exact norm_sub_le_pathELength_framedExpMap g hEnorm p hab hη
      (fun t ht => hdom (η t) (hηmem t ht))
  have hc : ∃ c : Path p q, Path.IsContMDiffWithSittingInstants (I := I) 1 c ∧
      Path.riemannianELength (I := I) c < ENNReal.ofReal s := by
    obtain ⟨c, hcflat, hclen⟩ :=
      Manifold.exists_path_isContMDiffWithSittingInstants_of_riemannianEDist_lt (I := I) hqs
    exact ⟨c, hcflat, hclen⟩
  exact DifferentialGeometry.Topology.Covering.exists_embedding_fiber_of_radial_length_lower_bound (F := framedExpMap g p)
    hloc (by rw [framedExpMap_apply, map_zero, expMap_zero]) hrad hc hfit

theorem encard_fiber_framedExpMap_le
    (g : SmoothRiemannianMetric I M) {p q : M} {R r s : ℝ}
    (hqs : riemannianEDistOf g p q < ENNReal.ofReal s)
    (hfit : r + s < R)
    (hdom : ∀ z ∈ Metric.ball (0 : E) R,
      normalFrame g p z ∈ expDomain g p)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (framedExpMap g p) (Metric.ball (0 : E) R)) :
    {u : E | u ∈ Metric.ball (0 : E) r ∧ framedExpMap g p u = p}.encard ≤
      {u : E | u ∈ Metric.ball (0 : E) (r + s) ∧ framedExpMap g p u = q}.encard := by
  obtain ⟨f⟩ := nonempty_embedding_fiber_framedExpMap g hqs hfit hdom hloc
  exact f.encard_le

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
