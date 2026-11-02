import Mathlib.Topology.Homotopy.Lifting
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Lift
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Pullback.Local
import DifferentialGeometry.Geometry.Metric.Path.Reparametrization

set_option autoImplicit false

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
theorem localIsometry_loopTransport_dist_le
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens E)
    (f : U → M) (hf : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ f)
    (T : U → U) {x y : U} (j : Path x y)
    {η : ℝ → U} (hη : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 η (Icc (0 : ℝ) 1))
    (hη0 : η 0 = T x) (hη1 : η 1 = T y) :
    let gPull := localPullMetric g f hf
    let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) :=
      ⟨gPull.toRiemannianMetric⟩
    Manifold.pathELength 𝓘(ℝ, E) η 0 1 = Manifold.pathELength 𝓘(ℝ, E) j.extend 0 1 →
    Manifold.pathELength 𝓘(ℝ, E) j.extend 0 1 = riemannianEDistOf gPull x y →
    riemannianEDistOf gPull (T x) (T y) ≤ riemannianEDistOf gPull x y := by
  dsimp only
  intro hlen hjlen
  let gPull := localPullMetric g f hf
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : U → Type _) :=
    ⟨gPull.toRiemannianMetric⟩
  calc
    riemannianEDistOf gPull (T x) (T y) ≤
        Manifold.pathELength 𝓘(ℝ, E) η 0 1 :=
      Manifold.riemannianEDist_le_pathELength hη hη0 hη1 zero_le_one
    _ = Manifold.pathELength 𝓘(ℝ, E) j.extend 0 1 := hlen
    _ = riemannianEDistOf gPull x y := hjlen


theorem lift_end_eq_zero_of_fixed
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {F : E → M} {U : Set E} (hU : IsOpen U)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ F U)
    {p : M} {c : Path p p} {z : E} {r : Path p (F z)}
    {A : ℝ → E}
    (hA : isLiftOn F c.extend U 0 0 1 A)
    (hB : isLiftOn F (Path.refl p).extend U 0 0 1 (fun _ : ℝ => (0 : E)))
    {P Q : ℝ → E}
    (hP : isLiftOn F (c.trans r).extend U 0 0 1 P)
    (hQ : isLiftOn F ((Path.refl p).trans r).extend U 0 0 1 Q)
    (hfix : P 1 = z) (hQ1 : Q 1 = z) : A 1 = 0 :=
  isLiftOn.end_eq_of_append hU hloc hA hB hP hQ (hfix.trans hQ1.symm)

end DifferentialGeometry.Geometry.Metric
