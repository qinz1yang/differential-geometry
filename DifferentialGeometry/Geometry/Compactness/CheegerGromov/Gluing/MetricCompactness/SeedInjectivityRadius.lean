module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.MetricCompactness.Assumptions
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem MetricCompactSeed.hasInjRadiusAt_mu
    {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
    (b : MetricCompactSeed (I := I) X) (k : ℕ) (x : (X.obj k).M) :
    HasInjRadiusAt (I := I) (X.obj k) x
      (b.decay.mu (b.decay.dist k x (X.obj k).basepoint)) :=
  b.decay.decay k x

end CheegerGromovCompactness
end DifferentialGeometry
