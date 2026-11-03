module

public import DifferentialGeometry.Geometry.Comparison.Convexity.Geodesic
public import DifferentialGeometry.Topology.PathConvex

@[expose] public section

set_option autoImplicit false

open Set Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Topology

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle I M)]
variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun (x : M) ↦ TangentSpace I x)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
theorem isConvexWith_smallNormalBall
    (join : M → M → ℝ → M) (O : M) {r : ℝ}
    (hjoin : ∀ a ∈ smallNormalBall (I := I) O r, ∀ b ∈ smallNormalBall (I := I) O r,
      ContinuousOn (join a b) unitInterval ∧ join a b 0 = a ∧ join a b 1 = b)
    (hconv : ∀ a ∈ smallNormalBall (I := I) O r, ∀ b ∈ smallNormalBall (I := I) O r,
      ConvexOn ℝ unitInterval
        (fun t => (riemannianEDist I O (join a b t)).toReal ^ 2)) :
    IsGeodesicallyConvexWith join (smallNormalBall (I := I) O r) := by
  by_cases hr : 0 < r
  · have hball :
        smallNormalBall (I := I) O r =
          {x : M | (riemannianEDist I O x).toReal ^ 2 < r ^ 2} := by
      ext x
      rw [mem_smallNormalBall]
      constructor
      · intro hx
        have hx' : (riemannianEDist I O x).toReal < r :=
          (ENNReal.lt_ofReal_iff_toReal_lt
            (riemannianEDist_ne_top (I := I) O x)).mp hx
        exact (sq_lt_sq₀ (ENNReal.toReal_nonneg) hr.le).mpr hx'
      · intro hx
        have hx' : (riemannianEDist I O x).toReal < r :=
          (sq_lt_sq₀ (ENNReal.toReal_nonneg) hr.le).mp hx
        exact (ENNReal.lt_ofReal_iff_toReal_lt
          (riemannianEDist_ne_top (I := I) O x)).mpr hx'
    rw [hball]
    simpa [IsJoinConvexWith, IsGeodesicallyConvexWith] using
      (isJoinConvexWith_lt_of_convexOn (M := M) (join := join)
        (f := fun x => (riemannianEDist I O x).toReal ^ 2) (r := r ^ 2) (by
          intro a ha b hb
          change (riemannianEDist I O a).toReal ^ 2 < r ^ 2 at ha
          change (riemannianEDist I O b).toReal ^ 2 < r ^ 2 at hb
          have ha' : a ∈ smallNormalBall (I := I) O r := by
            rw [mem_smallNormalBall]
            exact (ENNReal.lt_ofReal_iff_toReal_lt
              (riemannianEDist_ne_top (I := I) O a)).mpr
                ((sq_lt_sq₀ (ENNReal.toReal_nonneg) hr.le).mp ha)
          have hb' : b ∈ smallNormalBall (I := I) O r := by
            rw [mem_smallNormalBall]
            exact (ENNReal.lt_ofReal_iff_toReal_lt
              (riemannianEDist_ne_top (I := I) O b)).mpr
                ((sq_lt_sq₀ (ENNReal.toReal_nonneg) hr.le).mp hb)
          obtain ⟨hcont, h0, h1⟩ := hjoin a ha' b hb'
          exact ⟨hcont, h0, h1, hconv a ha' b hb'⟩))
  · have hball : smallNormalBall (I := I) O r = ∅ := by
      ext x
      rw [mem_smallNormalBall]
      simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hr)]
    rw [hball]
    simp [IsGeodesicallyConvexWith]

end Riemannian
end Geometry
end DifferentialGeometry
