module

public import DifferentialGeometry.Topology.Homology.EuclideanSimplexGenerator
public import DifferentialGeometry.Topology.Homology.EuclideanLocalTop

@[expose] public section

noncomputable section

open scoped ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

private theorem euclideanStandardSimplexClass_eq_or_eq_neg_generator :
    DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u} =
        DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
          (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0 ∨
      DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u} =
        -DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
          (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0 := by
  let E := DifferentialGeometry.Topology.liftedSphereSpace.{u} 1
  let hd : Module.finrank ℝ E = 1 + 2 :=
    DifferentialGeometry.Topology.liftedSphereSpace_finrank 1
  let e := DifferentialGeometry.Topology.integralEuclideanLocalTopEquiv E 1 hd 0
  let g := DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator E 1 hd 0
  have hgen : e g = 1 := by
    simpa only [e, g] using
      DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator_coordinate E 1 hd 0
  have hu : IsUnit (e DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}) :=
    (DifferentialGeometry.RicciFlow.Surgery.Topology.isUnit_apply_iff_bijective_zsmul e DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}).mpr
      DifferentialGeometry.Topology.SimplexDegree.euclideanStandardSimplexClass_generator
  rcases Int.isUnit_iff.mp hu with h | h
  · left
    exact e.injective (by rw [h, hgen])
  · right
    exact e.injective (by rw [h, map_neg, hgen])

theorem localOrientationClass_generator (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) := by
  apply DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass_generator_of_euclideanStandardSimplex o x
  rcases euclideanStandardSimplexClass_eq_or_eq_neg_generator with h | h
  · rw [h]
    exact DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator_zsmul_bijective
      (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
      (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0
  · rw [h]
    have hg := DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator_zsmul_bijective
      (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
      (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0
    have hfun : (fun z : ℤ => z • -DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
        (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0) =
        (fun z : ℤ => z • DifferentialGeometry.Topology.integralEuclideanLocalTopGenerator
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 1
          (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1) 0) ∘
          (fun z : ℤ => -z) := by
      funext z
      simp only [Function.comp_apply]
      rw [zsmul_neg, neg_zsmul]
    rw [hfun]
    exact hg.comp neg_bijective

end DifferentialGeometry.Topology.ThreeManifold
