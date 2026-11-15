module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RiemannFromRicci
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff ENNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : RealTimeInterval}

structure MixedCurvatureJet (S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D) where
  value : ∀ a : ℕ, ℕ → ℝ → Tensor0SField (I := Topology.Manifold.ThreeSpaceModel) (M := M) (n := ∞) (a + 4)
  spatial : ∀ a t, value a 0 t = curvCovDeriv (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) a
  time : ∀ a b t, t ∈ D.carrier → ∀ x (v : Fin (a + 4) → TangentSpace Topology.Manifold.ThreeSpaceModel x),
    value a (b + 1) t x v = derivWithin (fun s => value a b s x v) (D.carrier ∩ Set.Iic t) t +
      ∑ j : Fin (a + 4), value a b t x (Function.update v j
        (ricciEndAt (S.base.metric t) (metricRicciAt (S.base.metric t) x) (v j)))

def MixedCurvatureJet.norm {S : SolutionOn (I := Topology.Manifold.ThreeSpaceModel) (M := M) D}
    (J : MixedCurvatureJet S) (a b : ℕ) (t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S (I := Topology.Manifold.ThreeSpaceModel) (S.base.metric t) x (a + 4) (J.value a b t x))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
