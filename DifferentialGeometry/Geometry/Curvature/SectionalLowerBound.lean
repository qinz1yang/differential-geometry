module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (ThreeSpaceModel)
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def SecLower (g : SmoothRiemannianMetric ThreeSpaceModel M) (c : ℝ) (U : Set M) : Prop :=
  ∀ x ∈ U, ∀ v w : TangentSpace ThreeSpaceModel x,
    c * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) ≤
      metricRm04At g x (fun i : Fin 4 => ![v, w, w, v] i)

omit [T2Space M] [SigmaCompactSpace M] in
private theorem sectional_area_nonneg (g : SmoothRiemannianMetric ThreeSpaceModel M) (y : M)
    (v w : TangentSpace ThreeSpaceModel y) :
    0 ≤ g.inner y v v * g.inner y w w - (g.inner y v w) ^ 2 := by
  let K : InnerProductSpace.Core ℝ (TangentSpace ThreeSpaceModel y) :=
    g.toRiemannianMetric.toCore y
  have hK : ContinuousAt (fun z : TangentSpace ThreeSpaceModel y => K.inner z z) 0 :=
    g.toRiemannianMetric.continuousAt y
  have hKb : Bornology.IsVonNBounded ℝ
      {z : TangentSpace ThreeSpaceModel y | RCLike.re (K.inner z z) < 1} :=
    g.toRiemannianMetric.isVonNBounded y
  let : NormedAddCommGroup (TangentSpace ThreeSpaceModel y) :=
    K.toNormedAddCommGroupOfTopology hK hKb
  let : InnerProductSpace ℝ (TangentSpace ThreeSpaceModel y) :=
    InnerProductSpace.ofCoreOfTopology K hK hKb
  have hinner (a b : TangentSpace ThreeSpaceModel y) : inner ℝ a b = g.inner y a b := rfl
  have hcs := real_inner_mul_inner_self_le v w
  rw [hinner v w, hinner v v, hinner w w] at hcs
  nlinarith

omit [T2Space M] [SigmaCompactSpace M] in
theorem SecLower.mono {g : SmoothRiemannianMetric ThreeSpaceModel M} {a b : ℝ} {U : Set M}
    (h : SecLower g b U) (hab : a ≤ b) : SecLower g a U := by
  intro y hy v w
  exact (mul_le_mul_of_nonneg_right hab (sectional_area_nonneg g y v w)).trans (h y hy v w)

end DifferentialGeometry.Geometry.Curvature
