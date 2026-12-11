module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Lifting
public import DifferentialGeometry.Topology.Covering.Isometry
public import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Geodesic

public section

noncomputable section

namespace DifferentialGeometry.Hyperboloid

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem exists_isometryEquiv_eq_lift
    {A B : Type*} [PseudoEMetricSpace A] [PseudoEMetricSpace B]
    (q : Hyperboloid E → A) (p : Hyperboloid F → B)
    (hq : IsCoveringMap q) (hp : IsCoveringMap p)
    (hqball : ∀ x r, 0 < r → q '' Metric.ball x r = Metric.eball (q x) (ENNReal.ofReal r))
    (hpball : ∀ y r, 0 < r → p '' Metric.ball y r = Metric.eball (p y) (ENNReal.ofReal r))
    (a : A ≃ᵢ B) (f : C(Hyperboloid E, Hyperboloid F))
    (hcomm : ∀ x, p (f x) = a (q x)) :
    ∃ e : Hyperboloid E ≃ᵢ Hyperboloid F, ∀ x, e x = f x := by
  let _ : ContractibleSpace (Hyperboloid E) := spaceHomeomorph.contractibleSpace
  let _ : ContractibleSpace (Hyperboloid F) := spaceHomeomorph.contractibleSpace
  let _ : LocallyPathConnectedSpace (Hyperboloid E) :=
    (spaceHomeomorph (E := E)).symm.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace (Hyperboloid F) :=
    (spaceHomeomorph (E := F)).symm.locallyPathConnectedSpace
  exact DifferentialGeometry.Topology.Covering.IsCoveringMap.exists_isometryEquiv_eq_lift
    (hthroughX := fun x y hxy => exists_isometry_through hxy)
    (hthroughY := fun x y hxy => exists_isometry_through hxy)
    q p hq hp hqball hpball a f hcomm

end DifferentialGeometry.Hyperboloid
