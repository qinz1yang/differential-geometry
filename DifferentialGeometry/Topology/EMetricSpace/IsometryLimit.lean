module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Separation.Hausdorff

@[expose] public section

noncomputable section

namespace DifferentialGeometry

theorem isometry_of_tendsto_edist {P Q : Type*} [PseudoEMetricSpace P] [PseudoEMetricSpace Q]
    {f : Nat -> P -> Q} {g : P -> Q}
    (hconv : forall x : P, Filter.Tendsto (fun k : Nat => f k x) Filter.atTop (nhds (g x)))
    (hdist : forall x y : P,
      Filter.Tendsto (fun k : Nat => edist (f k x) (f k y)) Filter.atTop (nhds (edist x y))) :
    Isometry g := by
  intro x y
  exact tendsto_nhds_unique ((hconv x).edist (hconv y)) (hdist x y)

end DifferentialGeometry
