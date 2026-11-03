module

public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Separation.Hausdorff
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

@[expose] public section

open Bundle Filter
open scoped Topology

namespace FiberBundle

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
  {V : B → Type*} [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

instance instT2SpaceTotalSpace [T2Space B] [T2Space F] : T2Space (TotalSpace F V) :=
  DifferentialGeometry.FiberBundle.t2Space_totalSpace

end FiberBundle
