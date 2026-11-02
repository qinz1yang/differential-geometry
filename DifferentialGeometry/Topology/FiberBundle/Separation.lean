import Mathlib.Topology.FiberBundle.Basic
import Mathlib.Topology.Separation.Hausdorff
import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

open Bundle Filter
open scoped Topology

namespace FiberBundle

variable {B F : Type*} [TopologicalSpace B] [TopologicalSpace F]
  {V : B → Type*} [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

instance instT2SpaceTotalSpace [T2Space B] [T2Space F] : T2Space (TotalSpace F V) :=
  DifferentialGeometry.FiberBundle.t2Space_totalSpace

end FiberBundle
