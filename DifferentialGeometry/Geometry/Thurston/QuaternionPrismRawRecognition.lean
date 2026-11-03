module

public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismCircleBundleRaw
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismSpaceFormFaithful

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
universe u

namespace DifferentialGeometry.Geometry.QuaternionPrismRawRecognition

open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismCircleBundleRaw
open DifferentialGeometry.Geometry.QuaternionPrismSpaceFormFaithful

theorem noncyclic_prismRaw (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    Nat.card (spaceForm n).group = 4 * n ∧
      (∃ a b : (spaceForm n).group, a * b ≠ b * a) ∧
      Nonempty (RawGraphPresentation (NoCuts.carrier
        ((spaceForm n).manifold.ulift.{0, u}))) := by
  exact ⟨prismSpaceFormGroup_card n,
    prismSpaceForm_noncommutative n hn,
    prismHopfRawPresentation_ulift n⟩

end DifferentialGeometry.Geometry.QuaternionPrismRawRecognition
