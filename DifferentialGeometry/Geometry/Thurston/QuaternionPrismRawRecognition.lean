module

public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismCircleBundleRaw
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismConjugateRaw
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

namespace DifferentialGeometry.Geometry.QuaternionPrismHopfPresentation

open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismCircleBundleRaw
open DifferentialGeometry.Geometry.QuaternionPrismConjugateRaw
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped _root_.Manifold

theorem prismRaw_one_component (n : ℕ) [NeZero n] :
    (prismHopfRawPresentation n).components.count = 1 :=
  RawGraphPresentation.ofClosedCircleFibration_components_count
    (spaceForm n).manifold (QuaternionSpaceForm.prismHopfCircleFibration n)

theorem prismRaw_no_pairing (n : ℕ) [NeZero n] :
    (prismHopfRawPresentation n).pairing.count = 0 :=
  RawGraphPresentation.ofClosedCircleFibration_pairing_count
    (spaceForm n).manifold (QuaternionSpaceForm.prismHopfCircleFibration n)

theorem prismProjectedHopf_proper_submersion (n : ℕ) [NeZero n]
    (x : (spaceForm n).Orbit) :
    IsProperMap (QuaternionSpaceForm.prismProjectedHopf n) ∧
      Function.Surjective (mfderiv (𝓡 3) (𝓡 2) (QuaternionSpaceForm.prismProjectedHopf n) x) :=
  ⟨QuaternionSpaceForm.prismProjectedHopf_isProper n, QuaternionSpaceForm.prismProjectedHopf_mfderiv_surjective n x⟩

theorem prismRaw_identity_conjugate (n : ℕ) [NeZero n] :
    Nonempty (RawGraphPresentation (NoCuts.carrier
      (conjSphericalSpaceFormGroup (spaceForm n)
        (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))).manifold.ulift.{0, u})) :=
  nonempty_rawGraphPresentation_conjugatePrism n _

end DifferentialGeometry.Geometry.QuaternionPrismHopfPresentation
