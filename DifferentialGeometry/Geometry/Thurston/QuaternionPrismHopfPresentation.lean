module

public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismConjugateRaw
public import DifferentialGeometry.Geometry.Thurston.QuaternionPrismRawRecognition
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Instances.Quotient
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.QuaternionPrism
open DifferentialGeometry.Geometry.QuaternionPrismCircleBundleRaw
open DifferentialGeometry.Geometry.QuaternionPrismRawRecognition
open DifferentialGeometry.Geometry.QuaternionPrismConjugateRaw
open DifferentialGeometry.Geometry.QuaternionPrismSpaceFormFaithful
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Geometry.QuaternionPrismHopfPresentation

theorem order_eight_raw :
    Nat.card (spaceForm 2).group = 8 ∧
      (∃ a b : (spaceForm 2).group, a * b ≠ b * a) ∧
      Nonempty (RawGraphPresentation (NoCuts.carrier
        ((spaceForm 2).manifold.ulift.{0, u}))) :=
  noncyclic_prismRaw 2 le_rfl

theorem order_twelve_raw :
    Nat.card (spaceForm 3).group = 12 ∧
      (∃ a b : (spaceForm 3).group, a * b ≠ b * a) ∧
      Nonempty (RawGraphPresentation (NoCuts.carrier
        ((spaceForm 3).manifold.ulift.{0, u}))) :=
  noncyclic_prismRaw 3 (by decide)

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
