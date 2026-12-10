module

public import Mathlib.Analysis.Normed.Module.Connected
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff
public import DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry.Rigidity
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.Extension
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.Normed.Module.RCLike.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.GDelta

public section


noncomputable section

open Bundle Manifold Metric Module Set
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private theorem sphereDiffeo_one :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (E := E) (n := n) (1 : E ≃ₗᵢ[ℝ] E) =
      Diffeomorph.refl (𝓡 n) (sphere (0 : E) 1) ∞ := by
  apply Diffeomorph.ext
  intro x
  apply Subtype.ext
  rfl

private theorem sphereDiffeo_mul (e f : E ≃ₗᵢ[ℝ] E) :
    DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (e * f) =
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) f).trans (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e) := by
  apply Diffeomorph.ext
  intro x
  apply Subtype.ext
  rfl

theorem exists_linearIsometryEquiv_of_localPullMetric_roundMetric_eq
    (hn : 0 < n)
    {f : sphere (0 : E) 1 → sphere (0 : E) 1}
    (hf : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f)
    (hmetric : localPullMetric (roundMetric (E := E) (n := n)) f hf = roundMetric) :
    ∃ e : E ≃ₗᵢ[ℝ] E,
      (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e : sphere (0 : E) 1 → sphere (0 : E) 1) = f := by
  classical
  have hfr : 1 < finrank ℝ E := by
    rw [show finrank ℝ E = n + 1 from Fact.out]
    exact Nat.succ_lt_succ hn
  let : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_trans Nat.zero_lt_one hfr)
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  let : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace
      (isPreconnected_sphere
        (Module.one_lt_rank_of_one_lt_finrank hfr) (0 : E) 1)
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (E := E).2 zero_le_one
  let p : sphere (0 : E) 1 := ⟨x, hx⟩
  have hpres (x : sphere (0 : E) 1) (v w : TangentSpace (𝓡 n) x) :
      (roundMetric (E := E) (n := n)).inner x v w =
        (roundMetric (E := E) (n := n)).inner (f x)
          (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x w) := by
    have h := congrArg (fun g : SmoothRiemannianMetric (𝓡 n) (sphere (0 : E) 1) =>
      g.inner x v w) hmetric
    rw [localPullMetric_inner] at h
    exact h.symm
  let L : TangentSpace (𝓡 n) p ≃L[ℝ] TangentSpace (𝓡 n) (f p) :=
    hf.mfderivToContinuousLinearEquiv (by decide) p
  have hL : ∀ v w,
      (roundMetric (E := E) (n := n)).inner (f p) (L v) (L w) =
        (roundMetric (E := E) (n := n)).inner p v w := by
    intro v w
    exact (hpres p v w).symm
  obtain ⟨e, hep, hde⟩ := ambient_iso_of_tan (E := E) (n := n) p (f p) L hL
  refine ⟨e, ?_⟩
  apply Geodesic.Naturality.LocalIsometry.localIso_rigid
    (roundMetric (E := E) (n := n)) (roundMetric (E := E) (n := n))
    (DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e).isLocalDiffeomorph hf
    (fun x v w => (roundInner_sphereDiffeo e x v w).symm) hpres p
  · apply Subtype.ext
    simpa only [DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_coe] using hep
  · ext v
    with_unfolding_all exact hde v

theorem orth_rep_of_iso
    {Γ : Type*} [Monoid Γ]
    (φ : Γ → sphere (0 : E) 1 ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : E) 1)
    (hn : 0 < n)
    (hone : ∀ x, φ 1 x = x)
    (hmul : ∀ γ δ x, φ (γ * δ) x = φ γ (φ δ x))
    (hiso : ∀ γ x (v w : TangentSpace (𝓡 n) x),
      (roundMetric (E := E) (n := n)).inner x v w =
        (roundMetric (E := E) (n := n)).inner (φ γ x)
          (mfderiv (𝓡 n) (𝓡 n) (φ γ) x v)
          (mfderiv (𝓡 n) (𝓡 n) (φ γ) x w)) :
    ∃ ρ : Γ →* (E ≃ₗᵢ[ℝ] E),
      ∀ γ, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) (ρ γ) = φ γ := by
  classical
  have hex (γ : Γ) :
      ∃ e : E ≃ₗᵢ[ℝ] E, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := n) e = φ γ := by
    obtain ⟨e, he⟩ := exists_linearIsometryEquiv_of_localPullMetric_roundMetric_eq
      hn (φ γ).isLocalDiffeomorph (by
        apply SmoothRiemannianMetric.ext_inner
        intro x v w
        rw [localPullMetric_inner]
        exact (hiso γ x v w).symm)
    exact ⟨e, Diffeomorph.ext fun x => congrFun he x⟩
  choose e he using hex
  let ρ : Γ →* (E ≃ₗᵢ[ℝ] E) :=
    { toFun := e
      map_one' := by
        apply DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_inj (E := E) (n := n)
        rw [he]
        apply Diffeomorph.ext
        intro x
        rw [hone]
        exact DFunLike.congr_fun sphereDiffeo_one x
      map_mul' γ δ := by
        apply DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo_inj (E := E) (n := n)
        rw [sphereDiffeo_mul, he, he, he]
        apply Diffeomorph.ext
        exact hmul γ δ }
  exact ⟨ρ, he⟩

end Geometry
end DifferentialGeometry
