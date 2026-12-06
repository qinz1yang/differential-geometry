module

public import Mathlib.Geometry.Manifold.Instances.Real
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph
public import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature
abbrev SectionE3 := EuclideanSpace ℝ (Fin 3)
variable {S T : Type*} [TopologicalSpace S] [ChartedSpace SectionE3 S] [IsManifold (𝓡 3) ∞ S] [T2Space S]
  [TopologicalSpace T] [ChartedSpace SectionE3 T] [IsManifold (𝓡 3) ∞ T] [T2Space T]
  [SigmaCompactSpace S]

theorem riemann_of_injective_local_isometry
    (g : SmoothRiemannianMetric (𝓡 3) S) (h : SmoothRiemannianMetric (𝓡 3) T)
    (f : S → T) (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : S) (v w : TangentSpace (𝓡 3) x),
      g.inner x v w = h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (x : S) (v w z u : TangentSpace (𝓡 3) x) :
    metricRm04StandardAt g x v w z u = metricRm04StandardAt h (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w)
      (mfderiv (𝓡 3) (𝓡 3) f x z) (mfderiv (𝓡 3) (𝓡 3) f x u) := by
  let D := diffeomorphOntoImage f hf hinj
  have hrange : range D = univ := D.surjective.range_eq
  let : SigmaCompactSpace hf.image := isSigmaCompact_univ_iff.mp
    (hrange ▸ isSigmaCompact_range D.continuous)
  let R : SmoothRiemannianMetric (𝓡 3) hf.image := h.restrictOpen hf.image
  have hpoint : (Subtype.val : hf.image → T) ∘ D = f :=
    funext (diffeomorphOntoImage_apply f hf hinj)
  have hd (y : S) : mfderiv (𝓡 3) (𝓡 3) D y = mfderiv (𝓡 3) (𝓡 3) f y := by
    have hc := mfderiv_comp y
      ((contMDiff_subtype_val (I := 𝓡 3) (U := hf.image) (n := ∞)).mdifferentiable (by simp) (D y))
      (D.contMDiff.mdifferentiable (by simp) y)
    rw [mfderiv_subtype_val] at hc
    exact hc.symm.trans (mfderiv_congr hpoint)
  have hmet : ∀ y : (⊤ : TopologicalSpace.Opens S),
      ∀ a b : TangentSpace (𝓡 3) (y : S),
        g.inner (y : S) a b = R.inner (D y)
          (mfderiv (𝓡 3) (𝓡 3) D (y : S) a)
          (mfderiv (𝓡 3) (𝓡 3) D (y : S) b) := by
    intro y a b
    rw [SmoothRiemannianMetric.restrictOpen_inner, hd (y : S)]
    exact hmetric (y : S) a b
  have hmain := metricRm04StandardAt_eq_of_partialDiffeomorph_restriction
    (I := 𝓡 3) (J := 𝓡 3) D.toPartialDiffeomorph ⊤ (subset_univ _) g R hmet
      ⟨x, Set.mem_univ x⟩ v w z u
  have hr := metricRm04StandardAt_restrictOpen h hf.image (D x)
    (mfderiv (𝓡 3) (𝓡 3) D x v) (mfderiv (𝓡 3) (𝓡 3) D x w)
    (mfderiv (𝓡 3) (𝓡 3) D x z) (mfderiv (𝓡 3) (𝓡 3) D x u)
  simp only [mfderiv_subtype_val_apply] at hr
  have ht := hmain.trans hr
  have hDx : (D x : T) = f x := diffeomorphOntoImage_apply f hf hinj x
  dsimp only [TangentSpace] at hd
  erw [hd, hDx] at ht
  exact ht

theorem sectional_of_injective_local_isometry
    (g : SmoothRiemannianMetric (𝓡 3) S) (h : SmoothRiemannianMetric (𝓡 3) T)
    (f : S → T) (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : S) (v w : TangentSpace (𝓡 3) x),
      g.inner x v w = h.inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w))
    (x : S) (v w : TangentSpace (𝓡 3) x) :
    sectionalCurvature g x v w = sectionalCurvature h (f x)
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) := by
  rw [sectionalCurvature_eq_metricRm04StandardAt_div, sectionalCurvature_eq_metricRm04StandardAt_div,
    riemann_of_injective_local_isometry g h f hf hinj hmetric x v w w v,
    hmetric x v v, hmetric x w w, hmetric x v w]
end DifferentialGeometry.Geometry.Curvature
