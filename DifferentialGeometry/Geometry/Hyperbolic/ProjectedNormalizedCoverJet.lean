/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Geometry.Exponential.HyperbolicComparisonFirstJet
public import DifferentialGeometry.Geometry.Hyperbolic.UniversalCover
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Separation.CompletelyRegular
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

public section

set_option autoImplicit false

open scoped Manifold ContDiff Bundle

namespace DifferentialGeometry.Geometry.Hyperbolic

open DifferentialGeometry.Topology.Covering (UniversalCover SemilocallySimplyConnectedSpace
  manifold_semilocallySimplyConnectedSpace)

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₃ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem isLocalDiffeomorph_proj_normalizedUniversalCoverIsometryEquiv
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (κ : ℝ) (hκ : κ < 0) (x₀ : M)
    (hsec : ∀ (x : M) (X Y : TangentSpace I x),
      Curvature.metricRm04StandardAt g x X Y Y X =
        κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    letI -zeta : Inhabited M := ⟨x₀⟩
    letI -zeta : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    letI -zeta : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
    letI -zeta : SemilocallySimplyConnectedSpace M :=
      manifold_semilocallySimplyConnectedSpace (I := I)
    letI -zeta : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    letI -zeta : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let gN := scaleMetric (-κ) (neg_pos.mpr hκ) g
    let ĝ := UniversalCover.liftedMetric (I := I) gN
    let hĝ : RiemannianMetricComplete ĝ :=
      UniversalCover.liftedMetric_complete gN (hg.scaleMetric _ _)
    letI -zeta : IsManifold I 1 (UniversalCover M) :=
      IsManifold.of_le (I := I) (M := UniversalCover M) (n := ∞) (by decide)
    letI -zeta : TopologicalSpace.MetrizableSpace (UniversalCover M) :=
      Manifold.metrizableSpace I (UniversalCover M)
    letI -zeta : T3Space (UniversalCover M) := inferInstance
    letI -zeta : Bundle.RiemannianBundle (TangentSpace I : UniversalCover M → Type _) :=
      ⟨ĝ.toRiemannianMetric⟩
    letI -zeta : IsContinuousRiemannianBundle E₃ (TangentSpace I : UniversalCover M → Type _) :=
      ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI -zeta : EMetricSpace (UniversalCover M) :=
      EMetricSpace.ofRiemannianMetric I (UniversalCover M)
    letI -zeta : PseudoEMetricSpace (UniversalCover M) :=
      (EMetricSpace.ofRiemannianMetric I (UniversalCover M)).toPseudoEMetricSpace
    letI -zeta : CompleteSpace (UniversalCover M) := hĝ.complete
    ∀ (i : E₃ ≃ₗᵢ[ℝ] TangentSpace I (UniversalCover.basePoint (X := M))),
      IsLocalDiffeomorph 𝓘(ℝ, E₃) I ∞ (fun z => UniversalCover.proj
        (normalizedUniversalCoverIsometryEquiv g hg κ hκ x₀ hsec i z)) := by
  intro _ _ _ _ _ _ _ ĝ hĝ _ _ _ _ _ _ _ _ i
  let _ : NeZero (Module.finrank ℝ E₃) := ⟨by simp⟩
  let e := normalizedUniversalCoverIsometryEquiv g hg κ hκ x₀ hsec i
  have he : IsLocalDiffeomorph 𝓘(ℝ, E₃) I ∞ (e : Hyperboloid E₃ → UniversalCover M) :=
    DifferentialGeometry.Geometry.Exponential.isLocalDiffeomorph_hyperbolicComparison ĝ hĝ
      UniversalCover.basePoint (normalized_lifted_riemannOp g κ hκ hsec) i
  intro x
  exact (he x).comp I M (UniversalCover.proj_localDiffeo (I := I) (e x))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem proj_normalizedUniversalCoverIsometryEquiv_inner
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (κ : ℝ) (hκ : κ < 0) (x₀ : M)
    (hsec : ∀ (x : M) (X Y : TangentSpace I x),
      Curvature.metricRm04StandardAt g x X Y Y X =
        κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    letI -zeta : Inhabited M := ⟨x₀⟩
    letI -zeta : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    letI -zeta : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
    letI -zeta : SemilocallySimplyConnectedSpace M :=
      manifold_semilocallySimplyConnectedSpace (I := I)
    letI -zeta : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    letI -zeta : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let gN := scaleMetric (-κ) (neg_pos.mpr hκ) g
    let ĝ := UniversalCover.liftedMetric (I := I) gN
    let hĝ : RiemannianMetricComplete ĝ :=
      UniversalCover.liftedMetric_complete gN (hg.scaleMetric _ _)
    letI -zeta : IsManifold I 1 (UniversalCover M) :=
      IsManifold.of_le (I := I) (M := UniversalCover M) (n := ∞) (by decide)
    letI -zeta : TopologicalSpace.MetrizableSpace (UniversalCover M) :=
      Manifold.metrizableSpace I (UniversalCover M)
    letI -zeta : T3Space (UniversalCover M) := inferInstance
    letI -zeta : Bundle.RiemannianBundle (TangentSpace I : UniversalCover M → Type _) :=
      ⟨ĝ.toRiemannianMetric⟩
    letI -zeta : IsContinuousRiemannianBundle E₃ (TangentSpace I : UniversalCover M → Type _) :=
      ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI -zeta : EMetricSpace (UniversalCover M) :=
      EMetricSpace.ofRiemannianMetric I (UniversalCover M)
    letI -zeta : PseudoEMetricSpace (UniversalCover M) :=
      (EMetricSpace.ofRiemannianMetric I (UniversalCover M)).toPseudoEMetricSpace
    letI -zeta : CompleteSpace (UniversalCover M) := hĝ.complete
    ∀ (i : E₃ ≃ₗᵢ[ℝ] TangentSpace I (UniversalCover.basePoint (X := M)))
      (y : Hyperboloid E₃) (v w : TangentSpace 𝓘(ℝ, E₃) y),
      Hyperboloid.riemannianMetric.inner y v w =
        (scaleMetric (-κ) (neg_pos.mpr hκ) g).inner
          (UniversalCover.proj (normalizedUniversalCoverIsometryEquiv g hg κ hκ x₀ hsec i y))
          (mfderiv 𝓘(ℝ, E₃) I (fun z => UniversalCover.proj
            (normalizedUniversalCoverIsometryEquiv g hg κ hκ x₀ hsec i z)) y v)
          (mfderiv 𝓘(ℝ, E₃) I (fun z => UniversalCover.proj
            (normalizedUniversalCoverIsometryEquiv g hg κ hκ x₀ hsec i z)) y w) := by
  intro _ _ _ _ _ _ gN ĝ hĝ _ _ _ _ _ _ _ _ i y v w
  let _ : NeZero (Module.finrank ℝ E₃) := ⟨by simp⟩
  let F : Hyperboloid E₃ → UniversalCover M :=
    normalizedUniversalCoverIsometryEquiv g hg κ hκ x₀ hsec i
  let C : Hyperboloid E₃ → UniversalCover M :=
    DifferentialGeometry.Geometry.Exponential.hyperbolicComparison ĝ hĝ UniversalCover.basePoint i
  have hFC : F = C := rfl
  have hC : MDifferentiableAt 𝓘(ℝ, E₃) I C y :=
    (DifferentialGeometry.Geometry.Exponential.contMDiff_hyperbolicComparison ĝ hĝ
      UniversalCover.basePoint i).mdifferentiableAt (by simp)
  have hD : mfderiv 𝓘(ℝ, E₃) I (fun z => UniversalCover.proj (C z)) y =
      mfderiv 𝓘(ℝ, E₃) I C y :=
    ((DifferentialGeometry.Topology.Covering.UniversalCover.proj_hasMFDerivAt_id (I := I) (M := M) (C y)).comp y
      hC.hasMFDerivAt).mfderiv
  let K : (Hyperboloid E₃ → UniversalCover M) → ℝ := fun f =>
    gN.inner (UniversalCover.proj (f y))
      (mfderiv 𝓘(ℝ, E₃) I (fun z => UniversalCover.proj (f z)) y v)
      (mfderiv 𝓘(ℝ, E₃) I (fun z => UniversalCover.proj (f z)) y w)
  have hCK : K C = Hyperboloid.riemannianMetric.inner y v w :=
    (congrArg (fun L : E₃ →L[ℝ] E₃ =>
      gN.inner (UniversalCover.proj (C y)) (L v) (L w)) hD).trans
      (DifferentialGeometry.Geometry.Exponential.hyperbolicComparison_inner ĝ hĝ
        UniversalCover.basePoint (normalized_lifted_riemannOp g κ hκ hsec) i y v w)
  exact ((congrArg K hFC).trans hCK).symm

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem mfderiv_proj_normalizedUniversalCoverIsometryEquiv_origin
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g) (κ : ℝ) (hκ : κ < 0) (x₀ : M)
    (hsec : ∀ (x : M) (X Y : TangentSpace I x),
      Curvature.metricRm04StandardAt g x X Y Y X =
        κ * (g.inner x X X * g.inner x Y Y - g.inner x X Y * g.inner x X Y)) :
    letI -zeta : Inhabited M := ⟨x₀⟩
    letI -zeta : LocallyPathConnectedSpace H :=
      I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
    letI -zeta : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
    letI -zeta : SemilocallySimplyConnectedSpace M :=
      manifold_semilocallySimplyConnectedSpace (I := I)
    letI -zeta : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
    letI -zeta : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
    let gN := scaleMetric (-κ) (neg_pos.mpr hκ) g
    let ĝ := UniversalCover.liftedMetric (I := I) gN
    let hĝ : RiemannianMetricComplete ĝ :=
      UniversalCover.liftedMetric_complete gN (hg.scaleMetric _ _)
    letI -zeta : IsManifold I 1 (UniversalCover M) :=
      IsManifold.of_le (I := I) (M := UniversalCover M) (n := ∞) (by decide)
    letI -zeta : TopologicalSpace.MetrizableSpace (UniversalCover M) :=
      Manifold.metrizableSpace I (UniversalCover M)
    letI -zeta : T3Space (UniversalCover M) := inferInstance
    letI -zeta : Bundle.RiemannianBundle (TangentSpace I : UniversalCover M → Type _) :=
      ⟨ĝ.toRiemannianMetric⟩
    letI -zeta : IsContinuousRiemannianBundle E₃ (TangentSpace I : UniversalCover M → Type _) :=
      ⟨⟨ĝ.inner, ĝ.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI -zeta : EMetricSpace (UniversalCover M) :=
      EMetricSpace.ofRiemannianMetric I (UniversalCover M)
    letI -zeta : PseudoEMetricSpace (UniversalCover M) :=
      (EMetricSpace.ofRiemannianMetric I (UniversalCover M)).toPseudoEMetricSpace
    letI -zeta : CompleteSpace (UniversalCover M) := hĝ.complete
    ∀ (i : E₃ ≃ₗᵢ[ℝ] TangentSpace I (UniversalCover.basePoint (X := M))) (v : E₃),
      mfderiv 𝓘(ℝ, E₃) I (fun z => UniversalCover.proj
        (normalizedUniversalCoverIsometryEquiv g hg κ hκ x₀ hsec i z)) Hyperboloid.origin v =
          i v := by
  intro _ _ _ _ _ _ _ ĝ hĝ _ _ _ _ _ _ _ _ i v
  let _ : NeZero (Module.finrank ℝ E₃) := ⟨by simp⟩
  let e := normalizedUniversalCoverIsometryEquiv g hg κ hκ x₀ hsec i
  have hed : MDifferentiableAt 𝓘(ℝ, E₃) I (e : Hyperboloid E₃ → UniversalCover M)
      Hyperboloid.origin :=
    (DifferentialGeometry.Geometry.Exponential.contMDiff_hyperbolicComparison ĝ hĝ
      UniversalCover.basePoint i).mdifferentiableAt (by simp)
  have hpd := DifferentialGeometry.Topology.Covering.UniversalCover.proj_hasMFDerivAt_id (I := I) (M := M) (e Hyperboloid.origin)
  have hd : mfderiv 𝓘(ℝ, E₃) I (fun z => UniversalCover.proj (e z)) Hyperboloid.origin v =
      mfderiv 𝓘(ℝ, E₃) I (e : Hyperboloid E₃ → UniversalCover M) Hyperboloid.origin v := by
    have hc := (hpd.comp Hyperboloid.origin hed.hasMFDerivAt).mfderiv
    exact congrArg (fun L : E₃ →L[ℝ] E₃ => L v) hc
  have hfin :
      mfderiv 𝓘(ℝ, E₃) I (fun z => UniversalCover.proj (e z)) Hyperboloid.origin v = i v :=
    hd.trans (DifferentialGeometry.Geometry.Exponential.hyperbolicComparison_mfderiv_origin ĝ hĝ
      UniversalCover.basePoint i v)
  exact hfin

end DifferentialGeometry.Geometry.Hyperbolic
