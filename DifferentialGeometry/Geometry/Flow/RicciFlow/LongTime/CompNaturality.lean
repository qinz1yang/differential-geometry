module

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
public import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCross
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Geometry.Hyperbolic.CuspCurvatureFields
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.CheegerGromovCompactness
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

abbrev partialImage (Φ : PartialDiffeomorph I J M N (∞ : WithTop ℕ∞)) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) : Opens N :=
  ⟨(Φ : M → N) '' (U : Set M), DifferentialGeometry.image_opens_isOpen Φ hU⟩

def localPullbackMetric (Φ : PartialDiffeomorph I J M N (∞ : WithTop ℕ∞)) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) (W : Opens N) (hW : (Φ : M → N) '' (U : Set M) ⊆ W)
    (g : SmoothRiemannianMetric J W) : SmoothRiemannianMetric I U :=
  Diffeomorph.pullbackMetricCross
    (g.restrictOpenOfSubset (I := J) (V := partialImage Φ U hU) hW)
    (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU)

omit [CompleteSpace E] [SigmaCompactSpace M] [CompleteSpace F] [SigmaCompactSpace N] in
theorem localPullbackMetric_inner
    (Φ : PartialDiffeomorph I J M N (∞ : WithTop ℕ∞)) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) (W : Opens N) (hW : (Φ : M → N) '' (U : Set M) ⊆ W)
    (g : SmoothRiemannianMetric J W) (x : U) (v w : TangentSpace I x) :
    (localPullbackMetric Φ U hU W hW g).inner x v w =
      g.inner ⟨Φ x, hW ⟨x, x.2, rfl⟩⟩
        (mfderiv I J (Φ : M → N) (x : M) v) (mfderiv I J (Φ : M → N) (x : M) w) := by
  have hd (a : TangentSpace I x) :
      mfderiv I J (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU) x a =
        mfderiv I J (Φ : M → N) (x : M) a :=
    DifferentialGeometry.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hU x a
  have hpull := Diffeomorph.pullbackMetricCross_inner
    (g.restrictOpenOfSubset (I := J) (V := partialImage Φ U hU) hW)
    (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU) x v w
  have hrestrict := SmoothRiemannianMetric.restrictSubset_inner g hW
    (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU x)
    (mfderiv I J (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU) x v)
    (mfderiv I J (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU) x w)
  exact (hpull.trans hrestrict).trans (congrArg₂
    (fun V Z : F => g.inner ⟨Φ x, hW ⟨x, x.2, rfl⟩⟩ V Z) (hd v) (hd w))

theorem metricDerivNorm_localPullback
    (Φ : PartialDiffeomorph I J M N (∞ : WithTop ℕ∞)) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) (W : Opens N) (hW : (Φ : M → N) '' (U : Set M) ⊆ W)
    (gk gInf gRef : SmoothRiemannianMetric J W) (a : ℕ) (x : U) :
    metricDerivNorm (I := I) a (localPullbackMetric Φ U hU W hW gk)
        (localPullbackMetric Φ U hU W hW gInf)
        (localPullbackMetric Φ U hU W hW gRef) x =
      metricDerivNorm (I := J) a gk gInf gRef ⟨Φ x, hW ⟨x, x.2, rfl⟩⟩ := by
  let V := partialImage Φ U hU
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let _ : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen J W.isOpen)
  let _ : IsManifold I 1 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I 2 U := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold I ((∞ : WithTop ℕ∞) + 1) U := by
    simpa using (inferInstance : IsManifold I ∞ U)
  let _ : IsManifold J 1 V := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J 2 V := IsManifold.of_le (n := ∞) (by decide)
  let _ : IsManifold J ((∞ : WithTop ℕ∞) + 1) V := by
    simpa using (inferInstance : IsManifold J ∞ V)
  change metricDerivNorm (I := I) a
      (Diffeomorph.pullbackMetricCross (gk.restrictOpenOfSubset (I := J) hW)
        (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU))
      (Diffeomorph.pullbackMetricCross (gInf.restrictOpenOfSubset (I := J) hW)
        (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU))
      (Diffeomorph.pullbackMetricCross (gRef.restrictOpenOfSubset (I := J) hW)
        (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU)) x = _
  rw [metricDerivNorm_pullbackCross]
  exact metricDerivNorm_flat (I := J) (U := W) (V := V) hW
    gk gInf gRef a (DifferentialGeometry.PartialDiffeomorph.toOpensDiffeo Φ hU x)

end Local

end DifferentialGeometry.RicciFlow.LongTime
