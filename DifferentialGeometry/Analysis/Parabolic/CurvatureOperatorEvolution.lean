module

public import DifferentialGeometry.Analysis.Calculus.InjectiveDerivative
public import DifferentialGeometry.Geometry.Connection.Laplacian.SelfAdjointRestriction
public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.ExteriorPower
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ExteriorSmooth
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionAlgebra

@[expose] public section

section

set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem hasDerivWithinAt_selfAdjoint_of_subtype
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [ContMDiffCovariantDerivative cov ∞] (hcov : cov.IsMetricCompatible) :
    let S := selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    ∀ (A : ℝ → ∀ y, S.fiber y) (t : ℝ),
      ContMDiff I (I.prod 𝓘(ℝ, Fin S.rank → ℝ)) ∞
        (fun y => TotalSpace.mk' (Fin S.rank → ℝ) y (A t y)) →
      ∀ (x : M) (Q : S.fiber x) (J : Set ℝ),
      HasDerivWithinAt (fun s => (A s x : V x →L[ℝ] V x))
        (rawBundleEndomorphismConnLap g cov (fun y => (A t y : V y →L[ℝ] V y)) x +
          (Q : V x →L[ℝ] V x)) J t →
      HasDerivWithinAt (fun s => A s x)
        (rawBundleConnLap g (cov.selfAdjoint hcov) (A t) x + Q) J t := by
  dsimp only
  let S := selfAdjointSubbundle (I := I) (F := F) (V := V) (n := ∞)
  let := S.totalSpaceTopology
  let := S.fiberBundle
  intro A t hA x Q J hd
  let : FiniteDimensional ℝ (V x) := VectorBundle.finiteDimensional ℝ F V x
  let At : Cₛ^∞⟮I; Fin S.rank → ℝ, fun y => S.fiber y⟯ := ⟨A t, hA⟩
  have hlap := rawBundleConnLap_selfAdjoint_subtypeVal g cov hcov At x
  apply (S.fiber x).subtypeL.hasDerivWithinAt_of_injective Subtype.val_injective
  convert hd using 1 <;> try rfl
  rw [map_add]
  exact congrArg (fun R : V x →L[ℝ] V x => R + (Q : V x →L[ℝ] V x)) hlap

end CovariantDerivative

end
end

section

set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Bundle Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem IsMetricCompatible.hasDerivWithinAt_exteriorPower_selfAdjoint
    {cov : CovariantDerivative I F V}
    [ContMDiffCovariantDerivative cov ∞] (hc : cov.IsMetricCompatible)
    (g : SmoothRiemannianMetric I M) (k : ℕ) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V k
    letI := Bundle.ExteriorPower.fiberBundle F V k
    letI := (Bundle.ExteriorPower.vectorPrebundle F V k).toVectorBundle
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V k
    let S := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^k F)
      (V := fun y => ⋀[ℝ]^k (V y)) (n := ∞)
    letI := S.totalSpaceTopology
    letI := S.fiberBundle
    ∀ (A : ℝ → ∀ y, S.fiber y) (t : ℝ),
      ContMDiff I (I.prod 𝓘(ℝ, Fin S.rank → ℝ)) ∞
        (fun y => TotalSpace.mk' (Fin S.rank → ℝ) y (A t y)) →
      ∀ (x : M) (Q : S.fiber x) (J : Set ℝ),
      HasDerivWithinAt (fun s => (A s x : (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x)))
        (rawBundleEndomorphismConnLap g (cov.exteriorPower k)
          (fun y => (A t y : (⋀[ℝ]^k (V y)) →L[ℝ] ⋀[ℝ]^k (V y))) x +
          (Q : (⋀[ℝ]^k (V x)) →L[ℝ] ⋀[ℝ]^k (V x))) J t →
      HasDerivWithinAt (fun s => A s x)
        (rawBundleConnLap (F := Fin S.rank → ℝ) (V := fun y => S.fiber y) g
          ((cov.exteriorPower k).selfAdjoint (F := ⋀[ℝ]^k F)
            (V := fun y => ⋀[ℝ]^k (V y)) (hc.exteriorPower k)) (A t) x + Q) J t := by
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V k
  let := Bundle.ExteriorPower.fiberBundle F V k
  let := (Bundle.ExteriorPower.vectorPrebundle F V k).toVectorBundle
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V k
  let := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V k
  let : ContMDiffCovariantDerivative (cov.exteriorPower k) ∞ := cov.exteriorPower_contMDiff k
  exact hasDerivWithinAt_selfAdjoint_of_subtype
    (F := ⋀[ℝ]^k F) (V := fun y => ⋀[ℝ]^k (V y)) g (cov.exteriorPower k)
    (hc.exteriorPower k)

end CovariantDerivative

end
end

set_option autoImplicit false

noncomputable section

open Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped Bundle Manifold ContDiff

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem IsMetricCompatible.hasDerivWithinAt_traceNormalizedCurvatureSelfAdjoint
    {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
    (hc : cov.IsMetricCompatible) (g : SmoothRiemannianMetric I M)
    (T : ℝ → ∀ y, Bundle.continuousMultilinearMap ℝ 4 F V y)
    (hT : ∀ s y, IsAlgCurvForm (fun a b c d => T s y ![a, b, c, d]))
    (t : ℝ)
    (hTsmooth : ContMDiff I (I.prod 𝓘(ℝ, ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ)) ∞
      (fun y => TotalSpace.mk' (ContinuousMultilinearMap ℝ (fun _ : Fin 4 => F) ℝ) y (T t y)))
    (x : M) (J : Set ℝ) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    letI := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
    let P := selfAdjointSubbundle (I := I) (F := ⋀[ℝ]^2 F)
      (V := fun y => ⋀[ℝ]^2 (V y)) (n := ∞)
    letI := P.totalSpaceTopology
    letI := P.fiberBundle
    let A := fun s y => exteriorPower.traceNormalizedCurvatureEndomorphism (T s y) (hT s y)
    let R : ℝ → ∀ y, P.fiber y := fun s y =>
      exteriorPower.traceNormalizedCurvatureSelfAdjoint (T s y) (hT s y)
    let Q : P.fiber x := curvatureOperatorReactionSelfAdjoint3 (R t x)
    HasDerivWithinAt (fun s => A s x)
      (rawBundleEndomorphismConnLap g (cov.exteriorPower 2) (A t) x +
        (curvatureOperatorReactionEndomorphism3 (A t x).toLinearMap).toContinuousLinearMap) J t →
    HasDerivWithinAt (fun s => R s x)
      (rawBundleConnLap (F := Fin P.rank → ℝ) (V := fun y => P.fiber y) g
        ((cov.exteriorPower 2).selfAdjoint (F := ⋀[ℝ]^2 F)
          (V := fun y => ⋀[ℝ]^2 (V y)) (hc.exteriorPower 2)) (R t) x + Q) J t := by
  intros P A R Q h
  let : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let := Bundle.ExteriorPower.fiberBundle F V 2
  let := (Bundle.ExteriorPower.vectorPrebundle F V 2).toVectorBundle
  let := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let := P.totalSpaceTopology
  let := P.fiberBundle
  let S := Bundle.ExteriorPower.traceNormalizedCurvatureSelfAdjointSection F V
    (T t) (hT t) hTsmooth
  exact hc.hasDerivWithinAt_exteriorPower_selfAdjoint (F := F) (V := V)
    g 2 R t S.contMDiff x Q J h

end CovariantDerivative
