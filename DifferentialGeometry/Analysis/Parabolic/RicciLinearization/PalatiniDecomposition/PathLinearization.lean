module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.EuclideanDomain.Basic
import all Mathlib.Algebra.EuclideanDomain.Field
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.Finsupp.SMulWithZero
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Geometry.Manifold.VectorBundle.Hom
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

open DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E


section NormedLinearizedKoszulCovector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

def ccTensorRetagMetric (g' : SmoothRiemannianMetric I M) {g : SmoothRiemannianMetric I M}
    (S : SmoothCcTensor g 0 2) : SmoothCcTensor g' 0 2 :=
  { toSection := S.toSection
    hasCompactSupport := S.hasCompactSupport }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma ccTensorBilin_ccTensorRetagMetric (g' : SmoothRiemannianMetric I M)
    {g : SmoothRiemannianMetric I M} (S : SmoothCcTensor g 0 2) (b : M)
    (u w : TangentSpace I b) :
    Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g' (ccTensorRetagMetric (I := I) g' S) b u w =
      Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g S b u w := rfl

def linearizedKoszulCovec (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (x : M) (u ζ : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    (((Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g' 3
          (CovariantGradient.covGrad (I := I) (M := M) g' 0 2 S) x).toContinuousLinearMap ![ζ, u, 0] 2).toLinearMap
      + ((Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g' 3
          (CovariantGradient.covGrad (I := I) (M := M) g' 0 2 S) x).toContinuousLinearMap ![u, ζ, 0] 2).toLinearMap
      - ((Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g' 3
          (CovariantGradient.covGrad (I := I) (M := M) g' 0 2 S) x).toContinuousLinearMap ![0, ζ, u] 0).toLinearMap)

private lemma vec3_update_zero {F : Type*} (a b c z : F) :
    Function.update ![a, b, c] 0 z = ![z, b, c] := by
  funext k
  fin_cases k <;> simp [Function.update]

private lemma vec3_update_one {F : Type*} (a b c z : F) :
    Function.update ![a, b, c] 1 z = ![a, z, c] := by
  funext k
  fin_cases k <;> simp [Function.update]

private lemma vec3_update_two {F : Type*} (a b c z : F) :
    Function.update ![a, b, c] 2 z = ![a, b, z] := by
  funext k
  fin_cases k <;> simp [Function.update]

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
lemma linearizedKoszulCovec_apply (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (x : M) (u ζ z : TangentSpace I x) :
    linearizedKoszulCovec (I := I) g' S x u ζ z =
      (1 / 2 : ℝ) *
        (Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g' 3 (CovariantGradient.covGrad (I := I) (M := M) g' 0 2 S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
              tangentSpaceModelContinuousLinearEquiv (I := I) x u,
              tangentSpaceModelContinuousLinearEquiv (I := I) x z]
          + Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g' 3 (CovariantGradient.covGrad (I := I) (M := M) g' 0 2 S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
              tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
              tangentSpaceModelContinuousLinearEquiv (I := I) x z]
          - Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g' 3 (CovariantGradient.covGrad (I := I) (M := M) g' 0 2 S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x z,
              tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
              tangentSpaceModelContinuousLinearEquiv (I := I) x u]) := by
  set G := Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g' 3 (CovariantGradient.covGrad (I := I) (M := M) g' 0 2 S) x with hG
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have h1 : ((G.toContinuousLinearMap ![e ζ, e u, 0] 2).toLinearMap) (e z) =
      G ![e ζ, e u, e z] := by
    change G (Function.update ![e ζ, e u, 0] 2 (e z)) = G ![e ζ, e u, e z]
    rw [vec3_update_two]
  have h2 : ((G.toContinuousLinearMap ![e u, e ζ, 0] 2).toLinearMap) (e z) =
      G ![e u, e ζ, e z] := by
    change G (Function.update ![e u, e ζ, 0] 2 (e z)) = G ![e u, e ζ, e z]
    rw [vec3_update_two]
  have h3 : ((G.toContinuousLinearMap ![0, e ζ, e u] 0).toLinearMap) (e z) =
      G ![e z, e ζ, e u] := by
    change G (Function.update ![0, e ζ, e u] 0 (e z)) = G ![e z, e ζ, e u]
    rw [vec3_update_zero]
  change ((1 / 2 : ℝ) •
      ((G.toContinuousLinearMap ![e ζ, e u, 0] 2).toLinearMap
        + (G.toContinuousLinearMap ![e u, e ζ, 0] 2).toLinearMap
        - (G.toContinuousLinearMap ![0, e ζ, e u] 0).toLinearMap)) (e z) = _
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, h1, h2, h3]
  rw [smul_eq_mul]

end NormedLinearizedKoszulCovector

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma continuous_linearizedKoszulCovec_fst (g' : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g' 0 2) (x : M) (ζ z : TangentSpace I x) :
    Continuous (fun u : TangentSpace I x =>
      linearizedKoszulCovec (I := I) g' S x u ζ z) := by
  set G := Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) g' 3 (CovariantGradient.covGrad (I := I) (M := M) g' 0 2 S) x with hG
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have heq : (fun u : TangentSpace I x => linearizedKoszulCovec (I := I) g' S x u ζ z) =
      fun u : TangentSpace I x => (1 / 2 : ℝ) *
        ((G.toContinuousLinearMap ![e ζ, e ζ, e z] 1) (e u)
          + (G.toContinuousLinearMap ![e ζ, e ζ, e z] 0) (e u)
          - (G.toContinuousLinearMap ![e z, e ζ, e ζ] 2) (e u)) := by
    funext u
    rw [linearizedKoszulCovec_apply]
    have e1 : (G.toContinuousLinearMap ![e ζ, e ζ, e z] 1) (e u) = G ![e ζ, e u, e z] := by
      change G (Function.update ![e ζ, e ζ, e z] 1 (e u)) = _
      rw [vec3_update_one]
    have e2 : (G.toContinuousLinearMap ![e ζ, e ζ, e z] 0) (e u) = G ![e u, e ζ, e z] := by
      change G (Function.update ![e ζ, e ζ, e z] 0 (e u)) = _
      rw [vec3_update_zero]
    have e3 : (G.toContinuousLinearMap ![e z, e ζ, e ζ] 2) (e u) = G ![e z, e ζ, e u] := by
      change G (Function.update ![e z, e ζ, e ζ] 2 (e u)) = _
      rw [vec3_update_two]
    rw [← e1, ← e2, ← e3]
  rw [heq]
  exact continuous_const.mul
    ((((G.toContinuousLinearMap ![e ζ, e ζ, e z] 1).continuous.comp e.continuous).add
      ((G.toContinuousLinearMap ![e ζ, e ζ, e z] 0).continuous.comp e.continuous)).sub
      ((G.toContinuousLinearMap ![e z, e ζ, e ζ] 2).continuous.comp e.continuous))

def linearizedConnSharp (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (x : M) (u ζ : TangentSpace I x) : TangentSpace I x :=
  DifferentialGeometry.Geometry.Metric.metricSharp (I := I) g' x
    (linearizedKoszulCovec (I := I) g' S x u ζ)

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
lemma inner_linearizedConnSharp (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (x : M) (u ζ z : TangentSpace I x) :
    g'.inner x (linearizedConnSharp (I := I) g' S x u ζ) z =
      linearizedKoszulCovec (I := I) g' S x u ζ z :=
  DifferentialGeometry.Geometry.Metric.inner_metricSharp (I := I) g' x
    (linearizedKoszulCovec (I := I) g' S x u ζ) z

def covDerivLinearizedConn (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (X Y Z : Π b : M, TangentSpace I b) (x : M) : TangentSpace I x :=
  (leviCivitaConnection (I := I) g').toFun
      (fun b : M => linearizedConnSharp (I := I) g' S b (Z b) (Y b)) x (X x)
    - linearizedConnSharp (I := I) g' S x (Z x)
        (covApply (leviCivitaConnection (I := I) g') X Y x)
    - linearizedConnSharp (I := I) g' S x
        (covApply (leviCivitaConnection (I := I) g') X Z x) (Y x)

section NormedRealizedVelocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)

def realizedVelocityCc
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ : ℝ) : SmoothCcTensor (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) 0 2 :=
  ccTensorRetagMetric (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
    (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T'))

end NormedRealizedVelocity

variable (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma realizedVelocityCc_bilin
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s₀ : ℝ) (b : M) (u w : TangentSpace I b) :
    Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u w =
      (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ).inner b u w
        - (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ').inner b u w := by
  have htrans : Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u w =
      Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ccTensor02Symm (I := I) (M := M) g₀ (T - T')) b u w :=
        rfl
  have hsub : ∀ (p q : TangentSpace I b),
      Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ (T - T') b p q =
        Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T b p q - Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) g₀ T' b p
          q := by
    intro p q
    rw [Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply, Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorBilin_apply]
    have hmulti : (Mixed.ccTensorMultilinear (I := I) g₀ (T - T') b : Tensor0SSpace 2 I b) =
        (Mixed.ccTensorMultilinear (I := I) g₀ T b : Tensor0SSpace 2 I b)
          - (Mixed.ccTensorMultilinear (I := I) g₀ T' b : Tensor0SSpace 2 I b) := by
      unfold Mixed.ccTensorMultilinear
      rw [SmoothCcTensor.toSection_sub]
      rfl
    have hmodel : Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g₀ (T - T') b =
        Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g₀ T b - Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorModel (I := I) g₀ T' b := by
      unfold Spectral.Intrinsic.MetricRealization.Reconstruction.ccTensorModel
      rw [hmulti, Tensor0SSpace.toModel_sub]
    rw [hmodel, sub_apply]
  rw [htrans, Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ (T - T') b u w,
    tensorSectionRealizeMetric_inner, tensorSectionRealizeMetric_inner]
  simp only [ccTensorBilinSymm_apply]
  rw [hsub u w, hsub w u]
  ring

lemma one_mem_metricPerturbationPathDomain {δ δ' : ℝ} (hδ_lt : δ < 1) :
    (1 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
  change |1 - (1 : ℝ)| * δ' + |(1 : ℝ)| * δ < 1
  rw [sub_self, abs_zero, abs_one, zero_mul, one_mul, zero_add]
  exact hδ_lt

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma metricPerturbationPath_inner_affine
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ s : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (b : M) (u w : TangentSpace I b) :
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner b u w =
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀).inner b u w
        + (s - s₀) *
          ((tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ).inner b u w
            - (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ').inner b u w) := by
  rw [metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hs,
    metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hs₀,
    ccTensorBilinSymm_convexPerturbation, ccTensorBilinSymm_convexPerturbation,
    tensorSectionRealizeMetric_inner, tensorSectionRealizeMetric_inner]
  ring

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma metricDiffCovDeriv_metricPerturbationPath_affine
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ s : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    metricDiffCovDeriv (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (fun b => X b) (fun b => Y b) (fun b => Z b) x =
      (s - s₀) *
        (metricDiffCovDeriv (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (fun b => X b) (fun b => Y b) (fun b => Z b) x
          - metricDiffCovDeriv (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ')
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (fun b => X b) (fun b => Y b) (fun b => Z b) x) := by
  classical
  set gsf := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hgsf
  set gs0 := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀ with hgs0
  set gT := tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ with hgT
  set gT' := tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ' with hgT'
  set F0 : M → ℝ := fun b : M => gs0.inner b (Y b) (Z b) with hF0
  set FT : M → ℝ := fun b : M => gT.inner b (Y b) (Z b) with hFT
  set FT' : M → ℝ := fun b : M => gT'.inner b (Y b) (Z b) with hFT'
  have hd0 : MDifferentiableAt I 𝓘(ℝ) F0 x :=
    (contMDiff_g_inner_of_smooth_sections (I := I) (M := M) gs0 Y Z x).mdifferentiableAt
      (by simp)
  have hdT : MDifferentiableAt I 𝓘(ℝ) FT x :=
    (contMDiff_g_inner_of_smooth_sections (I := I) (M := M) gT Y Z x).mdifferentiableAt
      (by simp)
  have hdT' : MDifferentiableAt I 𝓘(ℝ) FT' x :=
    (contMDiff_g_inner_of_smooth_sections (I := I) (M := M) gT' Y Z x).mdifferentiableAt
      (by simp)
  have hdSub := hdT.sub hdT'
  have hdSmul := hdSub.const_smul (s - s₀)
  have hfun : (fun b : M => gsf.inner b (Y b) (Z b)) = F0 + (s - s₀) • (FT - FT') := by
    funext b
    have h := metricPerturbationPath_inner_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs b (Y b) (Z b)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hF0, hFT, hFT']
    exact h
  have hval : ∀ (p q : TangentSpace I x),
      gsf.inner x p q = gs0.inner x p q + (s - s₀) * (gT.inner x p q - gT'.inner x p q) :=
    fun p q => metricPerturbationPath_inner_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs x p q
  have hmfapp : mvfderiv I (fun b : M => gsf.inner b (Y b) (Z b)) x (X x) =
      mvfderiv I F0 x (X x)
        + (s - s₀) * (mvfderiv I FT x (X x) - mvfderiv I FT' x (X x)) := by
    simp only [DifferentialGeometry.mvfderiv_real_eq_mfderiv]
    rw [hfun, mfderiv_add hd0 hdSmul, const_smul_mfderiv hdSub, mfderiv_sub hdT hdT']
    rfl
  simp only [metricDiffCovDeriv, metricCovDeriv]
  rw [show (fun b : M => gs0.inner b (Y b) (Z b)) = F0 from hF0.symm,
    show (fun b : M => gT.inner b (Y b) (Z b)) = FT from hFT.symm,
    show (fun b : M => gT'.inner b (Y b) (Z b)) = FT' from hFT'.symm]
  rw [← DifferentialGeometry.mvfderiv_real_eq_mfderiv (I := I)
        (fun b : M => gsf.inner b (Y b) (Z b)) x (X x),
      ← DifferentialGeometry.mvfderiv_real_eq_mfderiv (I := I) F0 x (X x),
      ← DifferentialGeometry.mvfderiv_real_eq_mfderiv (I := I) FT x (X x),
      ← DifferentialGeometry.mvfderiv_real_eq_mfderiv (I := I) FT' x (X x)]
  rw [hmfapp]
  rw [hval ((leviCivitaConnection (I := I) gs0).toFun (fun b => Y b) x (X x)) (Z x),
    hval (Y x) ((leviCivitaConnection (I := I) gs0).toFun (fun b => Z b) x (X x))]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma connectionDifference_metricPerturbationPath_inner_koszul
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ s : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    2 * (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner x
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x (Y x) (X x)) (Z x) =
      (s - s₀) *
        (2 * linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x (Y x) (X x) (Z x)) := by
  classical
  have hbil : ∀ (b : M) (u' w' : TangentSpace I b),
      Spectral.Intrinsic.MetricRealization.Reconstruction.smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u' w' =
        (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ).inner b u' w'
          - (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ').inner b u' w' :=
    fun b u' w' => realizedVelocityCc_bilin (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' s₀ b u' w'
  have hUM : ∀ (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      Spectral.Tensor.CovGrad.UnitModel.unitModel (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) 3
          (CovariantGradient.covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) 0 2
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (A x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (B x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (C x)] =
        metricDiffCovDeriv (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (fun b => A b) (fun b => B b) (fun b => C b) x
          - metricDiffCovDeriv (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ')
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (fun b => A b) (fun b => B b) (fun b => C b) x := by
    intro A B C
    have h := Spectral.Tensor.CovGrad.ConnectionDifference.covGrad_unitModel_eval_eq_metricDifferenceCovariantDerivative_sub (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)
      (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ')
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) hbil A B C x
    rw [Spectral.Tensor.CovGrad.UnitModel.unitModel,
      show Spectral.Tensor.CovGrad.UnitModel.unitTensor (I := I) (M := M) x = DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x from rfl]
    rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x (A x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (B x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (C x)] : Fin 3 → E) =
      fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![A x, B x, C x] : Fin 3 → TangentSpace I x) i) from by
          funext i
          fin_cases i <;> rfl]
    rw [Tensor0SSpace.toModel_apply_tangent]
    exact h
  have hkos := connectionDifference_koszul_metricDiff (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
    (X := fun b => X b) (Y := fun b => Y b) (Z := fun b => Z b) (x := x)
    X.mdifferentiableAt Y.mdifferentiableAt Z.mdifferentiableAt
  rw [hkos]
  rw [metricDiffCovDeriv_metricPerturbationPath_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs X Y Z x,
    metricDiffCovDeriv_metricPerturbationPath_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs Y X Z x,
    metricDiffCovDeriv_metricPerturbationPath_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs Z X Y x]
  rw [linearizedKoszulCovec_apply]
  rw [← hUM X Y Z, ← hUM Y X Z, ← hUM Z X Y]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
theorem connectionDifference_metricPerturbationPath_eq_smul_sharp
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ s : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (b : M) (u ζ : TangentSpace I b) :
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ =
      (s - s₀) •
        DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ) := by
  classical
  refine LeviCivita.Koszul.eq_of_inner_eq (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (fun z => ?_)
  set Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) b ζ, smoothExtensionTangent_contMDiff (I := I) b ζ⟩
    with hXf
  set Yf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) b u, smoothExtensionTangent_contMDiff (I := I) b u⟩
    with hYf
  set Zf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) b z, smoothExtensionTangent_contMDiff (I := I) b z⟩
    with hZf
  have hXfb : (Xf b : TangentSpace I b) = ζ := smoothExtensionTangent_eq (I := I) b ζ
  have hYfb : (Yf b : TangentSpace I b) = u := smoothExtensionTangent_eq (I := I) b u
  have hZfb : (Zf b : TangentSpace I b) = z := smoothExtensionTangent_eq (I := I) b z
  have hkos := connectionDifference_metricPerturbationPath_inner_koszul (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    hs₀ hs Xf Yf Zf b
  rw [hXfb, hYfb, hZfb] at hkos
  have hR : (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner b
      ((s - s₀) •
        DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ)) z =
      (s - s₀) *
        linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ z := by
    rw [map_smul, smul_apply, smul_eq_mul]
    rw [DifferentialGeometry.Geometry.Metric.inner_metricSharp]
  rw [hR]
  linarith [hkos]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma linearizedKoszulCovec_eq_endpoint_flat
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    (b : M) (u ζ : TangentSpace I b) :
    linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ =
      (1 - s₀)⁻¹ •
        ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ)).toLinearMap := by
  classical
  have h1mem : (1 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    one_mem_metricPerturbationPathDomain hδ_lt
  have hs₀mem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs₀)
  have hne : (1 : ℝ) - s₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs₀.2)
  ext z
  have hkey := connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    hs₀mem h1mem b u ζ
  have hinner : (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ) z =
      (1 - s₀) *
        linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ z := by
    rw [hkey, map_smul, smul_apply, smul_eq_mul,
      DifferentialGeometry.Geometry.Metric.inner_metricSharp]
  rw [LinearMap.smul_apply]
  rw [show (((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ)).toLinearMap) z =
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ) z from rfl]
  rw [hinner, smul_eq_mul]
  field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
lemma contMDiffOn_linearizedKoszulCovec_chartBasisVecFiber
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  classical
  have hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b))) :=
    DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference_contMDiff (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      Z.contMDiff Y.contMDiff
  have hflat : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) b
        (DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) b
          (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (Spectral.Tensor.CovGrad.ConnectionDifference.g0FlatField_contMDiff (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)) hΛ
  set Kf : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun z : M => Tensor0SSpace 1 I z)⟯ :=
    ⟨fun b : M => DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) b
      (DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b)), hflat⟩ with hKf
  have hbase := cotangentSection_chartComponent_contMDiffOn (I := I) Kf α j
  have heq : ∀ b ∈ (chartAt H α).source,
      linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b)
          (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) =
        (1 - s₀)⁻¹ *
          Tensor0SSpace.toModel (Kf b)
            (fun _ : Fin 1 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b) := by
    intro b _
    rw [linearizedKoszulCovec_eq_endpoint_flat (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀
      b (Z b) (Y b)]
    rw [LinearMap.smul_apply, smul_eq_mul]
    congr 1
  have hcomb : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => (1 - s₀)⁻¹ *
        Tensor0SSpace.toModel (Kf b)
          (fun _ : Fin 1 => DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source :=
    contMDiffOn_const.mul hbase
  exact hcomb.congr heq

private def linearizedKoszulSharpField
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ s : ℝ) (Y Z : Π b : M, TangentSpace I b) : Π b : M, TangentSpace I b :=
  fun b =>
    DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b
      (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma sharpPsiField_contMDiff
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b' => Y b') (fun b' => Z b')
          b)) := by
  apply metricSharp_contMDiff_total (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (cv := fun b : M =>
      linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b))
  intro α j
  exact contMDiffOn_linearizedKoszulCovec_chartBasisVecFiber (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    hs₀ Y Z α j

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma sharpPsiField_jointContMDiffOn
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ p.2 (fun b' => Y b') (fun b' => Z b')
          p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hinv : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => chartInvGramMatrix (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 i j)
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    fun α i j => metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn
      (I := I) g₀ T T' hδ hδ' α i j
  have hcv : ∀ (α : M) (j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ =>
          linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) p.1 (Z p.1) (Y p.1)
            (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro α j
    exact (contMDiffOn_linearizedKoszulCovec_chartBasisVecFiber (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀ Y Z α j).comp contMDiffOn_fst (fun p hp => hp.1)
  exact DifferentialGeometry.Geometry.Metric.Family.InverseMetric.metricSharp_jointContMDiffOn (I := I)
    (gfam := fun s : ℝ => metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (cv := fun _ : ℝ => fun b : M =>
      linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b))
    metricPerturbationPathDomain_isOpen hinv hcv

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma continuousAt_leviCivita_toFun_slice
    (g' : SmoothRiemannianMetric I M) {S : Set ℝ} (hSopen : IsOpen S) {s₀ : ℝ} (hs₀S : s₀ ∈ S)
    (Φ : ∀ p : M × ℝ, TangentSpace I p.1)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (Φ p))
      ((Set.univ : Set M) ×ˢ S))
    (x : M) (e : TangentSpace I x) :
    ContinuousAt (fun s : ℝ =>
      (leviCivitaConnection (I := I) g').toFun (fun b : M => Φ (b, s)) x e) s₀ := by
  classical
  set xhat : E := extChartAt I x x with hxhat
  set F : ℝ × E → E := fun q =>
    chartESectionRepr (I := I) x (fun b : M => Φ (b, q.1)) ((extChartAt I x).symm q.2)
    with hF
  have hgood : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hxsrc : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have h_projx : (extChartAt I x).symm xhat = x := (extChartAt I x).left_inv hxsrc
  have hxhatint : xhat ∈ interior (extChartAt I x).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) x
      ((extChartAt I x).map_source hxsrc)
  set U : Set (ℝ × E) := S ×ˢ interior (extChartAt I x).target with hU
  have hUopen : IsOpen U := hSopen.prod isOpen_interior
  have hq₀U : ((s₀, xhat) : ℝ × E) ∈ U := ⟨hs₀S, hxhatint⟩
  have hσMD : ∀ {s : ℝ}, s ∈ S → MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (Φ (b, s))) x := by
    intro s hs
    have h2 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (Φ p))
        (x, s) :=
      (hΦ (x, s) ⟨Set.mem_univ x, hs⟩).contMDiffAt
        ((isOpen_univ.prod hSopen).mem_nhds ⟨Set.mem_univ x, hs⟩)
    have hmap : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun b : M => ((b, s) : M × ℝ)) x :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact ((h2.comp x hmap).mdifferentiableAt (by simp))
  have hJ : ContDiffAt ℝ ∞ F (s₀, xhat) := by
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × E => (((extChartAt I x).symm q.2), q.1)) U := by
      refine ContMDiffOn.prodMk ?_ contMDiffOn_fst
      have hsnd : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (Prod.snd : ℝ × E → E) U := contMDiffOn_snd
      have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm
          (extChartAt I x).target := contMDiffOn_extChartAt_symm (I := I) x
      have hmaps : Set.MapsTo (Prod.snd : ℝ × E → E) U (extChartAt I x).target :=
        fun q hq => interior_subset hq.2
      exact hsymm.comp hsnd hmaps
    have hcomp := hΦ.comp hmap
      (fun q hq => ⟨Set.mem_univ _, hq.1⟩)
    have hcompAt : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × E => TotalSpace.mk' E (E := fun z : M => TangentSpace I z)
          ((extChartAt I x).symm q.2) (Φ (((extChartAt I x).symm q.2), q.1)))
        (s₀, xhat) :=
      (hcomp (s₀, xhat) hq₀U).contMDiffAt (hUopen.mem_nhds hq₀U)
    rw [Bundle.contMDiffAt_totalSpace_iff] at hcompAt
    have hfib : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × E =>
          (trivializationAt E (TangentSpace I) ((extChartAt I x).symm xhat)
            (TotalSpace.mk' E (E := fun z : M => TangentSpace I z)
              ((extChartAt I x).symm q.2) (Φ (((extChartAt I x).symm q.2), q.1)))).2)
        (s₀, xhat) := hcompAt.2
    rw [h_projx] at hfib
    have hfib' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F (s₀, xhat) := by
      refine hfib.congr_of_eventuallyEq ?_
      filter_upwards [hUopen.mem_nhds hq₀U] with q hq
      have hbsrc : (extChartAt I x).symm q.2 ∈ (chartAt H x).source := by
        have : (extChartAt I x).symm q.2 ∈ (extChartAt I x).source :=
          (extChartAt I x).map_target (interior_subset hq.2)
        rw [extChartAt_source_eq_chartAt_source (I := I)] at this
        exact this
      have hbbase : (extChartAt I x).symm q.2 ∈
          (trivializationAt E (TangentSpace I) x).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
        exact hbsrc
      exact chartE_section_repr_eq_trivialization_snd (I := I) x
        (fun b : M => Φ (b, q.1)) hbbase
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hfib'
    exact contMDiffAt_iff_contDiffAt.mp hfib'
  set u₀ : E := trivToE (I := I) x x e with hu₀
  have hkey : ∀ᶠ s in 𝓝 s₀,
      (leviCivitaConnection (I := I) g').toFun (fun b : M => Φ (b, s)) x e =
        trivFromE (I := I) x x
          ((fderiv ℝ (fun y : E => F (s, y)) xhat) u₀
            + christoffelCorrection (I := I) g' x x (F (s, xhat)) e) := by
    filter_upwards [hSopen.mem_nhds hs₀S] with s hs
    have hchart := leviCivitaConnection_chart_apply (I := I) g' x hgood (hσMD hs) e
    rw [hchart]
    rw [chartLeviCivita_apply (I := I) g' x (fun b : M => Φ (b, s)) hgood e]
    have hfun_eq : (chartESectionRepr (I := I) x (fun b : M => Φ (b, s)) ∘
        (extChartAt I x).symm) = fun y : E => F (s, y) := rfl
    have hval_eq : chartESectionRepr (I := I) x (fun b : M => Φ (b, s)) x = F (s, xhat) :=
      (congrArg (chartESectionRepr (I := I) x (fun b : M => Φ (b, s))) h_projx).symm
    rw [hfun_eq, hval_eq]
  have hFslice : ContinuousAt (fun s : ℝ => F (s, xhat)) s₀ := by
    have h1 : Filter.Tendsto (fun s : ℝ => ((s, xhat) : ℝ × E)) (𝓝 s₀) (𝓝 ((s₀, xhat) : ℝ × E)) :=
      (continuous_id.prodMk continuous_const).tendsto (s₀ : ℝ)
    exact hJ.continuousAt.tendsto.comp h1
  have hchrisY : Continuous (fun Yv : E => christoffelCorrection (I := I) g' x x Yv e) := by
    have heq : (fun Yv : E => christoffelCorrection (I := I) g' x x Yv e) =
        fun Yv : E =>
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              (((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr (trivToE (I := I) x x e)) i *
                  ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Yv) j *
                  ChartBridge.Christoffel.chartChristoffel (I := I) g' x i j k (extChartAt I x x)) •
                (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E) k := by
      funext Yv
      exact christoffelCorrection_apply (I := I) g' x x Yv e
    rw [heq]
    refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      continuous_finsetSum _ (fun k _ => ?_)))
    have hcoord : Continuous (fun Yv : E => ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr Yv) j) :=
      LinearMap.continuous_of_finiteDimensional ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).coord j)
    exact (((continuous_const.mul hcoord).mul continuous_const).smul continuous_const)
  have hfd : ContDiffAt ℝ ∞ (fun s : ℝ => fderiv ℝ (fun y : E => F (s, y)) xhat) s₀ := by
    have hf : ContDiffAt ℝ ∞
        (Function.uncurry (fun (s : ℝ) (y : E) => F (s, y)))
        (s₀, (fun _ : ℝ => xhat) s₀) := hJ
    exact ContDiffAt.fderiv hf contDiffAt_const (by simp)
  have hRHS : ContinuousAt (fun s : ℝ =>
      trivFromE (I := I) x x
        ((fderiv ℝ (fun y : E => F (s, y)) xhat) u₀
          + christoffelCorrection (I := I) g' x x (F (s, xhat)) e)) s₀ := by
    have tfd : Filter.Tendsto
        (fun s : ℝ => (fderiv ℝ (fun y : E => F (s, y)) xhat) u₀) (𝓝 s₀)
        (𝓝 ((fderiv ℝ (fun y : E => F (s₀, y)) xhat) u₀)) :=
      ((ContinuousLinearMap.apply ℝ E u₀).continuous.tendsto
        (fderiv ℝ (fun y : E => F (s₀, y)) xhat)).comp hfd.continuousAt.tendsto
    have tch : Filter.Tendsto
        (fun s : ℝ => christoffelCorrection (I := I) g' x x (F (s, xhat)) e) (𝓝 s₀)
        (𝓝 (christoffelCorrection (I := I) g' x x (F (s₀, xhat)) e)) :=
      (hchrisY.tendsto (F (s₀, xhat))).comp hFslice.tendsto
    exact ((trivFromE (I := I) x x).continuous.tendsto _).comp (tfd.add tch)
  exact hRHS.congr (Filter.EventuallyEq.symm hkey)

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma continuousOn_metricPerturbationPath_invGram_slice
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun s : ℝ => chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hjoint := metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn
    (I := I) g₀ T T' hδ hδ' x i j
  have hmap : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => (x, s)) :=
    contMDiff_const.prodMk contMDiff_id
  have hcomp := hjoint.comp hmap.contMDiffOn
    (fun s hs => ⟨mem_chart_source H x, hs⟩)
  exact hcomp.continuousOn

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma metricSharp_metricPerturbationPath_eq_invGram_sum
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (α₀ : TangentSpace I x →ₗ[ℝ] ℝ) :
    DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x α₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j *
              α₀ (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x := by
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  have h := metricSharpChartLocal_eq_metricSharp (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x (fun _ : M => α₀) hxbase
  rw [← h]
  unfold metricSharpChartLocal
  rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tendsto_metricSharp_metricPerturbationPath_fixed
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (x : M) (α₀ : TangentSpace I x →ₗ[ℝ] ℝ) :
    Filter.Tendsto
      (fun s : ℝ => DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x α₀)
      (𝓝 s₀)
      (𝓝 (DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x α₀)) := by
  have heq : ∀ s : ℝ, DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x α₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j *
              α₀ (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x :=
    fun s => metricSharp_metricPerturbationPath_eq_invGram_sum (I := I) g₀ T T' hδ hδ' s x α₀
  rw [heq s₀]
  refine Filter.Tendsto.congr (fun s => (heq s).symm) ?_
  refine tendsto_finsetSum _ (fun i _ => ?_)
  refine Filter.Tendsto.smul ?_ tendsto_const_nhds
  refine tendsto_finsetSum _ (fun j _ => ?_)
  have hinv : Filter.Tendsto
      (fun s : ℝ => chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j)
      (𝓝 s₀)
      (𝓝 (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x x i j)) := by
    have hcont := (continuousOn_metricPerturbationPath_invGram_slice (I := I) g₀ T T' hδ hδ' x i j)
    exact (hcont.continuousAt (metricPerturbationPathDomain_isOpen.mem_nhds hs₀)).tendsto
  exact hinv.mul tendsto_const_nhds

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tendsto_metricSharp_metricPerturbationPath_varying
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (x : M) {κ : ℝ → TangentSpace I x →ₗ[ℝ] ℝ}
    (hκ : ∀ j : Fin (Module.finrank ℝ E),
      Filter.Tendsto (fun s : ℝ => κ s (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) (𝓝 s₀)
        (𝓝 (κ s₀ (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)))) :
    Filter.Tendsto
      (fun s : ℝ => DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x (κ s))
      (𝓝 s₀)
      (𝓝 (DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x (κ s₀))) := by
  have heq : ∀ s : ℝ,
      DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x (κ s) =
      ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j *
              κ s (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)) •
          DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x i x :=
    fun s => metricSharp_metricPerturbationPath_eq_invGram_sum (I := I) g₀ T T' hδ hδ' s x (κ s)
  rw [heq s₀]
  refine Filter.Tendsto.congr (fun s => (heq s).symm) ?_
  refine tendsto_finsetSum _ (fun i _ => ?_)
  refine Filter.Tendsto.smul ?_ tendsto_const_nhds
  refine tendsto_finsetSum _ (fun j _ => ?_)
  have hinv : Filter.Tendsto
      (fun s : ℝ => chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j)
      (𝓝 s₀)
      (𝓝 (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x x i j)) := by
    have hcont := (continuousOn_metricPerturbationPath_invGram_slice (I := I) g₀ T T' hδ hδ' x i j)
    exact (hcont.continuousAt (metricPerturbationPathDomain_isOpen.mem_nhds hs₀)).tendsto
  exact hinv.mul (hκ j)

variable (x : M) (v w : TangentSpace I x)

private def covDerivSharp
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ s : ℝ) (X Y Z : Π b : M, TangentSpace I b) : TangentSpace I x :=
  (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).toFun
      (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s Y Z) x (X x)
    - DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
        (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x (Z x)
          (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)) X Y x))
    - DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
        (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
          (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)) X Z x) (Y x))

private def slopeCore
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ s : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr
      (covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
          (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
          (smoothExtensionTangent (I := I) x v)
          (smoothExtensionTangent (I := I) x w)
        - covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
            (smoothExtensionTangent (I := I) x w)
        + (s - s₀) •
            DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
                (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
                  (smoothExtensionTangent (I := I) x v)
                  (smoothExtensionTangent (I := I) x w) x)
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i) x))
        - (s - s₀) •
            DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
                (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
                  (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
                  (smoothExtensionTangent (I := I) x w) x)
                (smoothExtensionTangent (I := I) x v x))) i

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma realizedRicciPathValue_eq_ricciTensor_metricPerturbationPath
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      ricciTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x v w := by
  obtain ⟨h0, h1⟩ := hs
  have hmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    abs_convex_smallConstant_lt_one hδ_lt hδ'_lt ⟨h0, h1⟩
  have hclamp : max 0 (min s 1) = s := by rw [min_eq_left h1, max_eq_right h0]
  rw [realizedRicciPathValue]
  have hmetric :
      realizedMetricPath (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
          (le_max_left 0 (min s 1))
          (max_le (zero_le_one) (le_trans (min_le_right s 1) (le_refl 1))) =
        metricPerturbationPath (I := I) g₀ T T' hδ hδ' s := by
    refine DifferentialGeometry.SmoothRiemannianMetric.ext_inner (fun b' u' z' => ?_)
    rw [realizedMetricPath_inner, metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hmem,
      hclamp]
  rw [hmetric]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma covDerivConnectionDifference_metricPerturbationPath_eq_smul_covDerivSharp
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    covDerivConnectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (fun b => X b) (fun b => Y b) (fun b => Z b) x =
      (s - s₀) •
        covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
          (fun b => X b) (fun b => Y b) (fun b => Z b) := by
  classical
  have hs₀mem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs₀)
  have hexpand : covDerivConnectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (fun b => X b) (fun b => Y b) (fun b => Z b) x =
      (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).toFun
          (diffSec (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
            (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
            (fun b => Y b) (fun b => Z b)) x (X x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x (Z x)
            (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
              (fun b => X b) (fun b => Y b) x)
        - DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x
            (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
              (fun b => X b) (fun b => Z b) x) (Y x) := rfl
  rw [hexpand]
  have hdiffSec : diffSec (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
      (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
      (fun b => Y b) (fun b => Z b) =
      (s - s₀) • linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
        (fun b => Y b) (fun b => Z b) := by
    funext b
    rw [Pi.smul_apply]
    exact connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀mem hs b (Z b) (Y b)
  rw [hdiffSec]
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b' => Y b') (fun b' => Z b')
          b)) x :=
    ((sharpPsiField_contMDiff (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ s Y Z)
      x).mdifferentiableAt (by simp)
  have hsmul := (leviCivitaConnection (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).isCovariantDerivativeOnUniv.smul_const
    (σ := linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b => Y b) (fun b => Z b))
    (x := x) (s - s₀) hσ (Set.mem_univ x)
  rw [hsmul, smul_apply]
  rw [connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀mem hs x (Z x)
      (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
        (fun b => X b) (fun b => Y b) x),
    connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀mem hs x
      (covApply (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
        (fun b => X b) (fun b => Z b) x) (Y x)]
  rw [covDerivSharp]
  rw [smul_sub, smul_sub]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma pathValue_sub_eq_mul_slopeCore
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s
        - realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s₀ =
      (s - s₀) * slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s := by
  classical
  let gbase := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀
  let gpath := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
  let velocity := realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀
  let sharp := linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
  have hs₀Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc_of_Ioo hs₀
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs
  rw [realizedRicciPathValue_eq_ricciTensor_metricPerturbationPath (I := I) g₀ T T' x v w
      hδ_lt hδ hδ'_lt hδ' hs,
    realizedRicciPathValue_eq_ricciTensor_metricPerturbationPath (I := I) g₀ T T' x v w
      hδ_lt hδ hδ'_lt hδ' hs₀Icc]
  rw [ricciTensor_sub_eq_connectionDifference_palatini (I := I)
    (gbase) (gpath) x v w]
  rw [slopeCore, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  set Bi : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i),
      smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i)⟩ with hBi
  set Vf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v,
      smoothExtensionTangent_contMDiff (I := I) x v⟩ with hVf
  set Wf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x w,
      smoothExtensionTangent_contMDiff (I := I) x w⟩ with hWf
  have hs₀mem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs₀Icc
  have hA : covDerivConnectionDifference (I := I) (gbase)
      (gpath)
      (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
      (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent (I := I) x w) x =
      (s - s₀) • covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
        (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x w) :=
    covDerivConnectionDifference_metricPerturbationPath_eq_smul_covDerivSharp (I := I) g₀ T T' x
      hδ_lt hδ hδ'_lt hδ' hs₀ hsmem Bi Vf Wf
  have hB : covDerivConnectionDifference (I := I) (gbase)
      (gpath)
      (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
      (smoothExtensionTangent (I := I) x w) x =
      (s - s₀) • covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
        (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
        (smoothExtensionTangent (I := I) x w) :=
    covDerivConnectionDifference_metricPerturbationPath_eq_smul_covDerivSharp (I := I) g₀ T T' x
      hδ_lt hδ hδ'_lt hδ' hs₀ hsmem Vf Bi Wf
  have hQ (Y Z : Π b : M, TangentSpace I b) (e : TangentSpace I x) :
      DifferentialGeometry.Geometry.Connection.ConnectionDifference.connectionDifference (I := I)
        (gpath)
        (gbase) x
        (diffSec (leviCivitaConnection (I := I) (gbase))
          (leviCivitaConnection (I := I) (gpath)) Y Z x) e =
      (s - s₀) • ((s - s₀) •
        DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
          (gpath) x
          (linearizedKoszulCovec (I := I) (gbase)
            (velocity) x
            (sharp Y Z x) e)) := by
    have h1 : diffSec (leviCivitaConnection (I := I) (gbase))
        (leviCivitaConnection (I := I) (gpath)) Y Z x =
        (s - s₀) • sharp Y Z x :=
      connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
        hs₀mem hsmem x (Z x) (Y x)
    rw [h1, map_smul, smul_apply]
    exact congrArg (fun u : TangentSpace I x => (s - s₀) • u)
      (connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
        hs₀mem hsmem x (sharp Y Z x) e)
  rw [hA, hB, hQ, hQ]
  rw [show ∀ (A B qa qb : TangentSpace I x),
      ((s - s₀) • A - (s - s₀) • B) + ((s - s₀) • ((s - s₀) • qa) - (s - s₀) • ((s - s₀) • qb))
        = (s - s₀) • (A - B + (s - s₀) • qa - (s - s₀) • qb) from
    fun A B qa qb => by simp only [smul_sub, smul_add, add_sub_assoc]]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma slopeCore_tendsto
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀) (𝓝 s₀)
      (𝓝 (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀)) := by
  classical
  have hs₀mem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs₀)
  set Vf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v,
      smoothExtensionTangent_contMDiff (I := I) x v⟩ with hVf
  set Wf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x w,
      smoothExtensionTangent_contMDiff (I := I) x w⟩ with hWf
  have hterm1 : ∀ (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (e : TangentSpace I x),
      Filter.Tendsto (fun s : ℝ =>
        (leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).toFun
          (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b => Y b) (fun b => Z b)) x
            e)
        (𝓝 s₀)
        (𝓝 ((leviCivitaConnection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).toFun
          (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s₀ (fun b => Y b) (fun b => Z b)) x
            e)) := by
    intro Y Z e
    have hC := continuousAt_leviCivita_toFun_slice (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) metricPerturbationPathDomain_isOpen hs₀mem
      (fun p : M × ℝ => linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ p.2
        (fun b => Y b) (fun b => Z b) p.1)
      (sharpPsiField_jointContMDiffOn (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ Y Z)
      x e
    exact hC.tendsto
  have hfixed : ∀ (α₀ : TangentSpace I x →ₗ[ℝ] ℝ),
      Filter.Tendsto (fun s : ℝ =>
        DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x α₀) (𝓝 s₀)
        (𝓝 (DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x α₀)) :=
    fun α₀ => tendsto_metricSharp_metricPerturbationPath_fixed (I := I) g₀ T T' hδ hδ' hs₀mem x α₀
  have hcovSharp : ∀ (Xf Yf Zf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      Filter.Tendsto (fun s : ℝ =>
        covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
          (fun b => Xf b) (fun b => Yf b) (fun b => Zf b)) (𝓝 s₀)
        (𝓝 (covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s₀
          (fun b => Xf b) (fun b => Yf b) (fun b => Zf b))) := by
    intro Xf Yf Zf
    refine Filter.Tendsto.sub (Filter.Tendsto.sub ?_ ?_) ?_
    · exact hterm1 Yf Zf (Xf x)
    · exact hfixed _
    · exact hfixed _
  have hquad : ∀ (Yf Zf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (e : TangentSpace I x),
      Filter.Tendsto (fun s : ℝ =>
        (s - s₀) •
          DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
              (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
                (fun b => Yf b) (fun b => Zf b) x) e)) (𝓝 s₀)
        (𝓝 ((s₀ - s₀) •
          DifferentialGeometry.Geometry.Metric.metricSharp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x
            (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
              (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s₀
                (fun b => Yf b) (fun b => Zf b) x) e))) := by
    intro Yf Zf e
    refine Filter.Tendsto.smul ?_ ?_
    · exact ((continuous_id.sub continuous_const).tendsto s₀)
    · refine tendsto_metricSharp_metricPerturbationPath_varying (I := I) g₀ T T' hδ hδ' hs₀mem x
        (κ := fun s : ℝ =>
          linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
            (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
              (fun b => Yf b) (fun b => Zf b) x) e) ?_
      intro j
      have hucont := continuous_linearizedKoszulCovec_fst (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x e
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) x j x)
      have hΨ : Filter.Tendsto (fun s : ℝ =>
          linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b => Yf b) (fun b => Zf b) x)
          (𝓝 s₀)
          (𝓝 (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s₀
            (fun b => Yf b) (fun b => Zf b) x)) :=
        hfixed (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x (Zf x) (Yf x))
      exact (hucont.tendsto _).comp hΨ
  simp only [slopeCore]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  set Bi : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i),
      smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i)⟩ with hBi
  have hcoord : Continuous (fun u : TangentSpace I x => ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr u) i) :=
    LinearMap.continuous_of_finiteDimensional ((DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).coord i)
  refine (hcoord.tendsto _).comp ?_
  refine Filter.Tendsto.sub (Filter.Tendsto.add (Filter.Tendsto.sub ?_ ?_) ?_) ?_
  · exact hcovSharp Bi Vf Wf
  · exact hcovSharp Vf Bi Wf
  · exact hquad Vf Wf (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i) x)
  · exact hquad Bi Wf (smoothExtensionTangent (I := I) x v x)

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [I.Boundaryless] in
private lemma slopeCore_at_base
    {δ : ℝ} (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ : ℝ) :
    slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr
          (covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)
              (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
              (smoothExtensionTangent (I := I) x v)
              (smoothExtensionTangent (I := I) x w) x
            - covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x w) x) i := by
  simp only [slopeCore, sub_self, zero_smul, add_zero, sub_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedRicciAt_eq_palatini_covDeriv
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : DifferentialGeometry.Geometry.Metric.Perturbation.metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x).repr
          (covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)
              (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
              (smoothExtensionTangent (I := I) x v)
              (smoothExtensionTangent (I := I) x w) x
            - covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Geometry.Coordinates.Frame.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x w) x) i := by
  classical
  have hEv : (fun s : ℝ =>
      slope (realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w) s₀ s)
      =ᶠ[𝓝[≠] s₀] (fun s : ℝ => slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s) := by
    have hIoo : ∀ᶠ s in 𝓝 s₀, s ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hs₀
    filter_upwards [hIoo.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hsIoo hsne
    have hne : s ≠ s₀ := hsne
    rw [slope_def_field]
    rw [pathValue_sub_eq_mul_slopeCore (I := I) g₀ T T' x v w hδ_lt hδ hδ'_lt hδ' hs₀
      (Set.mem_Icc_of_Ioo hsIoo)]
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  have hT : Filter.Tendsto (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀) (𝓝[≠] s₀)
      (𝓝 (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀)) :=
    (slopeCore_tendsto (I := I) g₀ T T' x v w hδ_lt hδ hδ'_lt hδ' hs₀).mono_left
      nhdsWithin_le_nhds
  have hHas : HasDerivAt (realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w)
      (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀) s₀ :=
    hasDerivAt_iff_tendsto_slope.mpr (Filter.Tendsto.congr' hEv.symm hT)
  have hderiv : linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s₀ =
      slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀ := hHas.deriv
  rw [hderiv]
  exact slopeCore_at_base (I := I) g₀ T T' x v w hδ hδ' s₀




end DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition

end
