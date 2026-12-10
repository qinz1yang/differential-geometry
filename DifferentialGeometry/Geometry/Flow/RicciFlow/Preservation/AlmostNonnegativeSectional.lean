module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRicciShift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.ShiftedRicciUpperBound

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Comparison
open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

theorem sectionalBoundedBelowAt_iff_ricciUpperBoundSec_add_nonneg
    [CompleteSpace E] [T2Space M]
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)} {t : Real} {x : M}
    (hdim : Module.finrank Real (TangentSpace I x) = 3) {K : Real} :
    SectionalBoundedBelowAt (S.metric t) x (-K) ↔
      ∀ v : TangentSpace I x,
        0 ≤ (ricciUpperBoundSec S) t x (vec2 (I := I) v v) +
          K * (S.metric t).inner x v v := by
  rw [sectionalBoundedBelowAt_iff_metricRicciAt_le hdim]
  refine forall_congr' fun v => ?_
  rw [ricci_upper_bound_sec_apply (I := I) S t x v v]
  change metricRicciAt (S.metric t) x (vec2 (I := I) v v) ≤
      (metricScalarAt (S.metric t) x / 2 + K) * (S.metric t).inner x v v ↔
    0 ≤ 1 / 2 * metricScalarAt (S.metric t) x * (S.metric t).inner x v v -
      metricRicciAt (S.metric t) x (vec2 (I := I) v v) + K * (S.metric t).inner x v v
  constructor <;> intro h <;> linarith


theorem sectionalBoundedBelow_exp_preserved
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    [CompleteSpace E] [CompactSpace M]
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S D)
    {T B ε : Real}
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    (hRm : ∀ t ∈ Set.Icc 0 T, ∀ x : M,
      Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ B)
    (hε : 0 ≤ ε)
    (hinit : SectionalBoundedBelow (S.metric 0) (-ε)) :
    ∀ t ∈ Set.Icc 0 T,
      SectionalBoundedBelow (S.metric t) (-ε * Real.exp (6 * B * t)) := by
  let f : Real → Real := fun s => ε * Real.exp (6 * B * s)
  have hfd (s : Real) : HasDerivAt f (6 * B * f s) s := by
    dsimp only [f]
    have h := (((hasDerivAt_id s).const_mul (6 * B)).exp).const_mul ε
    simp only [id_eq, mul_one] at h
    convert h using 1
    ring
  have hf : Differentiable Real f := fun s => (hfd s).differentiableAt
  have hf0 : f 0 = ε := by simp [f]
  have hfpos (s : Real) : 0 ≤ f s := mul_nonneg hε (Real.exp_pos _).le
  have hgain : ∀ t ∈ Set.Icc 0 T, ∀ (x : M) (v : TangentSpace I x),
      2 * f t * S.ricciAt t x (vec2 (I := I) v v) ≤
        deriv f t * (S.metric t).inner x v v := by
    intro t ht x v
    rw [(hfd t).deriv]
    have hRic : S.ricciAt t x (vec2 (I := I) v v) ≤ 3 * B * (S.metric t).inner x v v :=
      metricRicciAt_le_three_mul_of_rm_bound (hdim x) (hRm t ht x) v
    have h := mul_le_mul_of_nonneg_left hRic (mul_nonneg (by norm_num : (0 : Real) ≤ 2) (hfpos t))
    linarith
  have hinit' : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (ricciUpperBoundSec S) 0 x (vec2 (I := I) v v) +
        f 0 * (S.metric 0).inner x v v := by
    intro x
    rw [hf0]
    exact (sectionalBoundedBelowAt_iff_ricciUpperBoundSec_add_nonneg (hdim x)).mp (hinit x)
  intro t ht x
  have h := ricci_upper_bound_add_smul_metric_preserved (I := I) hS hdim hTsub hTreg hf hgain
    hinit' t ht x
  rw [neg_mul]
  exact (sectionalBoundedBelowAt_iff_ricciUpperBoundSec_add_nonneg (hdim x)).mpr h

theorem exists_uniform_sectional_lower_error_constant
    [I.Boundaryless] [T2Space M]
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M -> Type _) I]
    [CompleteSpace E] [CompactSpace M]
    (hdim : Module.finrank Real E = 3) (B T : Real) :
    ∃ C : Real, 0 < C ∧ ∀ (D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)), IsSmoothSolutionOn (I := I) (M := M) S D →
      Set.Icc 0 T ⊆ D.carrier → Set.Ioc 0 T ⊆ D.regular →
      (∀ t ∈ Set.Icc 0 T, ∀ x : M,
        Real.sqrt (normSq0S (S.metric t) x 4 (metricRm04 (S.metric t) x)) ≤ B) →
      ∀ ε : Real, 0 ≤ ε →
      SectionalBoundedBelow (S.metric 0) (-ε) →
      ∀ t ∈ Set.Icc 0 T,
        SectionalBoundedBelow (S.metric t) (-ε * Real.exp (C * B * t)) :=
  ⟨6, by norm_num, fun _ _ hS hTsub hTreg hRm _ hε hinit =>
    sectionalBoundedBelow_exp_preserved hS (fun _ => hdim) hTsub hTreg hRm hε hinit⟩

end DifferentialGeometry.RicciFlow
