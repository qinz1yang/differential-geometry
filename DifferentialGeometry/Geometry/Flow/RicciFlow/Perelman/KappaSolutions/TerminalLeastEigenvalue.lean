module

public import DifferentialGeometry.Geometry.Curvature.OperatorNaturality
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureUpperSupport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Continuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientLocalCubicCutoff
public import DifferentialGeometry.Topology.Manifold.SmallDiffeomorph
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.TerminalPositivity
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff _root_.Topology

section InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]

private theorem positive_at_terminal_of_upperSupport
    [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {T : ℝ} (hT : 0 < T)
    (hcarrier : D.carrier = Iic T) (hregular : D.regular = Iio T)
    {u : ℝ → M → ℝ}
    (hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2) (Icc 0 T ×ˢ (univ : Set M)))
    (hunonneg : ∀ t ∈ Icc 0 T, ∀ y, 0 ≤ u t y)
    (hsupport : ∀ B ∈ Ioo 0 T, ∀ t ∈ Ioc 0 B, ∀ y,
      Nonempty (DifferentialGeometry.Analysis.Parabolic.ParabolicUpperSupportAt
        (flowG S) B (fun _ _ => 0) u t y))
    (x : M) (hux : 0 < u 0 x) : 0 < u T x := by
  have hcut : ∃ (K : Set M) (f : M → ℝ) (D ℓ ρ : ℝ),
      IsCompact K ∧ x ∈ K ∧ (∀ y, y ∈ K → y ≠ x → 0 < u 0 y) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ 0 < f x ∧
      (∀ y, y ∉ K → f y ≤ 0) ∧ 0 < ℓ ∧ 0 < ρ ∧
      (∀ t ∈ Ioo 0 T, ∀ y, 0 < f y →
        -D ≤ heatOperatorWithDrift (flowG S) t (fun _ => 0) f y) ∧
      (∀ t ∈ Ioo 0 T, ∀ y, 0 < f y →
        4 * ℓ * (ρ ^ 2 - f y) ≤
          (S.base.metric t).inner y (gradientAt (flowG S) t f y)
            (gradientAt (flowG S) t f y)) := by
    have hu0 : Continuous (u 0) := by
      apply continuousOn_univ.mp
      exact hu.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y _ => ⟨⟨le_rfl, hT.le⟩, mem_univ y⟩)
    obtain ⟨K, hK, hKU, hxK, f, hf, hfx, hfout, C, ℓ, ρ, hC, hℓ, hρ, hbound⟩ :=
      exists_ancient_local_cubic_cutoff (a := 0) S hS hcarrier hregular x
        (hu0.continuousAt.eventually (Ioi_mem_nhds hux))
    refine ⟨K, f, C, ℓ, ρ, hK, hxK, ?_, hf, hfx, hfout, hℓ, hρ, ?_, ?_⟩
    · intro y hy hyx
      exact hKU hy
    · intro t ht y hfy
      exact (hbound t ⟨ht.1.le, ht.2.le⟩ y hfy).1
    · intro t ht y hfy
      exact (hbound t ⟨ht.1.le, ht.2.le⟩ y hfy).2
  exact DifferentialGeometry.Analysis.Parabolic.pos_at_right_of_nonneg_of_parabolicUpperSupport
    (flowG S) hT hu hunonneg hsupport x hux hcut

private theorem least_eigenvalue_pos_at_terminal_inner
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ} (hT : 0 < T)
    (hcarrier : D.carrier = Iic T) (hregular : D.regular = Iio T)
    (hR : ∀ t ∈ Icc 0 T, ∀ x,
      (⟨metricRm04At (S.base.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M)
    (hpos : 0 < leastCurvatureOperatorEigenvalueAt (S.base.metric 0) x
      ⟨S.base.rm04 0 x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric 0) x⟩) :
    0 < leastCurvatureOperatorEigenvalueAt (S.base.metric T) x
      ⟨S.base.rm04 T x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric T) x⟩ := by
  let _ : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let u : ℝ → M → ℝ := fun t y =>
    2 * leastCurvatureOperatorEigenvalueAt (S.base.metric t) y
      ⟨S.base.rm04 t y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric t) y⟩
  have hslab : Icc 0 T ⊆ D.carrier := by
    rw [hcarrier]
    exact fun _ ht => ht.2
  have hreg : Ioo 0 T ⊆ D.regular := by
    rw [hregular]
    exact fun _ ht => ht.2
  have hclosed : IsSolutionOn (S.timeRestrict (RealTimeInterval.closed 0 T hT.le)) :=
    isSolutionOn_timeRestrict hS hslab hreg
  have hu : ContinuousOn (fun p : ℝ × M => u p.1 p.2)
      (Icc 0 T ×ˢ (univ : Set M)) :=
    (continuousOn_leastCurvatureOperatorEigenvalueAt_rm04 hT
      (S.timeRestrict (RealTimeInterval.closed 0 T hT.le)) hclosed
      (fun y => (VectorBundle.finrank_eq ℝ E (TangentSpace I) y).trans hdim)).const_mul 2
  have hunonneg : ∀ t ∈ Icc 0 T, ∀ y, 0 ≤ u t y := by
    intro t ht y
    apply mul_nonneg (by norm_num)
    exact (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
      (S.base.metric t) ((VectorBundle.finrank_eq ℝ E (TangentSpace I) y).trans hdim)).mpr
      (hR t ht y)
  have hsupport : ∀ B ∈ Ioo 0 T, ∀ t ∈ Ioc 0 B, ∀ y,
      Nonempty (DifferentialGeometry.Analysis.Parabolic.ParabolicUpperSupportAt
        (flowG S) B (fun _ _ => 0) u t y) := by
    intro B hB t ht y
    exact nonempty_parabolicUpperSupportAt_twice_leastCurvatureOperatorEigenvalueAt
      S hS hdim hB.1 ⟨ht.1.le, ht.2⟩
      (by rw [hregular]; exact ht.2.trans_lt hB.2) y
      (hR t ⟨ht.1.le, ht.2.trans hB.2.le⟩ y)
  have hterminal := positive_at_terminal_of_upperSupport S hS hT hcarrier hregular
    hu hunonneg hsupport x (mul_pos (by norm_num) hpos)
  exact pos_of_mul_pos_right hterminal (by norm_num : (0 : ℝ) ≤ 2)

end InnerProductModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem leastCurvatureOperatorEigenvalueAt_pos_at_terminal
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3) {T : ℝ} (hT : 0 < T)
    (hcarrier : D.carrier = Iic T) (hregular : D.regular = Iio T)
    (hR : ∀ t ∈ Icc 0 T, ∀ x,
      (⟨metricRm04At (S.base.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (x : M)
    (hpos : 0 < leastCurvatureOperatorEigenvalueAt (S.base.metric 0) x
      (metricAlgebraicCurvatureTensorAt (S.base.metric 0) x)) :
    0 < leastCurvatureOperatorEigenvalueAt (S.base.metric T) x
      (metricAlgebraicCurvatureTensorAt (S.base.metric T) x) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [finrank_euclideanSpace, Fintype.card_fin] using hdim)
  obtain ⟨P, htop, hcs, hman, ⟨e⟩⟩ :=
    DifferentialGeometry.Manifold.exists_small_diffeomorph (M := M) (I := I) L
  let _ := htop
  let _ := hcs
  let _ := hman
  let _ : T2Space P := e.toHomeomorph.isEmbedding.t2Space
  let _ : SigmaCompactSpace P := e.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let U := S.pullback e
  have hU : IsSolutionOn U := hS.pullback S e
  have hdimP : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have heigen (t : ℝ) (y : P) :
      leastCurvatureOperatorEigenvalueAt (U.base.metric t) y
        (metricAlgebraicCurvatureTensorAt (U.base.metric t) y) =
      leastCurvatureOperatorEigenvalueAt (S.base.metric t) (e y)
        (metricAlgebraicCurvatureTensorAt (S.base.metric t) (e y)) :=
    leastCurvatureOperatorEigenvalueAt_pullbackMetricCross (S.base.metric t) e y
  have hRU : ∀ t ∈ Icc 0 T, ∀ y : P,
      (⟨metricRm04At (U.base.metric t) y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (U.base.metric t) y⟩ :
          algebraicCurvatureTensorSubmodule (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
            (M := P) y) ∈ algebraicCurvatureOperatorNonnegativeCone := by
    intro t ht y
    change metricAlgebraicCurvatureTensorAt (U.base.metric t) y ∈
      algebraicCurvatureOperatorNonnegativeCone
    apply (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
      (U.base.metric t) hdimP).mp
    rw [heigen]
    exact (zero_le_leastCurvatureOperatorEigenvalueAt_iff_mem_curvatureOperatorNonnegativeCone
      (S.base.metric t) hdim).mpr (hR t ht (e y))
  have hposU : 0 < leastCurvatureOperatorEigenvalueAt (U.base.metric 0) (e.symm x)
      (metricAlgebraicCurvatureTensorAt (U.base.metric 0) (e.symm x)) := by
    rw [heigen, e.apply_symm_apply]
    exact hpos
  have hp := least_eigenvalue_pos_at_terminal_inner U hU hdimP hT hcarrier hregular
    hRU (e.symm x) hposU
  change 0 < leastCurvatureOperatorEigenvalueAt (U.base.metric T) (e.symm x)
    (metricAlgebraicCurvatureTensorAt (U.base.metric T) (e.symm x)) at hp
  rw [heigen, e.apply_symm_apply] at hp
  exact hp

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
