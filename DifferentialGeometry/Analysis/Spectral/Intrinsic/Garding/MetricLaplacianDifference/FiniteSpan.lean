module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.Measurability
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem lapDiff_short_time_uniform_bound_core_apply
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ ρ : Real, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (T : D.RegularTime), (T : Real) ∈ Set.Icc a b →
        ∀ h : Real, 0 < h → h ≤ ρ → a ≤ (T : Real) - h →
          (∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular) ∧
          ContinuousOn
            (fun s : Real ↦ lapDiff (I := I) (M := M) g_fam T s)
            (Set.Icc (0 : Real) h) ∧
          ∃ C2 : NNReal,
            (∀ s ∈ Set.Icc (0 : Real) h,
              ‖lapDiff (I := I) (M := M) g_fam T s‖ ≤ (C2 : Real)) ∧
            ∀ s ∈ Set.Icc (0 : Real) h,
              ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
                tensorHsZeroEquivL2 (I := I) (M := M)
                    (tensorResolventL2_isCompactOperator
                      (I := I) (M := M) (g_fam (T : Real)) 0 0)
                    (lapDiff (I := I) (M := M) g_fam T s v.1) =
                  lapDiffCore (I := I) (M := M) (g_fam (T : Real))
                    (g_fam ((T : Real) - s)) v := by
  classical
  let d : Real := Module.finrank Real E
  have hd : 0 < d := by
    dsimp only [d]
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E))
  let ε : Real := 1 / (2 * d)
  have hε : 0 < ε := by
    dsimp only [ε]
    positivity
  obtain ⟨ρ₀, hρ₀, hmetric⟩ :=
    CheegerGromovCompactness.metric_c1_span (I := I) g_fam hG hab hε
  let ρ : Real := min 1 ρ₀
  have hρ : 0 < ρ := lt_min zero_lt_one hρ₀
  have hρone : ρ ≤ 1 := min_le_left _ _
  have hρle : ρ ≤ ρ₀ := min_le_right _ _
  refine ⟨ρ, hρ, hρone, ?_⟩
  intro T hT h hh hhρ hleft
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
        TensorL2 0 0 (g_fam (T : Real))) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 2 →L[Real]
        TensorHs (I := I) (M := M) (g_fam (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hvar (s : Real) (hs : s ∈ Set.Icc (0 : Real) h) :
      (T : Real) - s ∈ Set.Icc a b := by
    constructor <;> linarith [hs.1, hs.2, hT.1, hT.2]
  have hdist (s : Real) (hs : s ∈ Set.Icc (0 : Real) h) :
      |((T : Real) - s) - (T : Real)| ≤ ρ₀ := by
    rw [show ((T : Real) - s) - (T : Real) = -s by ring, abs_neg,
      abs_of_nonneg hs.1]
    exact hs.2.trans (hhρ.trans hρle)
  have hmod (s : Real) (hs : s ∈ Set.Icc (0 : Real) h) :
      CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
          (g_fam ((T : Real) - s))
          (g_fam (T : Real)) (g_fam (T : Real)) ≤ ε :=
    hmetric (T : Real) hT (T - s) (hvar s hs) (hdist s hs)
  have hsmall (s : Real) (hs : s ∈ Set.Icc (0 : Real) h) :
      (Module.finrank Real E : Real) *
          CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
            (g_fam ((T : Real) - s))
            (g_fam (T : Real)) (g_fam (T : Real)) ≤
        (1 / 2 : Real) := by
    calc
      (Module.finrank Real E : Real) *
          CheegerGromovCompactness.metricDerivNormSupOn (I := I) Set.univ 1
            (g_fam ((T : Real) - s))
            (g_fam (T : Real)) (g_fam (T : Real)) ≤
          d * ε := by
            simpa only [d] using mul_le_mul_of_nonneg_left (hmod s hs) hd.le
      _ = 1 / 2 := by
        dsimp only [ε]
        field_simp [ne_of_gt hd]
  have hreg : ∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular := by
    intro s hs
    exact hab (hvar s hs)
  have hA2cont : ContinuousOn
      (fun s : Real ↦ lapDiffL2 (I := I) (M := M) g_fam T s)
      (Set.Icc (0 : Real) h) :=
    lapDiffL2_continuousOn (I := I) (M := M) g_fam hG T hreg hsmall
  have hA20cont : ContinuousOn
      (fun s : Real ↦ lapDiff (I := I) (M := M) g_fam T s)
      (Set.Icc (0 : Real) h) :=
    lapDiff_continuousOn_of_lapDiffL2 (I := I) (M := M) g_fam T hA2cont
  have hnorm : ContinuousOn
      (fun s : Real ↦ ‖lapDiff (I := I) (M := M) g_fam T s‖)
      (Set.Icc (0 : Real) h) :=
    continuous_norm.comp_continuousOn hA20cont
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  let C2 : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hbound : ∀ s ∈ Set.Icc (0 : Real) h,
      ‖lapDiff (I := I) (M := M) g_fam T s‖ ≤ (C2 : Real) := by
    intro s hs
    change ‖lapDiff (I := I) (M := M) g_fam T s‖ ≤ max C 0
    exact (hC ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  have hcore : ∀ s ∈ Set.Icc (0 : Real) h,
      ∀ v : ScalarH2Core (I := I) (M := M) (g_fam (T : Real)),
        tensorHsZeroEquivL2 (I := I) (M := M)
            (tensorResolventL2_isCompactOperator
              (I := I) (M := M) (g_fam (T : Real)) 0 0)
            (lapDiff (I := I) (M := M) g_fam T s v.1) =
          lapDiffCore (I := I) (M := M) (g_fam (T : Real))
            (g_fam ((T : Real) - s)) v := by
    intro s hs v
    rw [lapDiff_apply, LinearIsometryEquiv.apply_symm_apply]
    simpa only [lapDiffL2] using
      lapDiffOp_apply_scalarH2Core (I := I) (M := M)
        (g_fam (T : Real)) (g_fam ((T : Real) - s)) v (hsmall s hs)
  exact ⟨hreg, hA20cont, C2, hbound, hcore⟩

end DifferentialGeometry.Analysis.Spectral

end
