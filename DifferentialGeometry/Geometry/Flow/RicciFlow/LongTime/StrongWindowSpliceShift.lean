module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.IntrinsicTimeJetConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ShrinkingCylinder
public import Mathlib.Algebra.Module.Torsion.Prod
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckStability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindowSpliceCyl
public import DifferentialGeometry.Geometry.Neck.SpatialNeck
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.SuccPred.Nat
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology BigOperators
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

theorem exists_background_close_of_cyl2_close (ε : ℝ) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε))
      (s e c : ℝ), s ∈ Icc (-1 : ℝ) 0 → |e| < η → |c - 1| < η →
      (∀ q ≤ p, ∀ x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε,
        metricDerivNorm q g ((cyl2 (s + e) c).restrictOpen (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε))
          ((cyl2 (s + e) c).restrictOpen (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε)) x < η) →
      ∀ q ≤ p, ∀ x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε,
        metricDerivNorm q g (strongNeckBackgroundMetric ε s) (strongNeckBackgroundMetric ε 0) x
          < δ := by
  let U := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε
  obtain ⟨D, hD, hRC⟩ := exists_cyl2_reference_bound ε p
  let Kc : Set DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder := univ ×ˢ Icc (-(ε⁻¹ + 1)) (ε⁻¹ + 1)
  have hKc : IsCompact Kc := isCompact_univ.prod isCompact_Icc
  have hUK (x : U) : x.val ∈ Kc := by
    have hx := x.2
    change -ε⁻¹ - 1 < x.val.2 ∧ x.val.2 < ε⁻¹ + 1 at hx
    exact ⟨mem_univ _, by linarith [hx.1], by linarith [hx.2]⟩
  have hshift (q : ℕ) := exists_cyl2_shift_small q hKc (half_pos hδ)
  choose η₂ hη₂ hsm using hshift
  let ηs : ℝ := (Finset.range (p + 1)).inf' ⟨0, by simp⟩ η₂
  have hηs : 0 < ηs := (Finset.lt_inf'_iff _).mpr fun q _ => hη₂ q
  let η₁ : ℝ := δ / (2 * (D + 1) * ((p : ℝ) + 1))
  have hη₁ : 0 < η₁ := by positivity
  refine ⟨min (1 / 2) (min ηs η₁), by positivity, ?_⟩
  intro g s e c hs he hc hclose q hq x
  have hmin1 : min (1 / 2) (min ηs η₁) ≤ 1 / 2 := min_le_left _ _
  have hmin2 : min (1 / 2) (min ηs η₁) ≤ ηs := (min_le_right _ _).trans (min_le_left _ _)
  have hmin3 : min (1 / 2) (min ηs η₁) ≤ η₁ := (min_le_right _ _).trans (min_le_right _ _)
  have he' := abs_lt.mp (he.trans_le hmin1)
  have hc' := abs_lt.mp (hc.trans_le hmin1)
  have ha : (s + e, c) ∈ cylBox :=
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith, by linarith⟩⟩
  have hb : ((s, 1) : ℝ × ℝ) ∈ cylBox :=
    ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by norm_num, by norm_num⟩⟩
  have h0 : ((0, 1) : ℝ × ℝ) ∈ cylBox :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  rw [strongNeckBackgroundMetric_eq_cylFam ε s hs.2,
    strongNeckBackgroundMetric_eq_cylFam ε 0 le_rfl,
    ← cyl2_one (show s < 1 by linarith [hs.2]), ← cyl2_one (show (0 : ℝ) < 1 by norm_num)]
  have htri := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_triangle q g ((cyl2 (s + e) c).restrictOpen U)
    ((cyl2 s 1).restrictOpen U) ((cyl2 0 1).restrictOpen U) x
  have h1 : metricDerivNorm q g ((cyl2 (s + e) c).restrictOpen U)
      ((cyl2 0 1).restrictOpen U) x < δ / 2 := by
    have hrc := hRC (s + e, c) ha (0, 1) h0 g ((cyl2 (s + e) c).restrictOpen U) q hq x
    have hsum : (∑ k ∈ Finset.range (p + 1), metricDerivNorm k g
        ((cyl2 (s + e) c).restrictOpen U) ((cyl2 (s + e) c).restrictOpen U) x) ≤
        ((p : ℝ) + 1) * min (1 / 2) (min ηs η₁) := by
      calc _ ≤ ∑ _k ∈ Finset.range (p + 1), min (1 / 2) (min ηs η₁) :=
            Finset.sum_le_sum fun k hk =>
              (hclose k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) x).le
        _ = ((p : ℝ) + 1) * min (1 / 2) (min ηs η₁) := by simp
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    calc _ ≤ D * (((p : ℝ) + 1) * min (1 / 2) (min ηs η₁)) :=
          hrc.trans (mul_le_mul_of_nonneg_left hsum hD)
      _ ≤ D * (((p : ℝ) + 1) * η₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin3 hp1.le) hD
      _ < δ / 2 := by
          dsimp only [η₁]
          rw [← mul_assoc, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_pos hδ hp1]
  have h2 : metricDerivNorm q ((cyl2 (s + e) c).restrictOpen U)
      ((cyl2 s 1).restrictOpen U) ((cyl2 0 1).restrictOpen U) x < δ / 2 := by
    rw [DerivativeNorm.Restriction.metricDerivNorm_restrictOpen]
    have hηq : ηs ≤ η₂ q := Finset.inf'_le _ (Finset.mem_range.mpr (by omega))
    refine hsm q (s + e, c) (s, 1) (0, 1) ha hb h0 ?_ ?_ x.val (hUK x)
    · change |s + e - s| < η₂ q
      rw [add_sub_cancel_left]
      exact (he.trans_le hmin2).trans_le hηq
    · exact (hc.trans_le hmin2).trans_le hηq
  linarith

universe u

theorem exists_strongNeck_of_cyl2_close {ε μ : ℝ} (hε : 0 < ε) (hε11 : ε < 1 / 11)
    (hμ : 0 < μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ p : ℕ, ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)), IsSolutionOn S D →
      ∀ (t : ℝ) (yStar : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckSphere) (f : C(DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε, M))
        (hf : _root_.Manifold.IsSmoothEmbedding DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f) (x₀ : M),
        f (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckCentralPoint ε hε yStar) = x₀ → ∀ hQ : 0 < S.scalar t x₀,
      Icc (t - (1 + μ) * (S.scalar t x₀)⁻¹) t ⊆ D.carrier →
      Ioo (t - (1 + μ) * (S.scalar t x₀)⁻¹) t ⊆ D.regular →
      ∀ e c : ℝ → ℝ, (∀ s ∈ Icc (-1 : ℝ) 0, |e s| < δ ∧ |c s - 1| < δ) →
      (∀ s ∈ Icc (-1 : ℝ) 0, ∀ q ≤ p, ∀ x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε,
        metricDerivNorm q (strongNeckNormalizedMetric S x₀ t hQ hf s)
          ((cyl2 (s + e s) (c s)).restrictOpen (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε))
          ((cyl2 (s + e s) (c s)).restrictOpen (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε)) x < δ) →
      Nonempty (StrongNeck S D ε x₀ t) := by
  obtain ⟨δb, hδb, pb, hwrap⟩ :=
    DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.exists_strongNeck_of_uniform_close.{u}
      hε hε11 hμ
  obtain ⟨η, hη, hcomb⟩ := exists_background_close_of_cyl2_close ε pb hδb
  refine ⟨η, hη, pb, ?_⟩
  intro M _ _ _ _ _ D S hS t yStar f hf x₀ hx₀ hQ hwin hreg e c hec hclose
  exact hwrap S hS t yStar f hf x₀ hx₀ hQ hwin hreg fun s hs q hq x =>
    hcomb _ s (e s) (c s) hs (hec s hs).1 (hec s hs).2 (fun q' hq' x' => hclose s hs q' hq' x')
      q hq x

end DifferentialGeometry.RicciFlow.LongTime
