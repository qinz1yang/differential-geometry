module

public import DifferentialGeometry.Topology.Manifold.BallChartTransport
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

noncomputable section
open Set Metric Manifold Filter
open scoped ContDiff Manifold Topology Pointwise

namespace DifferentialGeometry.Topology

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem exists_pos_forall_image_smul_closedBall_subset (c : BallChart 3 (𝓡 3) M)
    {V : Set M} (hV : V ∈ 𝓝 (c.chart (0 : (EuclideanSpace ℝ (Fin 3))))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, 0 < a → a < ε →
      c.chart '' (a • Metric.closedBall (0 : (EuclideanSpace ℝ (Fin 3))) 2) ⊆ V := by
  have h0 : (0 : (EuclideanSpace ℝ (Fin 3))) ∈ c.chart.source :=
    c.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hcont : ContinuousAt (c.chart : (EuclideanSpace ℝ (Fin 3)) → M) 0 :=
    (c.chart.contMDiffOn_toFun.continuousOn.continuousAt
      (c.chart.open_source.mem_nhds h0))
  obtain ⟨ε₀, hε₀, hε₀V⟩ := Metric.mem_nhds_iff.mp (hcont hV)
  refine ⟨ε₀ / 4, by linarith, fun a ha0 ha => ?_⟩
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hx
  refine hε₀V ?_
  rw [mem_ball, dist_eq_norm, sub_zero]
  have hz' : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
  have hnorm : ‖a • z‖ = a * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha0]
  rw [hnorm]
  nlinarith

namespace Manifold

def scaleDiffeomorphBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) (ha : a ≠ 0) : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ :=
  (LinearEquiv.smulOfNeZero ℝ E a ha).toContinuousLinearEquiv.toDiffeomorph

theorem scaleDiffeomorphBy_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : ℝ) (ha : a ≠ 0) (x : E) : scaleDiffeomorphBy a ha x = a • x := rfl

def scaleDiffeomorph (a : ℝ) (ha : a ≠ 0) : Diffeomorph 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ :=
  scaleDiffeomorphBy a ha

theorem scaleDiffeomorph_eq_scaleDiffeomorphBy (a : ℝ) (ha : a ≠ 0) :
    scaleDiffeomorph a ha = scaleDiffeomorphBy a ha := rfl

theorem scaleDiffeomorph_apply (a : ℝ) (ha : a ≠ 0) (x : (EuclideanSpace ℝ (Fin 3))) :
    scaleDiffeomorph a ha x = a • x := rfl

theorem scaleDiffeomorph_toPartialDiffeomorph_apply (a : ℝ) (ha : a ≠ 0) (x : (EuclideanSpace ℝ (Fin 3))) :
    (scaleDiffeomorph a ha).toPartialDiffeomorph x = a • x := by
  change scaleDiffeomorph a ha x = a • x
  rw [scaleDiffeomorph_apply]

end Manifold

namespace BallChart

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem scale_apply (c : BallChart 3 (𝓡 3) M) (a : ℝ) (ha : 0 < a) (x : (EuclideanSpace ℝ (Fin 3))) :
    ((DifferentialGeometry.Topology.Manifold.scaleDiffeomorph a (ne_of_gt ha)).toPartialDiffeomorph.trans c.chart : (EuclideanSpace ℝ (Fin 3)) → M)
        x = c.chart (a • x) := by
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_apply]
  simp only [PartialDiffeomorph.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv]
  rw [DifferentialGeometry.Topology.Manifold.scaleDiffeomorph_toPartialDiffeomorph_apply]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem scale_target (c : BallChart 3 (𝓡 3) M) (a : ℝ) (ha : 0 < a) :
    ((DifferentialGeometry.Topology.Manifold.scaleDiffeomorph a (ne_of_gt ha)).toPartialDiffeomorph.trans c.chart).target
      = c.chart.target := by
  change ((DifferentialGeometry.Topology.Manifold.scaleDiffeomorph a (ne_of_gt ha)).toPartialDiffeomorph.toOpenPartialHomeomorph.trans
    c.chart.toOpenPartialHomeomorph).target = c.chart.target
  rw [OpenPartialHomeomorph.trans_target]
  have htarget : (DifferentialGeometry.Topology.Manifold.scaleDiffeomorph a (ne_of_gt ha)).toPartialDiffeomorph.toOpenPartialHomeomorph.target
      = Set.univ := rfl
  rw [htarget, Set.preimage_univ, Set.inter_univ]
  rfl

def scaleBy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {n : ℕ}
    (c : BallChart n I N) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    BallChart n I N where
  chart := (DifferentialGeometry.Topology.Manifold.scaleDiffeomorphBy a (ne_of_gt ha)).toPartialDiffeomorph.trans c.chart
  closedBall_subset_source := by
    intro x hx
    change x ∈ ((DifferentialGeometry.Topology.Manifold.scaleDiffeomorphBy a (ne_of_gt ha)).toPartialDiffeomorph.toOpenPartialHomeomorph.trans
      c.chart.toOpenPartialHomeomorph).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨Set.mem_univ _, ?_⟩
    refine c.closedBall_subset_source ?_
    change dist (a • x) 0 ≤ 2
    rw [dist_eq_norm, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have hx2 : ‖x‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    nlinarith

theorem scaleBy_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {n : ℕ}
    (c : BallChart n I N) (a : ℝ) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) :
    ((DifferentialGeometry.Topology.Manifold.scaleDiffeomorphBy a (ne_of_gt ha)).toPartialDiffeomorph.trans c.chart :
        EuclideanSpace ℝ (Fin n) → N) x = c.chart (a • x) := by
  rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
    PartialEquiv.trans_apply]
  simp only [PartialDiffeomorph.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv]
  change c.chart (DifferentialGeometry.Topology.Manifold.scaleDiffeomorphBy a (ne_of_gt ha) x) = c.chart (a • x)
  rw [DifferentialGeometry.Topology.Manifold.scaleDiffeomorphBy_apply]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
def scale (c : BallChart 3 (𝓡 3) M) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    BallChart 3 (𝓡 3) M :=
  scaleBy c a ha ha1

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem scale_eq_scaleBy (c : BallChart 3 (𝓡 3) M) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    scale c a ha ha1 = scaleBy c a ha ha1 := rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem scale_apply' (c : BallChart 3 (𝓡 3) M) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (x : (EuclideanSpace ℝ (Fin 3))) :
    (c.scale a ha ha1).chart x = c.chart (a • x) := by
  rw [scale_eq_scaleBy]
  exact scaleBy_apply c a ha x

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem scale_target' (c : BallChart 3 (𝓡 3) M) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    (c.scale a ha ha1).chart.target = c.chart.target :=
  scale_target c a ha

end BallChart

omit [IsManifold (𝓡 3) ∞ M] in
theorem ballChartTransport_scale (c : BallChart 3 (𝓡 3) M) (a : ℝ) (ha : 0 < a)
    (ha1 : a ≤ 1) : Manifold.BallChartTransport c (c.scale a ha ha1) := by
  obtain ⟨J, -, -, -, hJ, -⟩ :=
    Manifold.exists_diffeomorphs_contracting_embedded_closedBall c.chart (r := 2) (by norm_num)
      c.closedBall_subset_source (V := Set.univ) isOpen_univ (subset_univ _)
  refine ⟨J (-Real.log a), fun x hx => ?_⟩
  rw [BallChart.scale_apply', hJ (-Real.log a) x (by linarith [Real.log_nonpos ha.le ha1]) hx]
  congr 1
  rw [neg_neg, Real.exp_log ha]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [T2Space X]

omit [T2Space X] in
theorem exists_pos_image_ball_subset (c : BallChart 3 (𝓡 3) X) {V : Set X}
    (hV : V ∈ 𝓝 (c.chart (0 : (EuclideanSpace ℝ (Fin 3))))) :
    ∃ ρ : ℝ, 0 < ρ ∧ c.chart '' Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) ρ ⊆ V := by
  have h0 : (0 : (EuclideanSpace ℝ (Fin 3))) ∈ c.chart.source :=
    c.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))
  have hcont : ContinuousAt (c.chart : (EuclideanSpace ℝ (Fin 3)) → X) 0 :=
    (c.chart.contMDiffOn_toFun.continuousOn.continuousAt
      (c.chart.open_source.mem_nhds h0))
  obtain ⟨ε₀, hε₀, hε₀V⟩ := Metric.mem_nhds_iff.mp (hcont hV)
  refine ⟨ε₀ / 2, by linarith, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  refine hε₀V ?_
  rw [mem_ball, dist_eq_norm, sub_zero]
  rw [mem_ball, dist_eq_norm, sub_zero] at hx
  linarith

omit [T2Space X] in
theorem extendChartById_chartSymm_of_target (c : BallChart 3 (𝓡 3) X) (f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
    {y : X} (hy : y ∈ c.chart.target) :
    Manifold.extendChartById c.chart.symm.toOpenPartialHomeomorph f y
      = c.chart (f (c.chart.symm y)) := by
  rw [Manifold.extendChartById]
  have hsrc : y ∈ c.chart.symm.toOpenPartialHomeomorph.source := hy
  rw [ite_eq_left hsrc]
  rfl

theorem exists_diffeomorph_eqOn_of_modelDiffeomorph (c c' : BallChart 3 (𝓡 3) X)
    {D : Diffeomorph 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞} {K S : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hKt : K ⊆ c'.chart.source)
    (hfix : ∀ z, z ∉ K → D z = z ∧ D.symm z = z)
    (hover : ∀ x ∈ S, c.chart x ∈ c'.chart.target)
    (hact : ∀ x ∈ S, D (c'.chart.symm (c.chart x)) = x) :
    ∃ Φ : Diffeomorph (𝓡 3) (𝓡 3) X X ∞, ∀ x ∈ S, Φ (c.chart x) = c'.chart x := by
  obtain ⟨J, -, -, hJe, -, -, -⟩ :=
    Manifold.exists_diffeomorph_extension_of_partial_chart_family
      (P := Unit) c'.chart.symm.toOpenPartialHomeomorph
      c'.chart.contMDiffOn_invFun c'.chart.contMDiffOn_toFun
      (fun _ : Unit => D)
      (D.contDiff.comp contDiff_snd) ((D.symm).contDiff.comp contDiff_snd)
      hK hKt (fun _ z hz => hfix z hz)
  refine ⟨J (), fun x hx => ?_⟩
  rw [(hJe () (c.chart x)).1, extendChartById_chartSymm_of_target c' D (hover x hx),
    hact x hx]

theorem exists_pos_image_ball_subset_of_continuousAt {f : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} (hf : ContinuousAt f 0)
    (hf0 : f 0 = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ f '' Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) ρ ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin 3))) δ := by
  have hpre : f ⁻¹' Metric.ball (f 0) δ ∈ 𝓝 (0 : (EuclideanSpace ℝ (Fin 3))) :=
    hf (Metric.ball_mem_nhds (f 0) hδ)
  rw [hf0] at hpre
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨ρ, hρ, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact hρsub hx

end DifferentialGeometry.Topology
