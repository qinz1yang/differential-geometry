module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureBound
public import DifferentialGeometry.Analysis.Calculus.Derivative.LeftEndpoint
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.NhdsWithin
import all Mathlib.Topology.Order.OrderClosed

open DifferentialGeometry.Topology.ThreeManifold.EventData

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem riemannianBallOf_subset_riemannianClosedBallOf_of_inner_le_mul
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (hgh : ∀ x v, h.inner x v v ≤ c * g.inner x v v) (p : M) (r : ℝ) :
    riemannianBallOf (I := I) g p r ⊆
      riemannianClosedBallOf (I := I) h p (Real.sqrt c * r) := by
  intro y hy
  simp only [riemannianClosedBallOf, riemannianBallOf, Set.mem_ofPred_eq] at hy ⊢
  calc riemannianEDistOf (I := I) h p y
      ≤ ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf (I := I) g p y :=
        edistOf_le_of_quad g h hc hgh p y
    _ ≤ ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal r :=
        mul_le_mul_right hy.le _
    _ = ENNReal.ofReal (Real.sqrt c * r) :=
        (ENNReal.ofReal_mul (Real.sqrt_nonneg c)).symm

private theorem riemannianBallOf_subset_of_mul_inner_le
    (g h : SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c)
    (hgh : ∀ x v, c * g.inner x v v ≤ h.inner x v v) (p : M) (r : ℝ) :
    riemannianBallOf (I := I) h p (Real.sqrt c * r) ⊆
      riemannianBallOf (I := I) g p r := by
  intro y hy
  simp only [riemannianBallOf, Set.mem_ofPred_eq] at hy ⊢
  have hle := le_edistOf_of_quad g h hc hgh p y
  have hlt : ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf (I := I) g p y <
      ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal r := by
    refine lt_of_le_of_lt hle ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
    exact hy
  have hc0 : ENNReal.ofReal (Real.sqrt c) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hc))
  have htop : ENNReal.ofReal (Real.sqrt c) ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_lt_mul_iff_right hc0 htop).mp hlt

end DifferentialGeometry

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem standardCapShift_gt_neg_three : -3 < standardCapShift := by
  have hpi : 0 < Real.pi / Real.sqrt 2 :=
    div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
  rw [standardCapShift]
  linarith

private theorem standardCapShift_lt_four : standardCapShift < 4 := by
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hpi : Real.pi / Real.sqrt 2 ≤ Real.pi := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))]
    nlinarith [Real.pi_pos]
  rw [standardCapShift]
  linarith [Real.pi_lt_four]

theorem standardCapClosedCore_eq_riemannianClosedBallOf :
    DifferentialGeometry.Geometry.Neck.StaticCap.standardCapClosedCore = riemannianClosedBallOf DifferentialGeometry.Geometry.Neck.standardCapMetric 0 DifferentialGeometry.Geometry.Neck.standardCapL := by
  have hL : 0 < DifferentialGeometry.Geometry.Neck.standardCapL := by
    have hpi : 0 < Real.pi / Real.sqrt 2 :=
      div_pos Real.pi_pos (Real.sqrt_pos.2 (by norm_num))
    rw [DifferentialGeometry.Geometry.Neck.standardCapL, standardCapShift]
    linarith
  ext y
  rw [DifferentialGeometry.Geometry.Neck.StaticCap.standardCapClosedCore, Metric.mem_closedBall, riemannianClosedBallOf, Set.mem_ofPred_eq,
    DifferentialGeometry.Geometry.Neck.standardCap_edist_zero]
  simp only [dist_eq_norm, sub_zero]
  exact (ENNReal.ofReal_le_ofReal_iff hL.le).symm

theorem riemannianBallOf_standardCapMetric {r : ℝ} (hr : 0 < r) :
    riemannianBallOf DifferentialGeometry.Geometry.Neck.standardCapMetric 0 r = Metric.ball (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) r := by
  ext y
  rw [riemannianBallOf, Set.mem_ofPred_eq, Metric.mem_ball, DifferentialGeometry.Geometry.Neck.standardCap_edist_zero]
  simp only [dist_eq_norm, sub_zero]
  exact ENNReal.ofReal_lt_ofReal_iff hr

theorem riemannianBallOf_sandwich_of_quadratic_close
    (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) {ε R s : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 200) (hR₁ : 1 ≤ R) (hR₂ : R ≤ 200) (hs : 0 < s)
    (hupper : ∀ x v, h.inner x v v ≤ (1 + ε) * DifferentialGeometry.Geometry.Neck.standardCapMetric.inner x v v)
    (hlower : ∀ x v, (1 - ε) * DifferentialGeometry.Geometry.Neck.standardCapMetric.inner x v v ≤ h.inner x v v)
    (p : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    riemannianBallOf h p ((R - 1) * s) ⊆ riemannianBallOf DifferentialGeometry.Geometry.Neck.standardCapMetric p (R * s) ∧
      riemannianBallOf DifferentialGeometry.Geometry.Neck.standardCapMetric p (R * s) ⊆
        riemannianClosedBallOf h p ((R + 1) * s) := by
  have hc₁ : (0 : ℝ) < 1 - ε :=
    sub_pos.mpr (lt_trans hε (by norm_num))
  have hc₂ : (0 : ℝ) < 1 + ε := add_pos_of_pos_of_nonneg zero_lt_one hε0
  have hlow : (R - 1) * s ≤ Real.sqrt (1 - ε) * (R * s) := by
    have hbase : R - 1 ≤ Real.sqrt (1 - ε) * R := by
      have h1 : 0 ≤ 1 - ε := by linarith
      have h2 : 1 - ε ≤ 1 := by linarith
      have hR0 : 0 ≤ R := by linarith
      have hsqrt : 1 - ε ≤ Real.sqrt (1 - ε) := Real.le_sqrt_of_sq_le (by nlinarith)
      have hmul : (1 - ε) * R ≤ Real.sqrt (1 - ε) * R := mul_le_mul_of_nonneg_right hsqrt hR0
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbase hs.le
  have hup : Real.sqrt (1 + ε) * (R * s) ≤ (R + 1) * s := by
    have hbase : Real.sqrt (1 + ε) * R ≤ R + 1 := by
      have hR0 : 0 ≤ R := by linarith
      have hsqrt : Real.sqrt (1 + ε) ≤ 1 + ε := by
        rw [Real.sqrt_le_iff]
        exact ⟨by linarith, by nlinarith⟩
      have hmul : Real.sqrt (1 + ε) * R ≤ (1 + ε) * R := mul_le_mul_of_nonneg_right hsqrt hR0
      nlinarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbase hs.le
  exact ⟨Set.Subset.trans (riemannianBallOf_mono (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) h p hlow)
      (riemannianBallOf_subset_of_mul_inner_le (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        DifferentialGeometry.Geometry.Neck.standardCapMetric h hc₁ hlower p (R * s)),
    Set.Subset.trans
      (riemannianBallOf_subset_riemannianClosedBallOf_of_inner_le_mul (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        DifferentialGeometry.Geometry.Neck.standardCapMetric h hc₂ hupper p (R * s))
      (riemannianClosedBallOf_mono (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) h p hup)⟩

theorem standardCapBall_sandwich_of_quadratic_close
    (h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) {ε s : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 200) (hs : 0 < s)
    (hupper : ∀ x v, h.inner x v v ≤ (1 + ε) * DifferentialGeometry.Geometry.Neck.standardCapMetric.inner x v v)
    (hlower : ∀ x v, (1 - ε) * DifferentialGeometry.Geometry.Neck.standardCapMetric.inner x v v ≤ h.inner x v v)
    (p : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :
    riemannianBallOf h p ((standardCapShift + 3) * s) ⊆
        riemannianBallOf DifferentialGeometry.Geometry.Neck.standardCapMetric p ((standardCapShift + 4) * s) ∧
      riemannianBallOf DifferentialGeometry.Geometry.Neck.standardCapMetric p ((standardCapShift + 4) * s) ⊆
        riemannianClosedBallOf h p ((standardCapShift + 5) * s) := by
  have h1 := standardCapShift_gt_neg_three
  have h2 := standardCapShift_lt_four
  have hmain := riemannianBallOf_sandwich_of_quadratic_close (R := standardCapShift + 4) h hε0 hε
    (by linarith) (by linarith) hs hupper hlower p
  simpa only [show standardCapShift + 4 - 1 = standardCapShift + 3 from by ring,
    show standardCapShift + 4 + 1 = standardCapShift + 5 from by ring] using hmain

namespace OrientedThreeStage

variable {P : OrientedThreeStage.{u}}

namespace IncomingSlab

variable {a s : ℝ} (G : P.IncomingSlab a s)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.continuousOn_riemannNorm :
    ContinuousOn (fun q : ℝ × P.Carrier =>
      Real.sqrt (normSq0S (G.flow.metric q.1) q.2 4 (G.flow.rm04 q.1 q.2)))
      (Ico a s ×ˢ univ) :=
  (P.tensorFamily_normSq_continuousOn G.equation.smoothMetric.metricTensor_cont
    G.equation.rm04Cont).sqrt

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.continuousOn_riemannNorm_apply (x : P.Carrier) :
    ContinuousOn (fun t : ℝ => G.riemannNorm t x) (Ico a s) := by
  have hpair : ContinuousOn (fun t : ℝ => (t, x)) (Ico a s) :=
    continuousOn_id.prodMk continuousOn_const
  have hmaps : MapsTo (fun t : ℝ => (t, x)) (Ico a s) (Ico a s ×ˢ (univ : Set P.Carrier)) :=
    fun _ ht => ⟨ht, mem_univ x⟩
  have hcomp := (G.continuousOn_riemannNorm).comp hpair hmaps
  simpa [OrientedThreeStage.IncomingSlab.riemannNorm, Function.comp_def] using hcomp

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.continuousOn_ricciAt (x : P.Carrier) (X Y : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    ContinuousOn (fun t => G.flow.ricciAt t x (vec2 X Y)) (Ico a s) := by
  have heval := DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet.eval_continuous
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (s := 2) G.equation.ricciCont
    (P := Ico a s) (τ := fun t => t.1) (b := fun _ => x)
    continuous_subtype_val (fun t => t.2) continuous_const
    (v := fun i _ => vec2 X Y i) (fun _ => continuous_const)
  rw [continuousOn_iff_continuous_domRestrict]
  exact heval

end IncomingSlab

private theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.hasDerivWithinAt_of_continuousOn_Ico
    {a s : ℝ} (has : a < s) {f F : ℝ → ℝ}
    (hf : ContinuousOn f (Ico a s)) (hF : ContinuousOn F (Ico a s))
    (hderiv : ∀ t ∈ Ioo a s, HasDerivWithinAt f (F t) (Ico a s) t) :
    HasDerivWithinAt f (F a) (Ici a) a := by
  have hmem : Ico a s ∈ 𝓝[Ici a] a := by
    have h : Ici a ∩ Iio s ∈ 𝓝[Ici a] a :=
      inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds has)
    rwa [show Ici a ∩ Iio s = Ico a s by ext x; simp [Ico]] at h
  exact DifferentialGeometry.Analysis.hasDerivWithinAt_Ici_of_continuousWithinAt has
    ((hf.continuousWithinAt ⟨le_rfl, has⟩).mono_of_mem_nhdsWithin hmem)
    ((hF.continuousWithinAt ⟨le_rfl, has⟩).mono_of_mem_nhdsWithin hmem)
    (fun t ht => (hderiv t ht).mono Ioo_subset_Ico_self)

namespace IncomingSlab

variable {a s : ℝ} (G : P.IncomingSlab a s)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.hasDerivWithinAt_inner_at_start (x : P.Carrier) (X Y : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    HasDerivWithinAt (fun t => (G.flow.metric t).inner x X Y)
      (-2 * G.flow.ricciAt a x (vec2 X Y)) (Ici a) a := by
  refine OrientedThreeStage.hasDerivWithinAt_of_continuousOn_Ico
    (f := fun t : ℝ => (G.flow.metric t).inner x X Y)
    (F := fun t : ℝ => -2 * G.flow.ricciAt t x (vec2 X Y)) G.lt ?_ ?_ ?_
  · have h : ContinuousOn (fun t : ℝ => (G.flow.metric t).inner x X Y) (Ico a s) :=
      G.equation.smoothMetric.coeff_cont x X Y
    exact h
  · exact continuousOn_const.mul (G.continuousOn_ricciAt x X Y)
  · intro t ht
    exact G.equation.equation ⟨t, ht⟩ x X Y

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.not_exists_closedSlab_of_singularEndpoint (h : G.SingularEndpoint) :
    ¬ ∃ H : P.ClosedSlab a s, H.flow = G.flow := by
  rintro ⟨H, hbase⟩
  obtain ⟨K, hK, hbound⟩ := H.curvature_bound P
  refine G.terminalRegularRegion_ne_univ_of_singularEndpoint h ?_
  apply eq_univ_of_forall
  intro x
  refine ⟨univ, isOpen_univ, mem_univ x, a, ⟨le_rfl, G.lt⟩, K, hK, ?_⟩
  intro y _ t ht
  have hy := hbound t ⟨ht.1, ht.2.le⟩ y
  simpa only [OrientedThreeStage.IncomingSlab.riemannNorm, ← hbase] using hy

end IncomingSlab

end OrientedThreeStage

end DifferentialGeometry.RicciFlow.Surgery.Topology
