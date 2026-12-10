module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.Existence
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Module.Connected
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.IntermediateValue
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.VectorBundle.Constructions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Manifold Function
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Geodesic.Equation

namespace DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder

section CompleteGeodesics

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private def lineEval
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (u : MetricUnitTangent g) (t : ℝ) : M :=
  intrinsicGeodesic g hEnorm (MetricUnitTangent.base u) (MetricUnitTangent.vec u) t

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem line_scale_initial_continuous :
    Continuous (fun z : TangentBundle I M × ℝ ↦
      (⟨z.1.proj, z.2 • z.1.snd⟩ : TangentBundle I M)) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hdata := (FiberBundle.continuousAt_totalSpace E
    (fun w : TangentBundle I M × ℝ ↦ w.1)).mp
      (continuous_fst.continuousAt : ContinuousAt
        (fun w : TangentBundle I M × ℝ ↦ w.1) z)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hdata.1, ?_⟩
  let e := trivializationAt E (TangentSpace I) z.1.proj
  have hbase : ∀ᶠ w : TangentBundle I M × ℝ in 𝓝 z, w.1.proj ∈ e.baseSet :=
    hdata.1.preimage_mem_nhds (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) z.1.proj))
  have hscaled : ContinuousAt
      (fun w : TangentBundle I M × ℝ ↦ w.2 • (e w.1).2) z :=
    continuous_snd.continuousAt.smul hdata.2
  apply hscaled.congr_of_eventuallyEq
  filter_upwards [hbase] with w hw
  exact (e.linear ℝ hw).map_smul w.2 w.1.snd

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem line_eval_continuous
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) :
    Continuous (fun z : MetricUnitTangent g × ℝ ↦ lineEval g hEnorm z.1 z.2) := by
  have hlaunch : Continuous (fun z : MetricUnitTangent g × ℝ ↦
      ((z.1.val, z.2) : TangentBundle I M × ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hexp := (Exponential.Intrinsic.intrinsicExp_smooth g hEnorm).continuous.comp
    (line_scale_initial_continuous (I := I) (M := M) |>.comp hlaunch)
  apply hexp.congr
  intro z
  change expMapIntrinsic g hEnorm z.1.val.proj (z.2 • z.1.val.snd) = _
  rw [expMapIntrinsic_def]
  exact intrinsicGeodesic_smul g hEnorm
    (MetricUnitTangent.base z.1) (MetricUnitTangent.vec z.1) z.2

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem line_eval_zero
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (u : MetricUnitTangent g) :
    lineEval g hEnorm u 0 = MetricUnitTangent.base u :=
  intrinsicGeodesic_zero g hEnorm _ _

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem line_eval_dist_le
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (u : MetricUnitTangent g)
    {s t : ℝ} (hst : s ≤ t) :
    dist (lineEval g hEnorm u s) (lineEval g hEnorm u t) ≤ t - s := by
  have h := Exponential.intrinsicGeodesic_riemannianEDist_le g hEnorm
    (MetricUnitTangent.base u) (MetricUnitTangent.vec u) hst
  rw [MetricUnitTangent.unit, Real.sqrt_one, one_mul] at h
  apply (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hst)).mp
  rw [← edist_dist, IsRiemannianManifold.out (I := I)]
  exact h

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem line_subsegment_minimizing
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (u : MetricUnitTangent g)
    (L : ℝ)
    (hend : dist (lineEval g hEnorm u 0) (lineEval g hEnorm u L) = L)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ L) :
    dist (lineEval g hEnorm u s) (lineEval g hEnorm u t) = t - s := by
  apply le_antisymm (line_eval_dist_le g hEnorm u hst)
  have hleft := line_eval_dist_le g hEnorm u hs
  have hright := line_eval_dist_le g hEnorm u ht
  have htri₁ := dist_triangle (lineEval g hEnorm u 0)
    (lineEval g hEnorm u s) (lineEval g hEnorm u L)
  have htri₂ := dist_triangle (lineEval g hEnorm u s)
    (lineEval g hEnorm u t) (lineEval g hEnorm u L)
  rw [hend] at htri₁
  linarith

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem line_unit_initial_between
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (p q : M) (hpq : p ≠ q) :
    ∃ u : MetricUnitTangent g,
      MetricUnitTangent.base u = p ∧ lineEval g hEnorm u (dist p q) = q := by
  have hfinite : riemannianEDist I p q ≠ (⊤ : ENNReal) := by
    rw [← IsRiemannianManifold.out (I := I)]
    exact edist_ne_top p q
  obtain ⟨v, hv, hlength⟩ := Exponential.minExp_of_ne_top g hEnorm p q hfinite
  have hlength' : Real.sqrt (g.inner p v v) = dist p q := by
    rw [← IsRiemannianManifold.out (I := I), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg] at hlength
    exact hlength
  have hpositive : 0 < dist p q := dist_pos.mpr hpq
  have hvv : g.inner p v v = dist p q ^ 2 := by
    rw [← hlength', Real.sq_sqrt (metric_inner_self_nonneg g p v)]
  let w : TangentSpace I p := (dist p q)⁻¹ • v
  have hw : g.inner p w w = 1 := by
    dsimp only [w]
    rw [SmoothRiemannianMetric.metric_inner_smul_self, hvv, ← mul_pow,
      inv_mul_cancel₀ hpositive.ne', one_pow]
  let u : MetricUnitTangent g := ⟨(⟨p, w⟩ : TangentBundle I M), hw⟩
  refine ⟨u, rfl, ?_⟩
  have hrescale : dist p q • w = v := by
    dsimp only [w]
    rw [smul_smul, mul_inv_cancel₀ hpositive.ne', one_smul]
  change intrinsicGeodesic g hEnorm p w (dist p q) = q
  rw [← intrinsicGeodesic_smul g hEnorm p w (dist p q), hrescale]
  exact hv

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
omit [T2Space (TangentBundle I M)] in
private theorem line_height_bound
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (f : M → ℝ) (hf : Continuous f)
    {K : Set M} (hK : IsCompact K) (N : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : MetricUnitTangent g,
      MetricUnitTangent.base u ∈ K → ∀ t ∈ Icc (-N) N,
        |f (lineEval g hEnorm u t)| ≤ B := by
  let U : Set (MetricUnitTangent g) := {u | MetricUnitTangent.base u ∈ K}
  have hU : IsCompact U := metricUnitOn_compact g hK
  have hcompact : IsCompact (U ×ˢ Icc (-N) N) := hU.prod isCompact_Icc
  have hcontinuous : Continuous
      (fun z : MetricUnitTangent g × ℝ ↦ |f (lineEval g hEnorm z.1 z.2)|) :=
    (hf.comp (line_eval_continuous g hEnorm)).abs
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image hcontinuous.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun u hu t ht ↦ ?_⟩
  exact (hB ⟨(u, t), ⟨hu, ht⟩, rfl⟩).trans (le_max_left _ _)

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
private theorem line_centered_segment
    [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) g) (f : M → ℝ) (hf : Continuous f)
    (hfSurj : Surjective f) (hzero : IsCompact {x : M | f x = 0})
    (N : ℝ) (hN : 0 ≤ N) :
    ∃ u : MetricUnitTangent g, f (MetricUnitTangent.base u) = 0 ∧
      ∀ s ∈ Icc (-N) N, ∀ t ∈ Icc (-N) N,
        dist (lineEval g hEnorm u s) (lineEval g hEnorm u t) = |s - t| := by
  obtain ⟨B, hBpos, hB⟩ := line_height_bound g hEnorm f hf hzero N
  let R : ℝ := B + N + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (add_nonneg hBpos hN) zero_lt_one
  have hBR : B < R := by
    dsimp only [R]
    simpa only [add_zero, zero_add, add_assoc, add_comm, add_left_comm] using
      add_lt_add_right (add_pos_of_nonneg_of_pos hN zero_lt_one) B
  obtain ⟨p, hp⟩ := hfSurj (-R)
  obtain ⟨q, hq⟩ := hfSurj R
  have hpq : p ≠ q := by
    intro heq
    have hh : -R = R := hp.symm.trans ((congrArg f heq).trans hq)
    exact (lt_trans (neg_lt_zero.mpr hR) hR).ne hh
  obtain ⟨v, hvbase, hvend⟩ := line_unit_initial_between g hEnorm p q hpq
  let L : ℝ := dist p q
  have hL : 0 < L := dist_pos.mpr hpq
  have hvzero : lineEval g hEnorm v 0 = p :=
    (line_eval_zero g hEnorm v).trans hvbase
  have hminimal : dist (lineEval g hEnorm v 0) (lineEval g hEnorm v L) = L := by
    rw [hvzero, hvend]
  have hpath : Continuous (fun t : ℝ ↦ f (lineEval g hEnorm v t)) :=
    hf.comp (intrinsicGeodesic_continuous g hEnorm
      (MetricUnitTangent.base v) (MetricUnitTangent.vec v))
  have hbetween : (0 : ℝ) ∈ Icc (f (lineEval g hEnorm v 0))
      (f (lineEval g hEnorm v L)) := by
    rw [hvzero, hvend, hp, hq]
    exact ⟨neg_nonpos.mpr hR.le, hR.le⟩
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hL.le hpath.continuousOn hbetween
  let w : MetricUnitTangent g :=
    ⟨(⟨lineEval g hEnorm v c,
       mfderiv 𝓘(ℝ, ℝ) I (lineEval g hEnorm v) c 1⟩ : TangentBundle I M),
     (Exponential.intrinsicGeodesic_speedSq_eq g hEnorm
       (MetricUnitTangent.base v) (MetricUnitTangent.vec v) c).trans
         (MetricUnitTangent.unit v)⟩
  have hwzero : f (MetricUnitTangent.base w) = 0 := hfc
  have hshift (s : ℝ) : lineEval g hEnorm w s = lineEval g hEnorm v (s + c) := by
    exact congrFun (Exponential.intrinsicGeodesic_continuation g hEnorm
      (MetricUnitTangent.base v) (MetricUnitTangent.vec v) c).symm s
  have hleft : N < c := by
    by_contra hnot
    have hcle : c ≤ N := le_of_not_gt hnot
    have hm : -c ∈ Icc (-N) N :=
      ⟨neg_le_neg hcle, (neg_nonpos.mpr hc.1).trans hN⟩
    have hh := hB w hwzero (-c) hm
    rw [hshift, neg_add_cancel, hvzero, hp, abs_neg, abs_of_pos hR] at hh
    dsimp only [R] at hh
    exact (not_le_of_gt hBR) hh
  have hright : N < L - c := by
    by_contra hnot
    have hle : L - c ≤ N := le_of_not_gt hnot
    have hm : L - c ∈ Icc (-N) N :=
      ⟨(neg_nonpos.mpr hN).trans (sub_nonneg.mpr hc.2), hle⟩
    have hh := hB w hwzero (L - c) hm
    rw [hshift, sub_add_cancel, hvend, hq, abs_of_pos hR] at hh
    dsimp only [R] at hh
    exact (not_le_of_gt hBR) hh
  have hordered {s t : ℝ} (hs : s ∈ Icc (-N) N) (ht : t ∈ Icc (-N) N)
      (hst : s ≤ t) :
      dist (lineEval g hEnorm w s) (lineEval g hEnorm w t) = t - s := by
    rw [hshift, hshift]
    have hh := line_subsegment_minimizing g hEnorm v L hminimal
      (s := s + c) (t := t + c)
        (by simpa only [neg_add_cancel, add_neg_cancel, add_comm] using
          add_le_add hs.1 hleft.le)
        (by simpa only [add_comm] using add_le_add_right hst c)
        (by
          calc
            t + c ≤ N + c := by
              simpa only [add_comm] using add_le_add_right ht.2 c
            _ ≤ (L - c) + c := by
              simpa only [add_comm] using add_le_add_right hright.le c
            _ = L := sub_add_cancel L c)
    simpa only [add_sub_add_right_eq_sub] using hh
  refine ⟨w, hwzero, fun s hs t ht ↦ ?_⟩
  rcases le_total s t with hst | hts
  · rw [hordered hs ht hst, abs_of_nonpos (sub_nonpos.mpr hst)]
    exact (neg_sub s t).symm
  · rw [dist_comm, hordered ht hs hts, abs_of_nonneg (sub_nonneg.mpr hts)]

end CompleteGeodesics

abbrev CylinderMinimizingLine.Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
abbrev CylinderMinimizingLine.Cyl3 := (CylinderMinimizingLine.Sphere3 × ℝ)
abbrev CylinderMinimizingLine.ICyl3 := ((𝓡 2).prod 𝓘(ℝ))

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem exists_minimizing_line_on_cylinder
    (g : SmoothRiemannianMetric CylinderMinimizingLine.ICyl3 CylinderMinimizingLine.Cyl3)
    (hcomplete : RiemannianMetricComplete g) :
    ∃ gamma : ℝ → CylinderMinimizingLine.Cyl3,
      ContMDiff 𝓘(ℝ, ℝ) CylinderMinimizingLine.ICyl3 ∞ gamma ∧
      IsGeodesic g gamma ∧ (gamma 0).2 = 0 ∧
      ∀ s t : ℝ,
        riemannianEDistOf g (gamma s) (gamma t) = ENNReal.ofReal |s - t| := by
  have hsphereConnected : IsConnected (Metric.sphere
      (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    apply isConnected_sphere _ _ (by norm_num)
    rw [← Module.finrank_eq_rank]
    norm_num
  let : ConnectedSpace CylinderMinimizingLine.Sphere3 := Subtype.connectedSpace hsphereConnected
  let : ConnectedSpace CylinderMinimizingLine.Cyl3 := inferInstance
  let : IsManifold CylinderMinimizingLine.ICyl3 1 CylinderMinimizingLine.Cyl3 :=
    IsManifold.of_le (I := CylinderMinimizingLine.ICyl3) (M := CylinderMinimizingLine.Cyl3) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace CylinderMinimizingLine.Cyl3 := Manifold.metrizableSpace CylinderMinimizingLine.ICyl3 CylinderMinimizingLine.Cyl3
  let : T3Space CylinderMinimizingLine.Cyl3 := inferInstance
  let : RiemannianBundle (fun x : CylinderMinimizingLine.Cyl3 ↦ TangentSpace CylinderMinimizingLine.ICyl3 x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2) × ℝ)
      (fun x : CylinderMinimizingLine.Cyl3 ↦ TangentSpace CylinderMinimizingLine.ICyl3 x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace CylinderMinimizingLine.Cyl3 := EMetricSpace.ofRiemannianMetric CylinderMinimizingLine.ICyl3 CylinderMinimizingLine.Cyl3
  let m : MetricSpace CylinderMinimizingLine.Cyl3 := HopfRinow.riemMetricSpace (I := CylinderMinimizingLine.ICyl3) (M := CylinderMinimizingLine.Cyl3)
  let : MetricSpace CylinderMinimizingLine.Cyl3 := m
  let : PseudoMetricSpace CylinderMinimizingLine.Cyl3 := m.toPseudoMetricSpace
  let : PseudoEMetricSpace CylinderMinimizingLine.Cyl3 := m.toPseudoEMetricSpace
  let : UniformSpace CylinderMinimizingLine.Cyl3 := m.toUniformSpace
  let : IsRiemannianManifold CylinderMinimizingLine.ICyl3 CylinderMinimizingLine.Cyl3 := ⟨by intro x y; rfl⟩
  let : @CompleteSpace CylinderMinimizingLine.Cyl3 m.toUniformSpace := hcomplete.complete
  have hEnorm : IsMetricNorm (I := CylinderMinimizingLine.ICyl3) g := by
    intro x v
    exact tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hzero : IsCompact {x : CylinderMinimizingLine.Cyl3 | x.2 = 0} := by
    have hc : IsCompact (Set.range (fun y : CylinderMinimizingLine.Sphere3 ↦ (y, (0 : ℝ)))) :=
      isCompact_range (continuous_id.prodMk continuous_const)
    have heq : Set.range (fun y : CylinderMinimizingLine.Sphere3 ↦ (y, (0 : ℝ))) = {x : CylinderMinimizingLine.Cyl3 | x.2 = 0} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        rfl
      · intro hx
        exact ⟨x.1, Prod.ext rfl hx.symm⟩
    rwa [heq] at hc
  have hsurj : Surjective (Prod.snd : CylinderMinimizingLine.Cyl3 → ℝ) := by
    intro t
    exact ⟨(Classical.choice (inferInstance : Nonempty CylinderMinimizingLine.Sphere3), t), rfl⟩
  obtain ⟨gamma, hsmooth, hgeo, hzero0, hline⟩ :=
    DifferentialGeometry.Geometry.Geodesic.Minimizing.Line.exists_minimizing_line_of_compact_level
      (I := CylinderMinimizingLine.ICyl3) (M := CylinderMinimizingLine.Cyl3) (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      g hEnorm continuous_snd hsurj hzero
  exact ⟨gamma, hsmooth, hgeo, hzero0, hline⟩

end DifferentialGeometry.Geometry.Comparison.Busemann.Cylinder

end
