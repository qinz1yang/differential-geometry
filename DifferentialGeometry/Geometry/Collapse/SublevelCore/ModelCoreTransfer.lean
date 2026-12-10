module

public import DifferentialGeometry.Geometry.Comparison.Soul.CollarIsotopy
public import DifferentialGeometry.Geometry.Collapse.SublevelCore.TransverseCore
public import DifferentialGeometry.Topology.VectorField.Pushforward
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphCompactTarget
public import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.RadialFunctionAtScale
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianConeScale
public import DifferentialGeometry.Analysis.Calculus.Cutoff.AnnularCutoffComp
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Units
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Comparison

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

def modelPushedField (j : PartialDiffeomorph I I N M ∞)
    (V : (x : N) → TangentSpace I x) (y : M) : TangentSpace I y :=
  _root_.VectorField.mpullback I I j.symm V y

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem modelPushedField_apply (j : PartialDiffeomorph I I N M ∞)
    (V : (x : N) → TangentSpace I x) {x : N} (hx : x ∈ j.source) :
    modelPushedField j V (j x) = mfderiv I I j x (V x) := by
  exact DifferentialGeometry.VectorField.mpullback_symm_partialDiffeomorph_apply
    j (by simp) V hx

theorem modelPushedField_contMDiffOn (j : PartialDiffeomorph I I N M ∞)
    (V : (x : N) → TangentSpace I x) {U : Set N} (hU : IsOpen U)
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) U) :
    ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, modelPushedField j V y⟩ : TangentBundle I M))
      ((j : N → M) '' (U ∩ j.source)) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have ht := j.map_source hx.2
  have hf := j.symm.contMDiffOn.contMDiffAt (j.open_target.mem_nhds ht)
  have hv := hV.contMDiffAt (hU.mem_nhds hx.1)
  have hv' : ContMDiffAt I I.tangent ∞
      (fun z => (⟨z, V z⟩ : TangentBundle I N)) (j.symm (j x)) := by
    erw [j.left_inv hx.2]
    exact hv
  exact (hv'.mpullback_vectorField_preimage hf
    (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph j.symm (by simp) ht)
    (by simp)).contMDiffWithinAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem model_defining_function_pushforward (j : PartialDiffeomorph I I N M ∞)
    (V : (x : N) → TangentSpace I x) {DN : Set N} (hDN : DN ⊆ j.source)
    {x : N} (hxs : x ∈ j.source) {U : Set N} (hU : IsOpen U) (hxU : x ∈ U)
    {v : N → ℝ} (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v U)
    (hdef : DN ∩ U = {z | v z ≤ 0} ∩ U) (hout : 0 < mvfderiv (I := I) v x (V x)) :
    ∃ U' : Set M, IsOpen U' ∧ j x ∈ U' ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => v (j.symm y)) U' ∧
      ((j : N → M) '' DN) ∩ U' = {y | v (j.symm y) ≤ 0} ∩ U' ∧
      0 < mvfderiv (I := I) (fun y => v (j.symm y)) (j x)
        (modelPushedField j V (j x)) := by
  let U' : Set M := (j : N → M) '' (U ∩ j.source)
  have ho : IsOpen U' :=
    j.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hU.inter j.open_source)
      inter_subset_right
  have ht : U' ⊆ j.target := by
    rintro y ⟨z, hz, rfl⟩
    exact j.map_source hz.2
  have hi : ∀ y ∈ U', j.symm y ∈ U ∩ j.source := by
    rintro y ⟨z, hz, rfl⟩
    erw [j.left_inv hz.2]
    exact hz
  have hs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => v (j.symm y)) U' := by
    intro y hy
    exact ((hv.contMDiffAt (hU.mem_nhds (hi y hy).1)).comp y
      (j.symm.contMDiffOn.contMDiffAt (j.open_target.mem_nhds (ht hy)))).contMDiffWithinAt
  have heq : ((j : N → M) '' DN) ∩ U' = {y | v (j.symm y) ≤ 0} ∩ U' := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      have hzU : z ∈ U := by
        have hiU := (hi (j z) hy).1
        erw [j.left_inv (hDN hz)] at hiU
        exact hiU
      refine ⟨?_, hy⟩
      change v (j.symm (j z)) ≤ 0
      erw [j.left_inv (hDN hz)]
      have hzv : z ∈ {z | v z ≤ 0} ∩ U := by
        rw [← hdef]
        exact ⟨hz, hzU⟩
      exact hzv.1
    · rintro ⟨hy, hyU⟩
      have hzD : j.symm y ∈ DN := by
        have hmem : j.symm y ∈ DN ∩ U := by
          rw [hdef]
          exact ⟨hy, (hi y hyU).1⟩
        exact hmem.1
      exact ⟨⟨j.symm y, hzD, j.right_inv (ht hyU)⟩, hyU⟩
  refine ⟨U', ho, ⟨x, ⟨hxU, hxs⟩, rfl⟩, hs, heq, ?_⟩
  have hvd := (hv.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hjs := j.symm.mdifferentiableAt (by simp) (j.map_source hxs)
  have hvd' : MDifferentiableAt I 𝓘(ℝ, ℝ) v (j.symm (j x)) := by
    erw [j.left_inv hxs]
    exact hvd
  have hchain : (fun z => v (j.symm (j z))) =ᶠ[𝓝 x] v :=
    Filter.eventuallyEq_of_mem (j.open_source.mem_nhds hxs)
      (fun z hz => congrArg v (j.left_inv hz))
  have hd := mvfderiv_comp x (hvd'.comp (j x) hjs)
    (j.mdifferentiableAt (by simp) hxs)
  have hscalar : mvfderiv (I := I) (fun z => v (j.symm (j z))) x =
      mvfderiv (I := I) v x := by
    unfold mvfderiv
    rw [hchain.mfderiv_eq]
    rfl
  have hval := DFunLike.congr_fun (hd.symm.trans hscalar) (V x)
  rw [modelPushedField_apply j V hxs]
  change 0 < mvfderiv (I := I) (fun y => v (j.symm y)) (j x)
    (mfderiv I I j x (V x))
  change mvfderiv (I := I) (fun y => v (j.symm y)) (j x)
    (mfderiv I I j x (V x)) = mvfderiv (I := I) v x (V x) at hval
  rw [hval]
  exact hout

end Transport

section Riemannian

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T3Space N]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

theorem exists_model_core_collar_isotopy (gN : SmoothRiemannianMetric I N)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (j : PartialDiffeomorph I I N M ∞) (n : N) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1 / 10) (hcpt : IsCompact (riemannianClosedBallOf gN n 10))
    (hsrc : riemannianClosedBallOf gN n 10 ⊆ j.source)
    (hlower : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      (1 - lam) ^ 2 * gN.inner z v v ≤
        g.inner (j z) (mfderiv I I j z v) (mfderiv I I j z v))
    (hupper : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      g.inner (j z) (mfderiv I I j z v) (mfderiv I I j z v) ≤
        (1 + lam) ^ 2 * gN.inner z v v)
    {η : M → ℝ} {ε : ℝ≥0} {e : ℝ} (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40)
    (hclose : ∀ x, |η x - dist (j n) x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist (j n) x))
    {W : Set M} (hW : IsOpen W)
    (hCW : ∀ x, 1 / 10 ≤ dist (j n) x → dist (j n) x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist (j n) x → dist (j n) x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {DN : Set N} (hDNc : IsClosed DN)
    (hin : riemannianClosedBallOf gN n (1 / 2) ⊆ interior DN)
    (hout : DN ⊆ riemannianBallOf gN n 2)
    {U : Set N} (hU : IsOpen U) (hfrU : frontier DN ⊆ U) (hnU : n ∉ U)
    (V : (x : N) → TangentSpace I x)
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) U)
    (hdef : ∀ q ∈ frontier DN, ∃ L : Set N, IsOpen L ∧ q ∈ L ∧ ∃ f : N → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧ DN ∩ L = {x | f x ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f q (V q))
    {α B : ℝ}
    (hZB : ∀ x ∈ (j : N → M) '' (U ∩ j.source),
      √(g.inner x (modelPushedField j V x) (modelPushedField j V x)) ≤ B)
    (hdir : ∀ x ∈ (j : N → M) '' (U ∩ j.source),
      ∀ u ∈ Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm (j n) x,
        g.inner x (modelPushedField j V x) u ≤ -α)
    (hmargin : ε * B < α) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 5 : ℝ) 2) :
    ∃ Hs : ℝ → Diffeomorph I I M M ∞,
      Hs 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Hs q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (Hs q.1).symm q.2) ∧
      (∃ S : Set M, IsCompact S ∧ S ⊆ η ⁻¹' Ioo (1 / 8) 3 ∧
        ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
      Hs 1 '' ((j : N → M) '' DN) = {x | η x ≤ ρ} := by
  have hDN10 : DN ⊆ riemannianClosedBallOf gN n 10 := fun z hz => by
    have h := hout hz
    change riemannianEDistOf gN n z < _ at h
    change riemannianEDistOf gN n z ≤ _
    exact h.le.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  have hDNsrc : DN ⊆ j.source := hDN10.trans hsrc
  have hnc : n ∈ j.source := hsrc (by
    change riemannianEDistOf gN n n ≤ _
    rw [riemannianEDistOf_self]
    exact bot_le)
  have hcompact := hcpt.of_isClosed_subset hDNc hDN10
  obtain ⟨hAD, hDb, hfrdist⟩ := Metric.Comparison.transverse_core_enclosure gN g hEnorm j n hlam0 hlam1
    hcpt hsrc hlower hupper he hclose hDNc hin hout
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist (j n) x))
  have : ProperSpace M :=
    ⟨fun x r => DifferentialGeometry.Geometry.Exponential.soul_isCompact_closedBall
      (I := I) g hEnorm x r⟩
  have hK : IsCompact (η ⁻¹' Icc (1 / 8 : ℝ) 3) :=
    isCompact_preimage_of_abs_sub_dist_lt hη hclose isCompact_Icc
  have hann := radialBand_subset_annulus hclose he
  have hKC : ∀ x ∈ η ⁻¹' Icc (1 / 8 : ℝ) 3,
      1 / 10 ≤ dist (j n) x ∧ dist (j n) x ≤ 10 := fun x hx =>
    ⟨(hann hx).1.le, (hann hx).2.le⟩
  have hKW : η ⁻¹' Icc (1 / 8 : ℝ) 3 ⊆ W := fun x hx =>
    hCW x (hKC x hx).1 (hKC x hx).2
  have hpos : ∀ x ∈ η ⁻¹' Icc (1 / 8 : ℝ) 3,
      0 < g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x) := by
    intro x hx
    have hm : 0 < 1 - (ε : ℝ) := by linarith
    exact lt_of_lt_of_le (sq_pos_of_pos hm) (hgrad x (hKC x hx).1 (hKC x hx).2)
  have hjclosed : IsClosed ((j : N → M) '' DN) :=
    (hcompact.image_of_continuousOn (j.contMDiffOn.continuousOn.mono hDNsrc)).isClosed
  have hfront : frontier ((j : N → M) '' DN) ⊆ (j : N → M) '' frontier DN :=
    (DifferentialGeometry.Topology.OpenPartialHomeomorph.frontier_image_eq_image_frontier
      j.toOpenPartialHomeomorph hcompact hDNsrc).subset.trans (image_mono inter_subset_left)
  have hfr : frontier ((j : N → M) '' DN) ⊆ (j : N → M) '' (U ∩ j.source) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := hfront hq
    exact ⟨x, ⟨hfrU hx, hDNsrc (hDNc.frontier_subset hx)⟩, rfl⟩
  have hnot : j n ∉ (j : N → M) '' (U ∩ j.source) := by
    rintro ⟨x, hx, heq⟩
    have he : x = n := j.injOn hx.2 hnc heq
    exact hnU (he ▸ hx.1)
  have hdeff : ∀ q ∈ frontier ((j : N → M) '' DN), ∃ L : Set M,
      IsOpen L ∧ q ∈ L ∧ ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧
        ((j : N → M) '' DN) ∩ L = {x | f x ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f q (modelPushedField j V q) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := hfront hq
    obtain ⟨L, hL, hxL, f, hf, hLf, hfv⟩ := hdef x hx
    obtain ⟨L', hL', hjL', hf', hset, hpos'⟩ := model_defining_function_pushforward j V
      hDNsrc (hDNsrc (hDNc.frontier_subset hx)) hL hxL hf hLf hfv
    exact ⟨L', hL', hjL', fun y => f (j.symm y), hf', hset, hpos'⟩
  exact DifferentialGeometry.Geometry.Comparison.Soul.exists_isotopy_of_collar_direction_margin g hEnorm hη hW hηW
    (⟨by linarith [hρ.1], by linarith [hρ.2]⟩ : ρ ∈ Ioo (1 / 8 : ℝ) 3)
    hK hKW hpos hlip hjclosed hAD hDb
    (j.toOpenPartialHomeomorph.isOpen_image_of_subset_source (hU.inter j.open_source)
      inter_subset_right) hfr hnot (modelPushedField j V)
    (modelPushedField_contMDiffOn j V hU hV) hZB hdir hmargin hdeff

theorem exists_model_core_sublevel_isotopy (gN : SmoothRiemannianMetric I N)
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (j : PartialDiffeomorph I I N M ∞) (n : N) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1 / 10) (hcpt : IsCompact (riemannianClosedBallOf gN n 10))
    (hsrc : riemannianClosedBallOf gN n 10 ⊆ j.source)
    (hlower : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      (1 - lam) ^ 2 * gN.inner z v v ≤
        g.inner (j z) (mfderiv I I j z v) (mfderiv I I j z v))
    (hupper : ∀ z ∈ riemannianClosedBallOf gN n 10, ∀ v : TangentSpace I z,
      g.inner (j z) (mfderiv I I j z v) (mfderiv I I j z v) ≤
        (1 + lam) ^ 2 * gN.inner z v v)
    {η : M → ℝ} {ε : ℝ≥0} {e : ℝ} (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40)
    (hclose : ∀ x, |η x - dist (j n) x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist (j n) x))
    {W : Set M} (hW : IsOpen W)
    (hCW : ∀ x, 1 / 10 ≤ dist (j n) x → dist (j n) x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist (j n) x → dist (j n) x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {DN : Set N} (hDNc : IsClosed DN)
    (hin : riemannianClosedBallOf gN n (1 / 2) ⊆ interior DN)
    (hout : DN ⊆ riemannianBallOf gN n 2)
    {U : Set N} (hU : IsOpen U) (hfrU : frontier DN ⊆ U) (hnU : n ∉ U)
    (V : (x : N) → TangentSpace I x)
    (hV : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I N)) U)
    (hdef : ∀ q ∈ frontier DN, ∃ L : Set N, IsOpen L ∧ q ∈ L ∧ ∃ f : N → ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f L ∧ DN ∩ L = {x | f x ≤ 0} ∩ L ∧
        0 < mvfderiv (I := I) f q (V q))
    {α B : ℝ}
    (hZB : ∀ x ∈ (j : N → M) '' (U ∩ j.source),
      √(g.inner x (modelPushedField j V x) (modelPushedField j V x)) ≤ B)
    (hdir : ∀ x ∈ (j : N → M) '' (U ∩ j.source),
      ∀ u ∈ Comparison.Soul.inwardMinimizingDirections (I := I) g hEnorm (j n) x,
        g.inner x (modelPushedField j V x) u ≤ -α)
    (hmargin : ε * B < α) :
    ∃ Hs : ℝ → Diffeomorph I I M M ∞,
      Hs 0 = Diffeomorph.refl I M ∞ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Hs q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => (Hs q.1).symm q.2) ∧
      (∃ S : Set M, IsCompact S ∧ S ⊆ η ⁻¹' Ioo (1 / 8) 3 ∧
        ∀ t x, x ∉ S → Hs t x = x ∧ (Hs t).symm x = x) ∧
      ∃ j1 : PartialDiffeomorph I I N M ∞,
        j1.source = j.source ∧ (∀ x, j1 x = Hs 1 (j x)) ∧
        j1 n = j n ∧ (j1 : N → M) '' DN = {x | η x ≤ 1} := by
  obtain ⟨Hs, hzero, hforward, hback, hsupport, hcore⟩ :=
    exists_model_core_collar_isotopy gN g hEnorm j n hlam0 hlam1 hcpt hsrc hlower hupper
      hε1 he hclose hlip hW hCW hηW hgrad hDNc hin hout hU hfrU hnU V hV hdef hZB hdir
      hmargin (by norm_num : (1 : ℝ) ∈ Icc (1 / 5 : ℝ) 2)
  let j1 := j.trans (Hs 1).toPartialDiffeomorph
  have hj1 : ∀ x, j1 x = Hs 1 (j x) := fun x => rfl
  have hfixed : Hs 1 (j n) = j n := by
    obtain ⟨S, hSc, hSband, hSfix⟩ := hsupport
    have hnsmall : η (j n) < 1 / 8 := by
      have hc := (abs_lt.mp (hclose (j n))).2
      simp only [dist_self, sub_zero] at hc
      linarith
    have hnS : j n ∉ S := fun h => (not_lt_of_ge hnsmall.le) (hSband h).1
    exact (hSfix 1 (j n) hnS).1
  refine ⟨Hs, hzero, hforward, hback, hsupport, j1, ?_, hj1, ?_, ?_⟩
  · rw [PartialDiffeomorph.trans_source]
    change j.source ∩ (j : N → M) ⁻¹' univ = j.source
    simp only [preimage_univ, inter_univ]
  · rw [hj1, hfixed]
  · change ((Hs 1) ∘ (j : N → M)) '' DN = {x | η x ≤ 1}
    exact (image_image (Hs 1) (j : N → M) DN).symm.trans hcore

end Riemannian

def realDoubleModel : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
  (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
    (Units.mk0 (2 : ℝ) (by norm_num))).toDiffeomorph.toPartialDiffeomorph

theorem exists_realDoubleModel_outward_neighborhood :
    ∃ U : Set ℝ, IsOpen U ∧ 2 ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y => realDoubleModel.symm y - 1) U ∧
      ((realDoubleModel : ℝ → ℝ) '' Iic 1) ∩ U =
        {y | realDoubleModel.symm y - 1 ≤ 0} ∩ U ∧
      0 < mvfderiv (I := 𝓘(ℝ, ℝ)) (fun y => realDoubleModel.symm y - 1) 2
        (modelPushedField realDoubleModel
          (fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1) 2) := by
  have hdef : Iic (1 : ℝ) ∩ univ = {x : ℝ | x - 1 ≤ 0} ∩ univ := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_univ, and_true, mem_ofPred_eq]
    exact sub_nonpos.symm
  have hout : 0 < mvfderiv (I := 𝓘(ℝ, ℝ)) (fun x : ℝ => x - 1) 1
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (1 : ℝ)).symm 1) := by
    rw [mvfderiv_eq_fderiv]
    simp
  have htwo : realDoubleModel (1 : ℝ) = 2 := by
    change (2 : ℝ) • (1 : ℝ) = 2
    norm_num
  have hs : realDoubleModel.source = univ := rfl
  have hc := model_defining_function_pushforward realDoubleModel
    (fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm 1) (DN := Iic 1)
    (by rw [hs]; exact subset_univ _)
    (x := 1) (by rw [hs]; exact mem_univ _) isOpen_univ (mem_univ 1)
    (contMDiff_id.sub contMDiff_const).contMDiffOn hdef hout
  erw [htwo] at hc
  simpa only [id_eq] using hc

end DifferentialGeometry.Geometry.Collapse

open Set Filter Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

theorem radial_lt_fifth_of_compact_model [CompactSpace N] [Nonempty N] [ConnectedSpace M]
    [T2Space M] (h : SmoothRiemannianMetric I N) (g : SmoothRiemannianMetric I M)
    (j : PartialDiffeomorph I I N M ∞) (hsrc : j.source = univ)
    (hupper : ∀ z (v : TangentSpace I z),
      g.inner (j z) (mfderiv I I (j : N → M) z v) (mfderiv I I (j : N → M) z v) ≤
        4 * h.inner z v v)
    (n : N) {D R e : ℝ} (hR : 0 < R) (hD0 : 0 ≤ D)
    (hD : ∀ x, riemannianEDistOf h n x ≤ ENNReal.ofReal D)
    {η : M → ℝ} (hη : ∀ y, |η y - (riemannianEDistOf g (j n) y).toReal / R| < e)
    (hsmall : 2 * D / R + e < 1 / 5) (y : M) : η y < 1 / 5 := by
  have htgt := DifferentialGeometry.Topology.Manifold.partialDiffeomorph_target_eq_univ_of_compactSpace j hsrc
  obtain ⟨x, -, rfl⟩ : y ∈ j.toPartialEquiv '' j.source := by
    rw [j.toPartialEquiv.image_source_eq_target, htgt]
    exact mem_univ y
  have hd := DifferentialGeometry.Geometry.Metric.Comparison.riemannianEDistOf_map_le_two_mul h g j hsrc hupper n x
  have hle : (riemannianEDistOf g (j n) (j x)).toReal ≤ 2 * D := by
    have h2 : riemannianEDistOf g (j n) (j x) ≤ ENNReal.ofReal (2 * D) := by
      calc riemannianEDistOf g (j n) (j x) ≤ 2 * riemannianEDistOf h n x := hd
        _ ≤ 2 * ENNReal.ofReal D := by gcongr; exact hD x
        _ = ENNReal.ofReal (2 * D) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  have hdiv : (riemannianEDistOf g (j n) (j x)).toReal / R ≤ 2 * D / R :=
    div_le_div_of_nonneg_right hle hR.le
  have habs := (abs_lt.mp (hη (j x))).2
  linarith

theorem exists_scale_two_mul_div_add_lt {D e R₀ : ℝ} (he : e < 1 / 5) :
    ∃ R : ℝ, R₀ < R ∧ 0 < R ∧ 2 * D / R + e < 1 / 5 := by
  set c := 1 / 5 - e with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  refine ⟨max R₀ 0 + 2 * |D| / c + 1, ?_, ?_, ?_⟩
  · have : 0 ≤ 2 * |D| / c := by positivity
    linarith [le_max_left R₀ 0]
  · have : 0 ≤ 2 * |D| / c := by positivity
    linarith [le_max_right R₀ 0]
  · set R := max R₀ 0 + 2 * |D| / c + 1 with hRdef
    have hR0 : 0 < R := by
      have : 0 ≤ 2 * |D| / c := by positivity
      linarith [le_max_right R₀ 0]
    have hgt : 2 * |D| / c < R := by linarith [le_max_right R₀ 0]
    have h1 : 2 * |D| < R * c := (div_lt_iff₀ hc0).mp hgt
    have h2 : 2 * D / R < c := by
      rw [div_lt_iff₀ hR0]
      linarith [le_abs_self D]
    linarith

end Metric

end DifferentialGeometry

open Bundle Manifold Set Real Filter
open scoped Topology ContDiff Manifold
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Calculus
open DifferentialGeometry.Geometry.Metric.Approximation
open DifferentialGeometry.Geometry.Comparison.DistanceSmoothing

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem exists_radial_cutoff_of_band {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) (p : M) {F : M → ℝ} {ε e : ℝ}
    (hε : 0 ≤ ε) (hFc : Continuous F) (hclose : ∀ x, |F x - Metric.infDist x {p}| < e)
    (hgrad : ∀ q ∈ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10},
      Real.sqrt (g.inner q (gradFun g F q) (gradFun g F q)) ≤ 1 + ε)
    (hsub : F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M | 1 / 10 ≤ dist x p ∧ dist x p ≤ 10})
    {O' : Set M} (hO' : IsOpen O') (hband : F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O')
    (hFO' : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O') :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
      (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
      tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
        {x : M | 1 / 5 - e < dist x p ∧ dist x p < 9 / 10 + e} ∧
      ∀ q, Real.sqrt (g.inner q (gradFun g (fun x => annularCutoff cutoffProfile (F x)) q)
        (gradFun g (fun x => annularCutoff cutoffProfile (F x)) q)) ≤ L * (1 + ε) := by
  obtain ⟨L, hL0, hL⟩ := exists_abs_deriv_annularCutoff_le cutoffProfile_contDiff
    fun _ ht => cutoffProfile_eq_zero ht
  have hclose' : ∀ x, |F x - dist x p| < e := fun x => by
    simpa only [Metric.infDist_singleton] using hclose x
  have hsmall : F ⁻¹' Icc (1 / 5 : ℝ) (9 / 10) ⊆ F ⁻¹' Icc (1 / 5 : ℝ) 2 :=
    fun x hx => ⟨hx.1, hx.2.trans (by norm_num)⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := DifferentialGeometry.Analysis.annularCutoff_comp_radial cutoffProfile_contDiff
    cutoffProfile_mem_Icc (fun _ ht => cutoffProfile_eq_one ht)
    (fun _ ht => cutoffProfile_eq_zero ht) g p hε hFc hO' hFO' (hsmall.trans hband) hclose'
    (fun q hq => hgrad q (hsub (hsmall hq))) hL
  exact ⟨L, hL0, hL, h1, h2, h3, h4, h5⟩

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless]

theorem exists_scale_eventually_cone_radial_witnesses
    {M : ℕ → Type*} [mM : ∀ i, MetricSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, SigmaCompactSpace (M i)] [∀ i, CompleteSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hmetric : ∀ i a b, riemannianEDistOf (g i) a b = ENNReal.ofReal (dist a b))
    {N : Type*} [mN : MetricSpace N] {p : ∀ i, M i} {n : N} (hGH : PointedGHConverges p n)
    {C : Type*} [MetricSpace C] {o : C} (Hc : DifferentialGeometry.Geometry.Metric.RadialConeData o)
    (hcone : ∀ τ : ℝ, 0 < τ → τ < 1 → ∃ R₀ : ℝ, ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R →
      Nonempty (@KleinerLottApproximation.KleinerLottApprox N C (mN.rescale R⁻¹ (inv_pos.mpr hR)) _ n o τ))
    (Hb : ℕ → ℝ) (hHb : Tendsto Hb atTop atTop)
    (hsec : ∀ i, ∀ y ∈ Metric.ball (p i) (Hb i),
      Comparison.SectionalBoundedBelowAt (g i) y (-((Hb i)⁻¹ ^ 2)))
    {δ ε e : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1) (he : 0 < e)
    (he1 : e < 1 / 40) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, ∀ hR : 0 < R, R₀ ≤ R → ∀ᶠ i in atTop,
      Nonempty (@KleinerLottApproximation.KleinerLottApprox (M i) C ((mM i).rescale R⁻¹ (inv_pos.mpr hR)) _ (p i) o δ) ∧
      (letI := (mM i).rescale R⁻¹ (inv_pos.mpr hR)
      let gR := scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (g i)
      ∃ F : M i → ℝ, LipschitzWith (Real.toNNReal (1 + ε)) F ∧
        (∃ O : Set (M i), IsOpen O ∧ {x : M i | 1 / 10 ≤ dist x (p i) ∧ dist x (p i) ≤ 10} ⊆ O ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O) ∧
        (∀ x, |F x - Metric.infDist x {p i}| < e) ∧
        (∀ x, x ∉ {x : M i | 1 / 20 < dist x (p i) ∧ dist x (p i) < 20} →
          F x = Metric.infDist x {p i}) ∧
        (∀ x y, |(F x - Metric.infDist x {p i}) - (F y - Metric.infDist y {p i})| ≤
          ε * dist x y) ∧
        (∀ x, 0 ≤ F x) ∧ F (p i) = 0 ∧
        (∀ q ∈ {x : M i | 1 / 10 ≤ dist x (p i) ∧ dist x (p i) ≤ 10},
          1 - ε ≤ Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q)) ∧
            Real.sqrt (gR.inner q (gradFun gR F q) (gradFun gR F q)) ≤ 1 + ε) ∧
        (∀ x, F x ∈ Icc (1 / 5 : ℝ) 2 → 1 / 5 - e < dist x (p i) ∧ dist x (p i) < 2 + e) ∧
        F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ {x : M i | 1 / 10 ≤ dist x (p i) ∧ dist x (p i) ≤ 10} ∧
        (∃ O' : Set (M i), IsOpen O' ∧ F ⁻¹' Icc (1 / 5 : ℝ) 2 ⊆ O' ∧
          ContMDiffOn I 𝓘(ℝ, ℝ) ∞ F O' ∧ ∀ q ∈ O', gradFun gR F q ≠ 0) ∧
        ∃ L : ℝ, 0 ≤ L ∧ (∀ t, |deriv (annularCutoff cutoffProfile) t| ≤ L) ∧
          ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => annularCutoff cutoffProfile (F x)) ∧
          (∀ x, annularCutoff cutoffProfile (F x) ∈ Icc (0 : ℝ) 1) ∧
          (∀ x, F x ∈ Icc (3 / 10 : ℝ) (4 / 5) → annularCutoff cutoffProfile (F x) = 1) ∧
          tsupport (fun x => annularCutoff cutoffProfile (F x)) ⊆
            {x : M i | 1 / 5 - e < dist x (p i) ∧ dist x (p i) < 9 / 10 + e} ∧
          ∀ q, Real.sqrt (gR.inner q (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q)
            (gradFun gR (fun x => annularCutoff cutoffProfile (F x)) q)) ≤ L * (1 + ε)) := by
  set δ₂ : ℝ := radialSmoothingConeError (ε / 4) / 2 with hδ₂def
  have hrs : 0 < radialSmoothingConeError (ε / 4) := radialSmoothingConeError_pos (by positivity)
  have hrs1 : radialSmoothingConeError (ε / 4) ≤ 1 / 600 := min_le_left _ _
  have hδ₂0 : 0 < δ₂ := by positivity
  have hδ₂1 : δ₂ < 1 := by linarith
  have hδ₂r : δ₂ < radialSmoothingConeError (ε / 4) := by linarith
  have hτ (d : ℝ) (hd : 0 < d) (hd1 : d < 1) :
      0 < min (d / 100) (1 / (2 * (2 * (d⁻¹ + d) + 4))) ∧
        min (d / 100) (1 / (2 * (2 * (d⁻¹ + d) + 4))) < 1 :=
    ⟨lt_min (by positivity) (by positivity),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
  obtain ⟨R₁, hR₁⟩ := hcone _ (hτ δ hδ hδ1).1 (hτ δ hδ hδ1).2
  obtain ⟨R₂, hR₂⟩ := hcone _ (hτ δ₂ hδ₂0 hδ₂1).1 (hτ δ₂ hδ₂0 hδ₂1).2
  refine ⟨max (max R₁ R₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun R hR hRR => ?_⟩
  have hR₁R : R₁ ≤ R := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hRR)
  have hR₂R : R₂ ≤ R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hRR)
  have h1 := eventually_riemannian_rescaled_approx_fixed_target g hmetric hGH R hR hδ hδ1
    (hR₁ R hR hR₁R).some
  have h2 := eventually_riemannian_rescaled_approx_fixed_target g hmetric hGH R hR hδ₂0 hδ₂1
    (hR₂ R hR hR₂R).some
  filter_upwards [h1, h2, hHb.eventually_ge_atTop (400 * R)] with i hi1 hi2 hiH
  refine ⟨hi1.2, ?_⟩
  obtain ⟨φ⟩ := hi2.2
  have hsecR : ∀ y ∈ Metric.ball (p i) (400 * R),
      Comparison.SectionalBoundedBelowAt (g i) y (-((1 / 60) ^ 2 * R⁻¹ ^ 2)) := by
    intro y hy
    have h60 : 60 * R ≤ Hb i := by linarith
    have h60R : 0 < 60 * R := by positivity
    have hinv : (Hb i)⁻¹ ≤ (60 * R)⁻¹ := inv_anti₀ h60R h60
    have hsq : (Hb i)⁻¹ ^ 2 ≤ (60 * R)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr (h60R.le.trans h60)) hinv 2
    refine (hsec i y (_root_.Metric.ball_subset_ball (by linarith) hy)).mono ?_
    have hid : (60 * R)⁻¹ ^ 2 = (1 / 60) ^ 2 * R⁻¹ ^ 2 := by
      rw [mul_inv, ← mul_pow, one_div]
    linarith
  obtain ⟨F, hFlip, hFO, hclose, hout, hdiff, hnn, hp0, hgrad, hrng, hsub, O', hO', hband, hFO',
      hne⟩ :=
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_radialFunction_of_kleinerLottApprox_at_scale (g i) (hmetric i) hR φ Hc hsecR hε hε1
      hδ₂r he he1
  let := (mM i).rescale R⁻¹ (inv_pos.mpr hR)
  obtain ⟨L, hL0, hL, hc1, hc2, hc3, hc4, hc5⟩ :=
    exists_radial_cutoff_of_band (scaleMetric (R⁻¹ ^ 2) (pow_pos (inv_pos.mpr hR) 2) (g i))
      (p i) hε.le hFlip.continuous hclose (fun q hq => (hgrad q hq).2) hsub hO' hband hFO'
  exact ⟨F, hFlip, hFO, hclose, hout, hdiff, hnn, hp0, hgrad, hrng, hsub,
    ⟨O', hO', hband, hFO', hne⟩, L, hL0, hL, hc1, hc2, hc3, hc4, hc5⟩

end DifferentialGeometry.Geometry.Collapse
