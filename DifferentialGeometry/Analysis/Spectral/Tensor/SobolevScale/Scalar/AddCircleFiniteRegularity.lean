module

public import Mathlib.Topology.UniformSpace.UniformApproximation
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Scalar.AddCircleClassicalDerivative
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.ProperAction.Basic
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.EMetricSpace.Basic
import all Mathlib.Topology.EMetricSpace.Pi
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.Instances.ZMultiples
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular
import all Mathlib.Topology.UniformSpace.Pi

open DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.Inclusion

public section

noncomputable section
open scoped Manifold ContDiff Topology
namespace AddCircle
open DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral

private theorem hasDerivAt_scalarH1ToContinuous_of_order
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n)
    (u : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) u)
        (t : AddCircle (1 : ℝ)))
      (scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast hn)
          (parameterDerivativeHs g n u)) (x : AddCircle (1 : ℝ))) x := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h := hasDerivAt_scalarH1ToContinuous g
    (tensorHsInclusion (by norm_num; linarith : ((1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1) u) x
  have hder := parameterDerivativeHs_tensorHsInclusion g (n := 1) (m := n)
    hn u
  rw [hder, ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] at h
  simpa only [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using h

theorem contDiff_scalarH1ToContinuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) (u : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) :
    ContDiff ℝ n (fun t : ℝ => scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) u)
      (t : AddCircle (1 : ℝ))) := by
  induction n with
  | zero =>
      apply contDiff_zero.mpr
      exact (scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num) u)).continuous.comp
        (AddCircle.continuous_mk' 1)
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨?_, ?_, ?_⟩
      · intro x
        exact (hasDerivAt_scalarH1ToContinuous_of_order g (by omega) u x).differentiableAt
      · norm_num
      · have hderiv : deriv (fun t : ℝ => scalarH1ToContinuous g
          (tensorHsInclusion (by norm_num; positivity : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1) u)
          (t : AddCircle (1 : ℝ))) =
          (fun t : ℝ => scalarH1ToContinuous g
            (tensorHsInclusion (by exact_mod_cast (show 1 ≤ n + 1 by omega))
              (parameterDerivativeHs g (n + 1) u))
            (t : AddCircle (1 : ℝ))) := by
            funext x
            exact (hasDerivAt_scalarH1ToContinuous_of_order g (by omega) u x).deriv
        rw [hderiv]
        have h := ih (tensorHsInclusion
          (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))
          (parameterDerivativeHs g (n + 1) u))
        simpa only [← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using h

theorem deriv_scalarH1ToContinuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) (u : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) :
    deriv (fun t : ℝ => scalarH1ToContinuous g
      (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) u)
      (t : AddCircle (1 : ℝ))) =
      (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by exact_mod_cast hn)
          (parameterDerivativeHs g n u)) (t : AddCircle (1 : ℝ))) := by
  funext x
  exact (hasDerivAt_scalarH1ToContinuous_of_order g hn u x).deriv

theorem contDiff_scalarH1PiToContinuous {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) (u : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) :
    ContDiff ℝ n (fun t : ℝ => scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) u)
      (t : AddCircle (1 : ℝ))) := by
  apply contDiff_pi.mpr
  intro i
  exact contDiff_scalarH1ToContinuous g n (u i)

theorem deriv_scalarH1PiToContinuous {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n)
    (u : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) :
    deriv (fun t : ℝ => scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) u)
      (t : AddCircle (1 : ℝ))) =
      (fun t : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by exact_mod_cast hn)) (parameterDerivativeHsPi g n u))
        (t : AddCircle (1 : ℝ))) := by
  funext x
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  exact hasDerivAt_scalarH1ToContinuous_of_order g hn (u i) x

theorem tendstoUniformly_iteratedDeriv_scalarH1ToContinuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) {α : Type*} {l : Filter α}
    {U : α → Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)}
    {u : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)} (h : Filter.Tendsto U l (𝓝 u)) :
    TendstoUniformly
      (fun a => iteratedDeriv n (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) (U a))
        (t : AddCircle (1 : ℝ))))
      (iteratedDeriv n (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) u)
        (t : AddCircle (1 : ℝ)))) l := by
  induction n with
  | zero =>
      simp only [iteratedDeriv_zero]
      exact (ContinuousMap.tendsto_iff_tendstoUniformly.mp
        (((scalarH1ToContinuous g).continuous.comp
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (0 : ℕ) + 1)).continuous).tendsto u |>.comp h)).comp
          (fun t : ℝ => (t : AddCircle (1 : ℝ)))
  | succ n ih =>
      simp only [iteratedDeriv_succ', deriv_scalarH1ToContinuous g (show 1 ≤ n + 1 by omega)]
      let L := (tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ))).comp
          (parameterDerivativeHs g (n + 1))
      have hL := (L.continuous.tendsto u).comp h
      have hrec := ih hL
      simpa only [Function.comp_apply, L, ContinuousLinearMap.comp_apply,
        ← Tensor.SobolevScale.Embedding.tensorHsInclusion_trans_apply] using hrec

theorem tendstoUniformly_iteratedDeriv_scalarH1PiToContinuous {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) {α : Type*} {l : Filter α}
    {U : α → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))}
    {u : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))}
    (h : Filter.Tendsto U l (𝓝 u)) :
    TendstoUniformly
      (fun a => iteratedDeriv n (fun t : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) (U a))
        (t : AddCircle (1 : ℝ))))
      (iteratedDeriv n (fun t : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) u)
        (t : AddCircle (1 : ℝ)))) l := by
  let F : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) → ℝ → ι → ℝ :=
    fun v t => scalarH1PiToContinuous g
      (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
        tensorHsInclusion (g := g) (r := 0) (s := 0)
          (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) v)
      (t : AddCircle (1 : ℝ))
  change TendstoUniformly (fun a => iteratedDeriv n (F (U a)))
    (iteratedDeriv n (F u)) l
  have hF (v : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) :
      ContDiff ℝ n (F v) :=
    contDiff_scalarH1PiToContinuous g n v
  have hpi : (∀ i : ι, TendstoUniformly
      (fun a t => iteratedDeriv n (F (U a)) t i)
      (fun t => iteratedDeriv n (F u) t i) l) →
      TendstoUniformly (fun a => iteratedDeriv n (F (U a)))
        (iteratedDeriv n (F u)) l := by
    intro hU
    rw [EMetric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Filter.eventually_all.2 fun i =>
      (EMetric.tendstoUniformly_iff.mp (hU i)) ε hε] with a ha t
    rw [edist_pi_def, Finset.sup_lt_iff hε]
    exact fun i _ => ha i t
  apply hpi
  intro i
  have hcoord : ∀ (H : ℝ → ι → ℝ) (m : ℕ), ContDiff ℝ m H →
      (fun t : ℝ => iteratedDeriv m H t i) =
        iteratedDeriv m (fun t : ℝ => H t i) := by
    intro H m hH
    funext x
    simp only [iteratedDeriv]
    let p : (ι → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i
    have hcomp : (fun t : ℝ => H t i) = p ∘ H := rfl
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_left p
      (hH.contDiffAt (x := x)) (i := m) le_rfl]
    rfl
  have hG (v : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) :
      (fun t : ℝ => F v t i) =
        fun t : ℝ => scalarH1ToContinuous g
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) (v i))
          (t : AddCircle (1 : ℝ)) := by
    funext t
    simp only [F, scalarH1PiToContinuous_apply, ContinuousLinearMap.piLpMap_apply]
  have hstep (v : PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) (t : ℝ) :
      iteratedDeriv n (F v) t i =
        iteratedDeriv n (fun s : ℝ => scalarH1ToContinuous g
          (tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) (v i))
          (s : AddCircle (1 : ℝ))) t := by
    have h1 : iteratedDeriv n (F v) t i =
        iteratedDeriv n (fun s : ℝ => F v s i) t :=
      congrFun (hcoord (F v) n (hF v)) t
    rw [h1, hG v]
  simp_rw [hstep]
  exact tendstoUniformly_iteratedDeriv_scalarH1ToContinuous
    (U := fun a => (U a) i) (u := u i) g n
    (((PiLp.continuous_apply (p := 2)
      (β := fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)) i).tendsto u).comp h)

theorem continuous_iteratedDeriv_scalarH1ToContinuous
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Continuous (fun p : Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1) × ℝ =>
      iteratedDeriv n (fun t : ℝ => scalarH1ToContinuous g
        (tensorHsInclusion (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1) p.1)
        (t : AddCircle (1 : ℝ))) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (tendstoUniformly_iteratedDeriv_scalarH1ToContinuous g n
    (continuous_fst.tendsto p)).tendsto_comp
      ((contDiff_scalarH1ToContinuous g n p.1).continuous_iteratedDeriv' n).continuousAt
      (continuous_snd.tendsto p)

theorem continuous_iteratedDeriv_scalarH1PiToContinuous {ι : Type*} [Fintype ι]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))) (n : ℕ) :
    Continuous (fun p : (PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1))) × ℝ =>
      iteratedDeriv n (fun t : ℝ => scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) p.1)
        (t : AddCircle (1 : ℝ))) p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact (tendstoUniformly_iteratedDeriv_scalarH1PiToContinuous g n
    (continuous_fst.tendsto p)).tendsto_comp
      ((contDiff_scalarH1PiToContinuous g n p.1).continuous_iteratedDeriv' n).continuousAt
      (continuous_snd.tendsto p)

theorem contDiff_and_continuousOn_iteratedDeriv_scalarH1PiToContinuous
    {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)))
    (n : ℕ) {s : Set X}
    (u : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 1))
    (w : X → PiLp 2 (fun _ : ι => Tensor.SobolevScale.TensorHs g 0 0 ((n : ℝ) + 1)))
    (hw : ContinuousOn w s)
    (hwu : ∀ t ∈ s, ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
      tensorHsInclusion (g := g) (r := 0) (s := 0)
        (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) (w t) = u t) :
    let f := fun t (x : ℝ) => scalarH1PiToContinuous g (u t)
      (x : AddCircle (1 : ℝ))
    (∀ t ∈ s, ContDiff ℝ n (f t)) ∧
      ContinuousOn (fun p : X × ℝ => iteratedDeriv n (f p.1) p.2)
        (s ×ˢ Set.univ) := by
  intro f
  have hf (t : X) (ht : t ∈ s) : f t = fun x : ℝ =>
      scalarH1PiToContinuous g
        (ContinuousLinearMap.piLpMap 2 (fun _ : ι =>
          tensorHsInclusion (g := g) (r := 0) (s := 0)
            (by norm_num : (1 : ℝ) ≤ (n : ℝ) + 1)) (w t))
        (x : AddCircle (1 : ℝ)) := by
    rw [hwu t ht]
  constructor
  · intro t ht
    rw [hf t ht]
    exact contDiff_scalarH1PiToContinuous g n (w t)
  · have hW : ContinuousOn (fun p : X × ℝ => (w p.1, p.2))
        (s ×ˢ Set.univ) :=
      (hw.comp continuousOn_fst Set.mapsTo_fst_prod).prodMk continuousOn_snd
    have h := (continuous_iteratedDeriv_scalarH1PiToContinuous g n).comp_continuousOn hW
    apply h.congr
    intro p hp
    dsimp only [Function.comp_apply]
    rw [hf p.1 hp.1]

end AddCircle
