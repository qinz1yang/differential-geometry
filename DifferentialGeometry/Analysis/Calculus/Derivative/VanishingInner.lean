module

public import DifferentialGeometry.Geometry.Metric.Comparison.GramPerturbation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

section

namespace DifferentialGeometry.Analysis

open Filter

open scoped Topology

theorem hasDerivWithinAt_zero_of_vanishing_product
    {K : Set ℝ} {s : ℝ} {a c : ℝ → ℝ} {c' : ℝ}
    (ha0 : a s = 0) (hc0 : c s = 0)
    (ha : Tendsto a (𝓝[K] s) (𝓝 0))
    (hc : HasDerivWithinAt c c' K s) :
    HasDerivWithinAt (fun r : ℝ => a r * c r) 0 K s := by
  have hslope : Tendsto (slope c s) (𝓝[K \ {s}] s) (𝓝 c') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hc
  have ha' : Tendsto a (𝓝[K \ {s}] s) (𝓝 0) :=
    ha.mono_left (nhdsWithin_mono s Set.sdiff_subset)
  have hmul : Tendsto (fun r : ℝ => a r * slope c s r)
      (𝓝[K \ {s}] s) (𝓝 (0 * c')) := ha'.mul hslope
  rw [zero_mul] at hmul
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine hmul.congr fun r => ?_
  rw [slope_def_field, slope_def_field, ha0, hc0]
  ring

end DifferentialGeometry.Analysis

end

namespace DifferentialGeometry.Analysis

open Filter

open scoped BigOperators Topology

theorem inner_comm {F : Type*} [AddCommGroup F] [Module ℝ F]
    (g : InnerProductSpace.Core ℝ F) (x y : F) :
    g.inner x y = g.inner y x := by
  simpa using g.conj_inner_symm y x

private theorem inner_zero_left_core {F : Type*} [AddCommGroup F] [Module ℝ F]
    (g : InnerProductSpace.Core ℝ F) (y : F) :
    g.inner 0 y = 0 := by
  simpa using g.smul_left (0 : F) y (0 : ℝ)

private theorem inner_eq_sum_repr_core {F : Type*} [AddCommGroup F] [Module ℝ F]
    {ι : Type*} [Fintype ι] (g : InnerProductSpace.Core ℝ F)
    (bas : Module.Basis ι ℝ F) (X Y : F) :
    g.inner X Y = ∑ m, bas.repr X m * g.inner (bas m) Y := by
  classical
  let L : F →ₗ[ℝ] ℝ :=
    { toFun := fun X => g.inner X Y
      map_add' := fun A B => g.add_left A B Y
      map_smul' := fun c X => by
        rw [g.smul_left]
        simp }
  calc g.inner X Y = L X := rfl
    _ = L (∑ m, bas.repr X m • bas m) := by rw [bas.sum_repr X]
    _ = ∑ m, bas.repr X m • L (bas m) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [map_smul]
    _ = ∑ m, bas.repr X m * g.inner (bas m) Y := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]

private theorem inner_eq_sum_repr_right_core {F : Type*} [AddCommGroup F] [Module ℝ F]
    {ι : Type*} [Fintype ι] (g : InnerProductSpace.Core ℝ F)
    (bas : Module.Basis ι ℝ F) (X Y : F) :
    g.inner X Y = ∑ m, bas.repr Y m * g.inner X (bas m) := by
  classical
  rw [inner_comm g X Y, inner_eq_sum_repr_core g bas Y X]
  exact Finset.sum_congr rfl fun m _ => by rw [inner_comm g (bas m) X]

private theorem repr_eq_inner_of_orthonormal_core {F : Type*} [AddCommGroup F]
    [Module ℝ F] {ι : Type*} [Finite ι] [DecidableEq ι]
    (g : InnerProductSpace.Core ℝ F) (bas : Module.Basis ι ℝ F)
    (hON : ∀ k l, g.inner (bas k) (bas l) = if k = l then (1 : ℝ) else 0)
    (X : F) (l : ι) :
    bas.repr X l = g.inner X (bas l) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [inner_eq_sum_repr_core g bas X (bas l)]
  simp [hON]

private theorem hasDerivWithinAt_inner_of_vanishing_family_orthonormal {F : Type*} [AddCommGroup F]
    [Module ℝ F] {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : ℝ → InnerProductSpace.Core ℝ F} {e : Module.Basis ι ℝ F}
    {K : Set ℝ} {s : ℝ} {V : ℝ → F} {Z : F}
    (hON : ∀ i j, (g s).inner (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hV0 : V s = 0)
    (hF : ∀ P : F,
      HasDerivWithinAt (fun r : ℝ => (g r).inner (V r) P) ((g s).inner Z P) K s)
    (hgram : ∀ P Q : F,
      DifferentiableWithinAt ℝ (fun r : ℝ => (g r).inner P Q) K s)
    (v : F) :
    HasDerivWithinAt (fun r : ℝ => (g 0).inner (V r) v) ((g 0).inner Z v) K s := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set mu : ι → ℝ := fun l => (g 0).inner (e l) v with hmu
  have hkey : ∀ W : F,
      (g 0).inner W v = ∑ l, mu l * (g s).inner W (e l) := by
    intro W
    rw [inner_eq_sum_repr_core (g 0) e W v]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [repr_eq_inner_of_orthonormal_core (g s) e hON W l, hmu]
    ring
  set alpha : ℝ → ι → ℝ := fun r k => (g s).inner (V r) (e k) with halpha
  set dd : ℝ → ι → ι → ℝ := fun r a b =>
    (g s).inner (e a) (e b) - (g r).inner (e a) (e b) with hdd
  set gam : ℝ → ι → ℝ := fun r k => ∑ l, mu l * dd r k l with hgam
  have hdecomp : ∀ r : ℝ,
      (g 0).inner (V r) v =
        (∑ l, mu l * (g r).inner (V r) (e l)) +
          ∑ k, alpha r k * gam r k := by
    intro r
    have hexp : ∀ l,
        (g s).inner (V r) (e l) - (g r).inner (V r) (e l) =
          ∑ k, alpha r k * dd r k l := by
      intro l
      have h1 := inner_eq_sum_repr_core (g s) e (V r) (e l)
      have h2 := inner_eq_sum_repr_core (g r) e (V r) (e l)
      have hrep : ∀ k, e.repr (V r) k = alpha r k := fun k =>
        repr_eq_inner_of_orthonormal_core (g s) e hON (V r) k
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hrep k, hdd]
      ring
    have hswap : (∑ l, mu l * ∑ k, alpha r k * dd r k l) =
        ∑ k, alpha r k * gam r k := by
      have h1 : (∑ l, mu l * ∑ k, alpha r k * dd r k l)
          = ∑ l, ∑ k, mu l * (alpha r k * dd r k l) :=
        Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hgam, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hkey (V r), ← hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_add, ← hexp l]
    ring
  have halpha0 : ∀ k, alpha s k = 0 := by
    intro k
    simp only [halpha, hV0, inner_zero_left_core]
  have hgam0 : ∀ k, gam s k = 0 := by
    intro k
    simp only [hgam, hdd]
    simp
  have hddDiff : ∀ a b, DifferentiableWithinAt ℝ (fun r : ℝ => dd r a b) K s := by
    intro a b
    simp only [hdd]
    exact (differentiableWithinAt_const _).sub (hgram (e a) (e b))
  have hgamDiff : ∀ k, DifferentiableWithinAt ℝ (fun r : ℝ => gam r k) K s := by
    intro k
    have hfun : (∑ l ∈ (Finset.univ : Finset ι), fun r : ℝ => mu l * dd r k l) =
        fun r : ℝ => ∑ l, mu l * dd r k l := by
      funext r
      simp
    have h := DifferentiableWithinAt.sum (u := (Finset.univ : Finset ι))
      (fun l _ => (hddDiff k l).const_mul (mu l))
    rw [hfun] at h
    simpa only [hgam] using h
  have hddZero : ∀ a b, dd s a b = 0 := by
    intro a b
    simp only [hdd]
    simp
  have halphaTend : ∀ k, Tendsto (fun r : ℝ => alpha r k) (𝓝[K] s) (𝓝 0) := by
    intro k
    have hddTend : ∀ a b, Tendsto (fun r : ℝ => |dd r a b|) (𝓝[K] s) (𝓝 0) := by
      intro a b
      have hc : Tendsto (fun r : ℝ => dd r a b) (𝓝[K] s) (𝓝 (dd s a b)) :=
        (hddDiff a b).continuousWithinAt
      rw [hddZero a b] at hc
      simpa using hc.abs
    have hGapTend : Tendsto (fun r : ℝ => ∑ a, ∑ b, |dd r a b|)
        (𝓝[K] s) (𝓝 0) := by
      have h1 : ∀ a, Tendsto (fun r : ℝ => ∑ b, |dd r a b|)
          (𝓝[K] s) (𝓝 0) := by
        intro a
        have h := tendsto_finsetSum (Finset.univ)
          (fun b (_ : b ∈ Finset.univ) => hddTend a b)
        simpa using h
      have h := tendsto_finsetSum (Finset.univ)
        (fun a (_ : a ∈ Finset.univ) => h1 a)
      simpa using h
    have hnb : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), y ≤ 1 / 2 := by
      filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      exact le_of_lt hy
    have hev : ∀ᶠ r in 𝓝[K] s, (∑ a, ∑ b, |dd r a b|) ≤ 1 / 2 :=
      hGapTend.eventually hnb
    have hPsiTend : Tendsto
        (fun r : ℝ => 2 * ∑ l, |(g r).inner (V r) (e l)|)
        (𝓝[K] s) (𝓝 0) := by
      have hcont : ∀ l, Tendsto
          (fun r : ℝ => |(g r).inner (V r) (e l)|)
          (𝓝[K] s) (𝓝 0) := by
        intro l
        have hc : Tendsto (fun r : ℝ => (g r).inner (V r) (e l))
            (𝓝[K] s) (𝓝 ((g s).inner (V s) (e l))) :=
          (hF (e l)).continuousWithinAt
        rw [hV0] at hc
        simpa [inner_zero_left_core] using hc.abs
      have h := tendsto_finsetSum (Finset.univ)
        (fun l (_ : l ∈ Finset.univ) => hcont l)
      have h2 : Tendsto (fun r : ℝ => ∑ l, |(g r).inner (V r) (e l)|)
          (𝓝[K] s) (𝓝 0) := by simpa using h
      simpa using h2.const_mul (2 : ℝ)
    refine squeeze_zero_norm' ?_ hPsiTend
    filter_upwards [hev] with r hr
    have hbound := abs_inner_le_two_mul_sum_of_gram_close
      (g := g s) (h := g r) (e := e) hON (by simpa [hdd] using hr) (V r) k
    simpa only [halpha, Real.norm_eq_abs] using hbound
  have hH1 : HasDerivWithinAt
      (fun r : ℝ => ∑ l, mu l * (g r).inner (V r) (e l))
      (∑ l, mu l * (g s).inner Z (e l)) K s := by
    have hfun : (∑ l ∈ (Finset.univ : Finset ι),
        fun r : ℝ => mu l * (g r).inner (V r) (e l)) =
        fun r : ℝ => ∑ l, mu l * (g r).inner (V r) (e l) := by
      funext r
      simp
    have h := HasDerivWithinAt.sum (u := (Finset.univ : Finset ι))
      (fun l _ => (hF (e l)).const_mul (mu l))
    rw [hfun] at h
    simpa using h
  have hH2 : HasDerivWithinAt (fun r : ℝ => ∑ k, alpha r k * gam r k) 0 K s := by
    have hterm : ∀ k, HasDerivWithinAt (fun r : ℝ => alpha r k * gam r k) 0 K s := by
      intro k
      exact hasDerivWithinAt_zero_of_vanishing_product (halpha0 k) (hgam0 k)
        (halphaTend k) (hgamDiff k).hasDerivWithinAt
    have hfun : (∑ k ∈ (Finset.univ : Finset ι), fun r : ℝ => alpha r k * gam r k) =
        fun r : ℝ => ∑ k, alpha r k * gam r k := by
      funext r
      simp
    have h := HasDerivWithinAt.sum (u := (Finset.univ : Finset ι))
      (fun k _ => hterm k)
    rw [hfun] at h
    simpa using h
  have hsum := hH1.add hH2
  have hval : (∑ l, mu l * (g s).inner Z (e l)) + 0 =
      (g 0).inner Z v := by
    rw [add_zero, ← hkey Z]
  exact (hsum.congr (fun r _ => hdecomp r) (hdecomp s)).congr_deriv hval

theorem hasDerivWithinAt_inner_of_vanishing_family {F : Type*} [AddCommGroup F]
    [Module ℝ F] [FiniteDimensional ℝ F]
    {g : ℝ → InnerProductSpace.Core ℝ F} {K : Set ℝ} {s : ℝ} {V : ℝ → F} {Z : F}
    (hV0 : V s = 0)
    (hF : ∀ P : F,
      HasDerivWithinAt (fun r : ℝ => (g r).inner (V r) P) ((g s).inner Z P) K s)
    (hgram : ∀ P Q : F,
      DifferentiableWithinAt ℝ (fun r : ℝ => (g r).inner P Q) K s)
    (v : F) :
    HasDerivWithinAt (fun r : ℝ => (g 0).inner (V r) v) ((g 0).inner Z v) K s := by
  classical
  let _ : NormedAddCommGroup F :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ F _ _ _ (g s)
  let _ : InnerProductSpace ℝ F :=
    @InnerProductSpace.ofCore ℝ F _ _ _ (g s).toCore
  let ob := stdOrthonormalBasis ℝ F
  have hON : ∀ i j, (g s).inner (ob.toBasis i) (ob.toBasis j) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    change Inner.inner ℝ (ob.toBasis i) (ob.toBasis j) =
      if i = j then (1 : ℝ) else 0
    exact ob.inner_eq_ite i j
  exact hasDerivWithinAt_inner_of_vanishing_family_orthonormal
    (g := g) (e := ob.toBasis) hON hV0 hF hgram v

end DifferentialGeometry.Analysis
