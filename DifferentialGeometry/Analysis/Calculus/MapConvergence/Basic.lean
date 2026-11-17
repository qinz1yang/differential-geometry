module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import DifferentialGeometry.Analysis.Calculus.Inequalities
public import DifferentialGeometry.Topology.Sequences.Subsequence

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Filter _root_.Topology Set
open scoped _root_.Topology

section MapConvergence

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def mapDerivNorm (r : ℕ) (Φk Φinf : E → F) (x : E) : ℝ :=
  ‖iteratedFDeriv ℝ r (fun y => Φk y - Φinf y) x‖

theorem mapDerivNorm_nonneg (r : ℕ) (Φk Φinf : E → F) (x : E) :
    0 ≤ mapDerivNorm r Φk Φinf x :=
  norm_nonneg _

def MapCPConvergenceOn (K : Set E) (p : ℕ) (Φ : ℕ → E → F) (Φinf : E → F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
    ∀ r : ℕ, r ≤ p → ∀ x ∈ K, mapDerivNorm r (Φ k) Φinf x ≤ ε

def MapCInfConvergenceOnCompacts (U : Set E) (Φ : ℕ → E → F) (Φinf : E → F) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U → ∀ p : ℕ, MapCPConvergenceOn K p Φ Φinf

theorem MapCPConvergenceOn.mono_order {K : Set E} {p p' : ℕ} (hp : p' ≤ p)
    {Φ : ℕ → E → F} {Φinf : E → F} (h : MapCPConvergenceOn K p Φ Φinf) :
    MapCPConvergenceOn K p' Φ Φinf := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  exact ⟨k0, fun k hk r hr x hx => hk0 k hk r (hr.trans hp) x hx⟩

theorem MapCPConvergenceOn.mono_set {K K' : Set E} (hK : K' ⊆ K) {p : ℕ}
    {Φ : ℕ → E → F} {Φinf : E → F} (h : MapCPConvergenceOn K p Φ Φinf) :
    MapCPConvergenceOn K' p Φ Φinf := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  exact ⟨k0, fun k hk r hr x hx => hk0 k hk r hr x (hK hx)⟩

theorem MapCInfConvergenceOnCompacts.cPConvergenceOn {U : Set E} {Φ : ℕ → E → F} {Φinf : E → F}
    (h : MapCInfConvergenceOnCompacts U Φ Φinf) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ U) (p : ℕ) : MapCPConvergenceOn K p Φ Φinf :=
  h K hK hKU p

theorem MapCPConvergenceOn.comp_subseq {K : Set E} {p : ℕ} {Φ : ℕ → E → F} {Φinf : E → F}
    (h : MapCPConvergenceOn K p Φ Φinf) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MapCPConvergenceOn K p (fun k => Φ (φ k)) Φinf := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  exact ⟨k0, fun k hk r hr x hx => hk0 (φ k) (le_trans hk (hφ.id_le k)) r hr x hx⟩

theorem MapCInfConvergenceOnCompacts.comp_subseq {U : Set E} {Φ : ℕ → E → F} {Φinf : E → F}
    (h : MapCInfConvergenceOnCompacts U Φ Φinf) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    MapCInfConvergenceOnCompacts U (fun k => Φ (φ k)) Φinf :=
  fun K hK hKU p => (h K hK hKU p).comp_subseq hφ

theorem tendstoUniformlyOn_of_cPConvergence {K : Set E} {Φ : ℕ → E → F} {Φinf : E → F}
    (h : MapCPConvergenceOn K 0 Φ Φinf) : TendstoUniformlyOn Φ Φinf atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / 2) (by positivity)
  rw [eventually_atTop]
  refine ⟨k0, fun k hk x hx => ?_⟩
  have hb := hk0 k hk 0 le_rfl x hx
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hb
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt hb (by linarith)

theorem tendsto_of_cInf {U : Set E} {Φ : ℕ → E → F} {Φinf : E → F}
    (h : MapCInfConvergenceOnCompacts U Φ Φinf) {x : E} (hx : x ∈ U) :
    Tendsto (fun k => Φ k x) atTop (𝓝 (Φinf x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ :=
    h {x} isCompact_singleton (Set.singleton_subset_iff.mpr hx) 0 (ε / 2) (by positivity)
  refine ⟨k0, fun k hk => ?_⟩
  have hb := hk0 k hk 0 le_rfl x rfl
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hb
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hb (by linarith)

theorem mapCPConvergenceOn_of_tendstoUniformly {K : Set E} {p : ℕ}
    {Φ : ℕ → E → F} {Φinf : E → F}
    (hΦ : ∀ k, ContDiff ℝ (p : ℕ∞) (Φ k)) (hΦinf : ContDiff ℝ (p : ℕ∞) Φinf)
    (htu : ∀ r : ℕ, r ≤ p →
      TendstoUniformlyOn (fun k x => iteratedFDeriv ℝ r (Φ k) x)
        (fun x => iteratedFDeriv ℝ r Φinf x) atTop K) :
    MapCPConvergenceOn K p Φ Φinf := by
  intro ε hε
  have key : ∀ r : ℕ, r ≤ p →
      ∀ᶠ k in atTop, ∀ x ∈ K, mapDerivNorm r (Φ k) Φinf x ≤ ε := by
    intro r hr
    have h := (Metric.tendstoUniformlyOn_iff.mp (htu r hr)) ε hε
    filter_upwards [h] with k hk x hx
    have hsub : iteratedFDeriv ℝ r (fun y => Φ k y - Φinf y) x
        = iteratedFDeriv ℝ r (Φ k) x - iteratedFDeriv ℝ r Φinf x :=
      iteratedFDeriv_sub_apply (𝕜 := ℝ) (i := r) (x := x)
        ((hΦ k).contDiffAt.of_le (by exact_mod_cast hr))
        (hΦinf.contDiffAt.of_le (by exact_mod_cast hr))
    have hdist := hk x hx
    rw [dist_eq_norm, ← norm_sub_rev] at hdist
    rw [mapDerivNorm, hsub]
    exact hdist.le
  have hfin : ∀ᶠ k in atTop, ∀ r ∈ Set.Iic p, ∀ x ∈ K,
      mapDerivNorm r (Φ k) Φinf x ≤ ε :=
    (Set.finite_Iic p).eventually_all.2 (fun r hr => key r (Set.mem_Iic.mp hr))
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp hfin
  exact ⟨k0, fun k hk r hr x hx => hk0 k hk r (Set.mem_Iic.mpr hr) x hx⟩

end MapConvergence

end CheegerGromovCompactness

namespace Analysis.Calculus

open Filter _root_.Topology Set
open scoped _root_.Topology

theorem backwardForward_weighted_jet_convergence
    {α : Type*} (F : ℕ → ℝ → α → ℝ) (F₀ : ℝ → α → ℝ) (w : α → ℝ)
    (hw : ∀ x, 0 ≤ w x) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ t ∈ Icc (1 : ℝ) 3, ∀ x, |F₀ t x| ≤ B * w x)
    (hLip : ∀ s ∈ Icc (1 : ℝ) 3, ∀ t ∈ Icc (1 : ℝ) 3, ∀ x,
      |F₀ s x - F₀ t x| ≤ B * w x * |s - t|)
    (hconv : ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      ∀ t ∈ Icc (1 : ℝ) 3, ∀ x, |F i t x - F₀ t x| ≤ eta * w x)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 (1 : ℝ))) (q : ℕ) :
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ i in atTop,
      ∀ s ∈ Icc (-1 : ℝ) 0, ∀ x,
        |(a i * (-(a i)⁻¹) ^ q) * F i (1 - s / a i) x -
          (-1 : ℝ) ^ q * F₀ (1 - s) x| ≤ epsilon * w x := by
  let c : ℕ → ℝ := fun i => a i * (-(a i)⁻¹) ^ q
  let c₀ : ℝ := (-1 : ℝ) ^ q
  have hc : Tendsto c atTop (𝓝 c₀) :=
    DifferentialGeometry.Topology.Sequences.tendsto_mul_neg_inv_pow_of_tendsto_one ha q
  have hinv : Tendsto (fun i => (a i)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa only [inv_one] using ha.inv₀ one_ne_zero
  have hcabs : Tendsto (fun i => |c i|) atTop (𝓝 (1 : ℝ)) := by
    simpa only [c₀, abs_pow, abs_neg, abs_one, one_pow] using hc.abs
  have hhalf : ∀ᶠ i in atTop, (1 : ℝ) / 2 ≤ a i :=
    ((tendsto_order.1 ha).1 (1 / 2) (by norm_num)).mono fun _ hi => hi.le
  have hcoeff : ∀ᶠ i in atTop, |c i| ≤ 2 :=
    ((tendsto_order.1 hcabs).2 2 (by norm_num)).mono fun _ hi => hi.le
  have herror : Tendsto (fun i =>
      2 * B * |(a i)⁻¹ - 1| + B * |c i - c₀|) atTop (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, abs_zero, mul_zero, add_zero] using
      (((hinv.sub_const 1).abs.const_mul (2 * B)).add
        ((hc.sub_const c₀).abs.const_mul B))
  intro epsilon hepsilon
  have hsmall : ∀ᶠ i in atTop,
      2 * B * |(a i)⁻¹ - 1| + B * |c i - c₀| ≤ epsilon / 2 :=
    ((tendsto_order.1 herror).2 (epsilon / 2) (by positivity)).mono fun _ hi => hi.le
  filter_upwards [hhalf, hcoeff, hsmall, hconv (epsilon / 4) (by positivity)]
    with i hhalf_i hcoeff_i hsmall_i hconv_i
  intro s hs x
  have htheta : 1 - s / a i ∈ Icc (1 : ℝ) 3 := by
    have hapos : 0 < a i := lt_of_lt_of_le (by norm_num) hhalf_i
    have hhi : s / a i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 hapos.le
    have hlo : -(2 : ℝ) ≤ s / a i := (le_div_iff₀ hapos).2 (by nlinarith [hs.1])
    constructor <;> linarith
  have htheta₀ : 1 - s ∈ Icc (1 : ℝ) 3 := by
    constructor <;> linarith [hs.1, hs.2]
  have hweight : 0 ≤ B * w x := mul_nonneg hB (hw x)
  have htime : |F₀ (1 - s / a i) x - F₀ (1 - s) x| ≤
      B * w x * |(a i)⁻¹ - 1| :=
    (hLip _ htheta _ htheta₀ x).trans
      (mul_le_mul_of_nonneg_left
        (DifferentialGeometry.Analysis.Calculus.backwardForward_time_error_le (a i) s hs) hweight)
  have hidentity : c i * F i (1 - s / a i) x - c₀ * F₀ (1 - s) x =
      c i * (F i (1 - s / a i) x - F₀ (1 - s / a i) x) +
        c i * (F₀ (1 - s / a i) x - F₀ (1 - s) x) +
          (c i - c₀) * F₀ (1 - s) x := by ring
  change |c i * F i (1 - s / a i) x - c₀ * F₀ (1 - s) x| ≤ _
  calc
    _ = |c i * (F i (1 - s / a i) x - F₀ (1 - s / a i) x) +
        c i * (F₀ (1 - s / a i) x - F₀ (1 - s) x) +
          (c i - c₀) * F₀ (1 - s) x| := congrArg abs hidentity
    _ ≤ |c i| * |F i (1 - s / a i) x - F₀ (1 - s / a i) x| +
        |c i| * |F₀ (1 - s / a i) x - F₀ (1 - s) x| +
          |c i - c₀| * |F₀ (1 - s) x| := by
      simpa only [abs_mul] using (abs_add_le
        (c i * (F i (1 - s / a i) x - F₀ (1 - s / a i) x) +
          c i * (F₀ (1 - s / a i) x - F₀ (1 - s) x))
        ((c i - c₀) * F₀ (1 - s) x)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |c i| * ((epsilon / 4) * w x + B * w x * |(a i)⁻¹ - 1|) +
        |c i - c₀| * (B * w x) := by
      rw [mul_add]
      exact add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_left (hconv_i _ htheta x) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left htime (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (hbound _ htheta₀ x) (abs_nonneg _))
    _ ≤ 2 * ((epsilon / 4) * w x + B * w x * |(a i)⁻¹ - 1|) +
        |c i - c₀| * (B * w x) := by
      have hnonneg : 0 ≤ (epsilon / 4) * w x + B * w x * |(a i)⁻¹ - 1| :=
        add_nonneg (mul_nonneg (by positivity) (hw x))
          (mul_nonneg hweight (abs_nonneg _))
      exact add_le_add (mul_le_mul_of_nonneg_right hcoeff_i hnonneg) le_rfl
    _ = (epsilon / 2 + (2 * B * |(a i)⁻¹ - 1| + B * |c i - c₀|)) * w x := by ring
    _ ≤ epsilon * w x := mul_le_mul_of_nonneg_right (by linarith) (hw x)

end Analysis.Calculus

end DifferentialGeometry
