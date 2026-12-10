module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import DifferentialGeometry.External.TauCeti.Geometry.Manifold.MFDeriv.Curve
public import DifferentialGeometry.Geometry.Metric.Family.Basic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.AffineReparam
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.GroupTheory.GroupAction.Ring
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Interval.Set.Basic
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
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Monoid.Defs
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Interval

namespace DifferentialGeometry.Analysis.Calculus

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

noncomputable def lagrangian (g : ℝ → SmoothRiemannianMetric I M) (φ : ℝ → M → ℝ)
    (α : ℝ → M) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (g s).inner (α s)
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) α s)
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) α s) +
    φ s (α s)

noncomputable def action (g : ℝ → SmoothRiemannianMetric I M) (φ : ℝ → M → ℝ)
    (α : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ s in a..b, lagrangian g φ α s

omit [T2Space M] [CompactSpace M] in
private theorem continuousOn_kinetic
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    {c d : ℝ} (hcdle : c ≤ d) (hcd : Icc c d ⊆ D.regular)
    {α : ℝ → M} (hα : ContMDiff 𝓘(ℝ, ℝ) I 1 α) :
    ContinuousOn (fun s => (g s).inner (α s)
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) α s)
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) α s))
      (Icc c d) := by
  have hquad : Continuous (DifferentialGeometry.metricTimeBundleQuad (I := I) (M := M) g (Icc c d)) :=
    DifferentialGeometry.Geometry.Metric.Family.metricTimeBundleQuad_cont_of_metricFamilySmoothOn
      (I := I) (M := M) g hg (hcd.trans D.regular_subset)
  let cin : {t : ℝ // t ∈ Icc c d} := ⟨c, ⟨le_rfl, hcdle⟩⟩
  let f : ℝ → {t : ℝ // t ∈ Icc c d} := fun s => if h : s ∈ Icc c d then ⟨s, h⟩ else cin
  have hf : ContinuousOn f (Icc c d) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (Icc c d).domRestrict f = fun x : {t : ℝ // t ∈ Icc c d} => x := by
      funext x
      simp only [Set.domRestrict, f, dite_eq_left x.2]
    rw [heq]
    exact continuous_id
  have hvel : ContinuousOn (fun s => TauCeti.Manifold.curveVelocityLift I α s) (Icc c d) :=
    (TauCeti.Manifold.ContMDiff.continuous_curveVelocityLift (I := I) hα).continuousOn
  have hF : ContinuousOn (fun s => (f s, TauCeti.Manifold.curveVelocityLift I α s)) (Icc c d) :=
    hf.prodMk hvel
  have hkin := hquad.continuousOn.comp hF (fun s hs => by
    simp only [f, dite_eq_left hs]; exact mem_univ _)
  have hkin' : ContinuousOn (fun s => (g s).inner (α s)
      (TauCeti.Manifold.curveVelocity I α s) (TauCeti.Manifold.curveVelocity I α s)) (Icc c d) := by
    refine hkin.congr fun s hs => ?_
    simp only [Function.comp_apply, f, dite_eq_left hs, cin,
      DifferentialGeometry.metricTimeBundleQuad,
      TauCeti.Manifold.curveVelocityLift_apply]
  simpa only [DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity,
    TauCeti.Manifold.curveVelocity_apply] using hkin'

omit [T2Space M] [CompactSpace M] in
private theorem continuousOn_lagrangian
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} {φ : ℝ → M → ℝ}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    {c d : ℝ} (hcdle : c ≤ d) (hcd : Icc c d ⊆ D.regular)
    (hφ : ContinuousOn (fun p : ℝ × M => φ p.1 p.2) (Icc c d ×ˢ univ))
    {α : ℝ → M} (hα : ContMDiff 𝓘(ℝ, ℝ) I 1 α) :
    ContinuousOn (lagrangian g φ α) (Icc c d) := by
  have hkin := continuousOn_kinetic (I := I) hg hcdle hcd hα
  have hpair : ContinuousOn (fun s : ℝ => (s, α s)) (Icc c d) :=
    continuous_id.continuousOn.prodMk hα.continuous.continuousOn
  have hpot : ContinuousOn (fun s => φ s (α s)) (Icc c d) :=
    hφ.comp hpair (fun s hs => ⟨hs, mem_univ _⟩)
  exact (continuousOn_const.mul hkin).add hpot

omit [T2Space M] in
theorem eventually_exists_contDiff_clock_reparametrization_action_le
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} {φ : ℝ → M → ℝ}
    {c d v E₀ ε : ℝ}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    {U : Set ℝ} (hU : IsOpen U) (hcdU : Icc c d ⊆ U) (hUreg : U ⊆ D.regular)
    (hφ : ContinuousOn (fun p : ℝ × M => φ p.1 p.2) (U ×ˢ univ))
    (hcv : c < v) (hvd : v < d)
    (hexp : ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc c d, ∀ t ∈ Icc c d,
      ∀ (x : M) (z : TangentSpace I x),
        (g s).inner x z z ≤ Real.exp (K * |s - t|) * (g t).inner x z z)
    (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 v, c < w ∧ w < d ∧
      ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ EqOn θ id (Iic c) ∧ θ v = w ∧
        ∀ (α : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) I 1 α →
          action g φ α c w ≤ E₀ →
          action g φ (α ∘ θ) c v ≤ action g φ α c w + ε := by
  classical
  obtain ⟨K, hK, hmetric⟩ := hexp
  have hcdle : c ≤ d := hcv.le.trans hvd.le
  have hreg : Icc c d ⊆ D.regular := hcdU.trans hUreg
  have hφc : ContinuousOn (fun p : ℝ × M => φ p.1 p.2) (Icc c d ×ˢ univ) :=
    hφ.mono (prod_mono hcdU subset_rfl)
  obtain ⟨P₀, hP₀⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    hφc
  let P : ℝ := max P₀ 0
  have hP : ∀ s ∈ Icc c d, ∀ y : M, |φ s y| ≤ P := by
    intro s hs y
    have hφP : |φ s y| ≤ P₀ := by
      simpa only [Real.norm_eq_abs] using hP₀ (s, y) ⟨hs, mem_univ y⟩
    exact hφP.trans (le_max_left _ _)
  let χ : ContDiffBump v :=
    ⟨(v - c) / 4, (v - c) / 2, by linarith only [hcv], by linarith only [hcv]⟩
  let θ : ℝ → ℝ → ℝ := fun w s => s + (w - v) * χ s
  let θ' : ℝ → ℝ → ℝ := fun w s => 1 + (w - v) * deriv χ s
  have hθ (w : ℝ) : ContDiff ℝ ∞ (θ w) :=
    contDiff_id.add (contDiff_const.mul χ.contDiff)
  have hθderiv (w s : ℝ) : HasDerivAt (θ w) (θ' w s) s := by
    exact (hasDerivAt_id s).add
      (((χ.contDiff (n := 1)).differentiable (by simp)).differentiableAt.hasDerivAt.const_mul
        (w - v))
  have hθcont : Continuous (fun p : ℝ × ℝ => θ p.1 p.2) :=
    continuous_snd.add ((continuous_fst.sub continuous_const).mul
      ((χ.contDiff (n := 0)).continuous.comp continuous_snd))
  have hθ'cont : Continuous (fun p : ℝ × ℝ => θ' p.1 p.2) :=
    continuous_const.add ((continuous_fst.sub continuous_const).mul
      (((χ.contDiff (n := 1)).continuous_deriv (by simp)).comp continuous_snd))
  have hθid (w : ℝ) : EqOn (θ w) id (Iic c) := by
    intro s hs
    have hs' : s ≤ c := Set.mem_Iic.mp hs
    have hz : χ s = 0 := χ.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_nonpos (by linarith only [hs', hcv] : s - v ≤ 0)]
      dsimp only [χ]
      linarith only [hs', hcv])
    simp only [θ, hz, mul_zero, add_zero, id_eq]
  have hθv (w : ℝ) : θ w v = w := by
    have hχ : χ v = 1 := χ.eventuallyEq_one.self_of_nhds
    simp only [θ, hχ, mul_one]
    ring
  have hθc (w : ℝ) : θ w c = c := hθid w (Set.mem_Iic.mpr le_rfl)
  have hshift (w s : ℝ) : |s - θ w s| ≤ |w - v| := by
    have he : s - θ w s = -((w - v) * χ s) := by dsimp only [θ]; ring
    rw [he, abs_neg, abs_mul, abs_of_nonneg (χ.nonneg (x := s))]
    exact mul_le_of_le_one_right (abs_nonneg _) (χ.le_one (x := s))
  let Q : ℝ := max (E₀ + P * (d - c)) 0
  let η : ℝ := ε / (2 * (Q + (v - c) + 1))
  have hQ : 0 ≤ Q := le_max_right _ _
  have hη : 0 < η := by
    dsimp only [η]
    exact div_pos hε
      ((by linarith only [hQ, hcv] : (0 : ℝ) < 2 * (Q + (v - c) + 1)))
  have hsmall : η * Q + η * (v - c) ≤ ε := by
    have hden : 0 < 2 * (Q + (v - c) + 1) :=
      (by linarith only [hQ, hcv] : (0 : ℝ) < 2 * (Q + (v - c) + 1))
    have he : η * (2 * (Q + (v - c) + 1)) = ε := by
      dsimp only [η]
      exact div_mul_cancel₀ _ hden.ne'
    have h1 : η * Q ≤ η * (Q + (v - c) + 1) :=
      mul_le_mul_of_nonneg_left
        ((by linarith only [hcv] : Q ≤ Q + (v - c) + 1)) hη.le
    have h2 : η * (v - c) ≤ η * (Q + (v - c) + 1) :=
      mul_le_mul_of_nonneg_left
        ((by linarith only [hQ] : v - c ≤ Q + (v - c) + 1)) hη.le
    have h3 : ε = 2 * (η * (Q + (v - c) + 1)) := by
      rw [← he]
      ring
    linarith only [h1, h2, h3]
  have hderiv : ∀ᶠ w in 𝓝 v, ∀ s ∈ Icc c v, 0 < θ' w s ∧
      θ' w s * Real.exp (K * |w - v|) < 1 + η := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hpos := (hθ'cont.continuousAt (x := (v, s))).eventually (Ioi_mem_nhds (a := (0 : ℝ)) (by
      simp only [θ', sub_self, zero_mul, add_zero]; norm_num))
    have hfac : Continuous (fun p : ℝ × ℝ =>
        θ' p.1 p.2 * Real.exp (K * |p.1 - v|)) :=
      hθ'cont.mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_fst.sub continuous_const).abs)))
    have hlt := (hfac.continuousAt (x := (v, s))).eventually (Iio_mem_nhds (by
      simpa only [θ', sub_self, zero_mul, mul_zero, Real.exp_zero,
        add_zero, mul_one, abs_zero] using lt_add_of_pos_right (1 : ℝ) hη))
    exact hpos.and hlt
  have hpotential : ∀ᶠ w in 𝓝 v, ∀ p ∈ Icc c v ×ˢ (univ : Set M),
      φ p.1 p.2 - θ' w p.1 * φ (θ w p.1) p.2 < η := by
    apply (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually
    intro p hp
    have hpreg : p.1 ∈ Icc c d := ⟨hp.1.1, hp.1.2.trans hvd.le⟩
    have hvU : v ∈ U := hcdU ⟨hcv.le, hvd.le⟩
    have hpU : p.1 ∈ U := hcdU ⟨hp.1.1, hp.1.2.trans hvd.le⟩
    have hleft : ContinuousAt (fun z : ℝ × (ℝ × M) => φ z.2.1 z.2.2) (v, p) :=
      (hφ.continuousAt ((hU.prod (isOpen_univ : IsOpen (univ : Set M))).mem_nhds
        (show (p.1, p.2) ∈ U ×ˢ (univ : Set M) from ⟨hpU, mem_univ p.2⟩))).comp
        (f := fun z : ℝ × (ℝ × M) => z.2) (x := (v, p)) continuous_snd.continuousAt
    have hright : ContinuousAt
        (fun z : ℝ × (ℝ × M) => φ (θ z.1 z.2.1) z.2.2) (v, p) := by
      have hm : Continuous (fun z : ℝ × (ℝ × M) => (θ z.1 z.2.1, z.2.2)) :=
        (hθcont.comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)
      have he : θ v p.1 = p.1 := by simp only [θ, sub_self, zero_mul, add_zero]
      have hVθ : ContinuousAt (fun z : ℝ × M => φ z.1 z.2) (θ v p.1, p.2) := by
        simpa only [he] using
          hφ.continuousAt ((hU.prod (isOpen_univ : IsOpen (univ : Set M))).mem_nhds
            (show (p.1, p.2) ∈ U ×ˢ (univ : Set M) from ⟨hpU, mem_univ p.2⟩))
      exact hVθ.comp (f := fun z : ℝ × (ℝ × M) => (θ z.1 z.2.1, z.2.2)) (x := (v, p))
        hm.continuousAt
    have hder : Continuous (fun z : ℝ × (ℝ × M) => θ' z.1 z.2.1) :=
      hθ'cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have hsub := hleft.sub (hder.continuousAt.mul hright)
    refine hsub.eventually (p := fun y : ℝ => y < η) ?_
    apply Iio_mem_nhds
    simpa only [Pi.sub_apply, Pi.mul_apply, θ, θ', sub_self, zero_mul, add_zero, one_mul,
      Prod.mk.eta] using hη
  filter_upwards [Ioo_mem_nhds hcv hvd, hderiv, hpotential] with w hw hd hp
  refine ⟨hw.1, hw.2, θ w, hθ w, hθid w, hθv w, ?_⟩
  intro α hα hact
  have hmono : MonotoneOn (θ w) (Icc c v) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hθ w).continuous.continuousOn
      ((hθ w).differentiable (by simp)).differentiableOn
    intro s hs
    rw [(hθderiv w s).deriv]
    exact (hd s (interior_subset hs)).1.le
  have hmaps (s : ℝ) (hs : s ∈ Icc c v) : θ w s ∈ Icc c w := by
    constructor
    · simpa only [hθc w] using hmono ⟨le_rfl, hcv.le⟩ hs hs.1
    · simpa only [hθv w] using hmono hs ⟨hcv.le, le_rfl⟩ hs.2
  have hcw (s : ℝ) (hs : s ∈ Icc c w) : s ∈ Icc c d := ⟨hs.1, hs.2.trans hw.2.le⟩
  have hcvreg (s : ℝ) (hs : s ∈ Icc c v) : s ∈ Icc c d := ⟨hs.1, hs.2.trans hvd.le⟩
  have hαlagd : ContinuousOn (lagrangian g φ α) (Icc c d) :=
    continuousOn_lagrangian (I := I) hg hcdle hreg hφc hα
  have hαlag : ContinuousOn (lagrangian g φ α) (Icc c w) :=
    hαlagd.mono (fun s hs => ⟨hs.1, hs.2.trans hw.2.le⟩)
  have hpair : ContinuousOn (fun s : ℝ => (s, α s)) (Icc c w) :=
    continuous_id.continuousOn.prodMk hα.continuous.continuousOn
  have hαpot : ContinuousOn (fun s => φ s (α s)) (Icc c w) :=
    hφc.comp hpair (fun s hs => ⟨⟨hs.1, hs.2.trans hw.2.le⟩, mem_univ _⟩)
  let kinetic : ℝ → ℝ := fun s =>
    (1 / 2 : ℝ) * (g s).inner (α s)
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) α s)
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) α s)
  have hkind := continuousOn_kinetic (I := I) hg hcdle hreg hα
  have hkind' : ContinuousOn (fun s => (g s).inner (α s)
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) α s)
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity (I := I) α s))
      (Icc c w) :=
    hkind.mono (fun s hs => ⟨hs.1, hs.2.trans hw.2.le⟩)
  have hkin : ContinuousOn kinetic (Icc c w) := by
    dsimp only [kinetic]
    exact ((continuousOn_const).mul hkind')
  have hkinint : IntervalIntegrable kinetic volume c w := hkin.intervalIntegrable_of_Icc hw.1.le
  have hlagint : IntervalIntegrable (lagrangian g φ α) volume c w :=
    hαlag.intervalIntegrable_of_Icc hw.1.le
  have hpotint : IntervalIntegrable (fun s => φ s (α s)) volume c w :=
    hαpot.intervalIntegrable_of_Icc hw.1.le
  have hpotlower : -(P * (w - c)) ≤ ∫ s in c..w, φ s (α s) := by
    have hconst : IntervalIntegrable (fun _ : ℝ => -P) volume c w := intervalIntegrable_const
    have hi := intervalIntegral.integral_mono_on hw.1.le hconst hpotint
      (fun s hs => (neg_le_neg (hP s (hcw s hs) (α s))).trans
        (neg_abs_le (φ s (α s))))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_neg, neg_mul, mul_comm]
      using hi
  have hkinsum : (∫ s in c..w, kinetic s) + (∫ s in c..w, φ s (α s)) =
      action g φ α c w := by
    rw [← intervalIntegral.integral_add hkinint hpotint]
    rfl
  have hkinbound : (∫ s in c..w, kinetic s) ≤ Q := by
    have hPd : P * (w - c) ≤ P * (d - c) :=
      mul_le_mul_of_nonneg_left (by linarith only [hw.2]) (le_max_right _ _)
    have hEQ := le_max_left (E₀ + P * (d - c)) 0
    dsimp only [Q]
    linarith only [hkinsum, hact, hpotlower, hPd, hEQ]
  have hβ : ContMDiff 𝓘(ℝ, ℝ) I 1 (α ∘ θ w) :=
    hα.comp ((hθ w).of_le (by simp)).contMDiff
  have hβlagd : ContinuousOn (lagrangian g φ (α ∘ θ w)) (Icc c d) :=
    continuousOn_lagrangian (I := I) hg hcdle hreg hφc hβ
  have hβlag : ContinuousOn (lagrangian g φ (α ∘ θ w)) (Icc c v) :=
    hβlagd.mono (fun s hs => ⟨hs.1, hs.2.trans hvd.le⟩)
  have hθ'int : ContinuousOn (θ' w) (Icc c v) :=
    (hθ'cont.comp (f := fun s : ℝ => (w, s))
      (continuous_const.prodMk continuous_id)).continuousOn
  have hlagcomp := hαlag.comp (hθ w).continuous.continuousOn hmaps
  have hkincomp := hkin.comp (hθ w).continuous.continuousOn hmaps
  have hnew : ∀ s ∈ Icc c v,
      lagrangian g φ (α ∘ θ w) s ≤
        lagrangian g φ α (θ w s) * θ' w s +
          η * (kinetic (θ w s) * θ' w s) + η := by
    intro s hs
    have ht := hmaps s hs
    have hv := TauCeti.Manifold.curveVelocity_comp (𝕜 := ℝ) (I := I)
      (γ := α) (φ := θ w) (t := s) (c := θ' w s)
      (hθderiv w s) ((hα (θ w s)).mdifferentiableAt (by simp))
    have hv' : DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity
        (I := I) (α ∘ θ w) s =
          θ' w s • DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity
            (I := I) α (θ w s) := by
      simpa only [Function.comp_apply,
        DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity,
        TauCeti.Manifold.curveVelocity_apply] using hv
    have hq0 := metric_inner_self_nonneg (g (θ w s)) (α (θ w s))
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity
        (I := I) α (θ w s))
    have hm := hmetric s (hcvreg s hs) (θ w s) (hcw (θ w s) ht)
      (α (θ w s))
      (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity
        (I := I) α (θ w s))
    have hexp : Real.exp (K * |s - θ w s|) ≤ Real.exp (K * |w - v|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hshift w s) hK)
    have hm' := hm.trans (mul_le_mul_of_nonneg_right hexp hq0)
    have hk₁ := mul_le_mul_of_nonneg_left hm' (sq_nonneg (θ' w s))
    have hk₂ := mul_le_mul_of_nonneg_right (hd s hs).2.le
      (mul_nonneg (hd s hs).1.le hq0)
    have hpot := (hp (s, α (θ w s)) ⟨hs, mem_univ _⟩).le
    dsimp only [lagrangian, kinetic, Function.comp_apply]
    rw [hv']
    rw [show (g s).inner (α (θ w s))
        (θ' w s • DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity
          (I := I) α (θ w s))
        (θ' w s • DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity
          (I := I) α (θ w s)) =
      (θ' w s) ^ 2 * (g s).inner (α (θ w s))
        (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity
          (I := I) α (θ w s))
        (DifferentialGeometry.Geometry.Connection.ParallelTransport.curveVelocity
          (I := I) α (θ w s)) by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring]
    nlinarith only [hk₁, hk₂, hpot]
  have hintlag : IntervalIntegrable _ volume c v :=
    (hlagcomp.mul hθ'int).intervalIntegrable_of_Icc hcv.le
  have hintkin : IntervalIntegrable _ volume c v :=
    (hkincomp.mul hθ'int).intervalIntegrable_of_Icc hcv.le
  have hintmix : IntervalIntegrable _ volume c v := hintlag.add (hintkin.const_mul η)
  have hi := intervalIntegral.integral_mono_on (μ := volume) hcv.le
    (hβlag.intervalIntegrable_of_Icc hcv.le)
    (hintmix.add intervalIntegrable_const) hnew
  have hsub (f : ℝ → ℝ) :
      (∫ s in c..v, f (θ w s) * θ' w s) = ∫ s in c..w, f s := by
    have hh := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := c) (b := v) (f := θ w) (f' := θ' w) (g := f) (hθ w).continuous.continuousOn
      (fun s _ => hθderiv w s) (fun s hs => (hd s (by
        simpa only [min_eq_left hcv.le, max_eq_right hcv.le] using Ioo_subset_Icc_self hs)).1.le)
    simpa only [hθc w, hθv w, Function.comp_apply] using hh
  rw [intervalIntegral.integral_add hintmix intervalIntegrable_const,
    intervalIntegral.integral_add hintlag (hintkin.const_mul η),
    intervalIntegral.integral_const_mul] at hi
  simp only [Pi.mul_apply, Function.comp_apply] at hi
  rw [hsub, hsub, intervalIntegral.integral_const, smul_eq_mul] at hi
  have hscaled := mul_le_mul_of_nonneg_left hkinbound hη.le
  change action g φ (α ∘ θ w) c v ≤ _ at hi
  change action g φ (α ∘ θ w) c v ≤ _
  dsimp only [action] at hact ⊢
  dsimp only [action] at hi
  linarith only [hi, hscaled, hsmall]

end DifferentialGeometry.Analysis.Calculus
