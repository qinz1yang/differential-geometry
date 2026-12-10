module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceFlowGaugeLimit
public import DifferentialGeometry.Analysis.Real.SqrtPow
public import DifferentialGeometry.Geometry.Metric.FamilySmoothness
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.PullbackScale
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.MetricFamilyGaugeLimit
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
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
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Order.MinMax
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.Linarith.Preprocessing
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open Bundle MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
theorem gauge_velocity_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)) {A : Set ℝ} (q : ℕ) {C γ : ℝ}
    (hdec : ∀ t ∈ A, ∀ x,
      (flowExtinctionTime S - t) ^ (2 + q) *
          normSq0S (S.metric t) x (2 + q) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 2 (Mf t) q x) ≤
        C * (flowExtinctionTime S - t) ^ γ)
    {t : ℝ} (htA : t ∈ A) (ht : t < flowExtinctionTime S) (x : M) :
    tensor02CovDerivNormWith q
        ((1 / (flowExtinctionTime S - t)) • Metric.Convergence.pullbackTensor02FieldCross (ψ t) (Mf t))
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t))
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) x ≤
      1 / (flowExtinctionTime S - t) *
        Real.sqrt (2 ^ (q + 2) * max C 0 * (flowExtinctionTime S - t) ^ γ) := by
  set τ := flowExtinctionTime S - t with hτ
  have hτ0 : 0 < τ := sub_pos.2 ht
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul, normalizedFlowMetric_eq S ht,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_pullback_scale, abs_of_pos (by positivity : (0 : ℝ) < 1 / τ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set Nsq := normSq0S (S.metric t) (ψ t x) (2 + q)
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 2 (Mf t) q (ψ t x)) with hNsq
  have hN0 : 0 ≤ Nsq := normSq0S_nonneg (I := I) _ _ _ _
  have hd := hdec t htA (ψ t x)
  have hsq : (Real.sqrt (1 / (2 * τ)))⁻¹ = Real.sqrt (2 * τ) := by
    rw [← Real.sqrt_inv, one_div, inv_inv]
  rw [hsq, (DifferentialGeometry.Analysis.Real.sqrt_pow_eq_pow_sqrt (2 * τ) (by positivity) (q + 2)).symm, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have hpow : (2 * τ) ^ (q + 2) = 2 ^ (q + 2) * τ ^ (2 + q) := by
    rw [mul_pow, add_comm q 2]
  rw [hpow]
  have hτγ : 0 ≤ τ ^ γ := Real.rpow_nonneg hτ0.le γ
  have h1 : τ ^ (2 + q) * Nsq ≤ max C 0 * τ ^ γ :=
    hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hτγ)
  calc 2 ^ (q + 2) * τ ^ (2 + q) * Nsq = 2 ^ (q + 2) * (τ ^ (2 + q) * Nsq) := by ring
    _ ≤ 2 ^ (q + 2) * (max C 0 * τ ^ γ) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 ^ (q + 2) * max C 0 * τ ^ γ := by ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
theorem gauge_inner_eq (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (ψ : M ≃ₘ⟮I, I⟯ M) {t : ℝ} (ht : t < flowExtinctionTime S) (x : M) (v w : TangentSpace I x) :
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) ψ).inner x v w =
      1 / (2 * (flowExtinctionTime S - t)) *
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric t) ψ).inner x v w := by
  rw [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
    normalizedFlowMetric_eq S ht, scaleMetric_inner]

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem gauge_hasDerivAt (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hTeq : T = flowExtinctionTime S) (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T) (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hψd : ∀ t ∈ Ioo t₀ T, ∀ x (v w : TangentSpace I x),
        HasDerivAt (fun s => 1 / (2 * (flowExtinctionTime S - s)) *
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric s) (ψ s)).inner x v w)
          (1 / (flowExtinctionTime S - t) *
            tracelessHessAt (S.metric t) (f t) (ψ t x)
              (vec2 (mfderiv I I (ψ t) x v) (mfderiv I I (ψ t) x w))) t)
    {t : ℝ} (ht : t ∈ Ioo t₀ T) (x : M) (v : Fin 2 → TangentSpace I x) :
    HasDerivAt (fun r => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S r) (ψ r)).inner x
        (v 0) (v 1))
      (((1 / (flowExtinctionTime S - t)) • Metric.Convergence.pullbackTensor02FieldCross (ψ t) (Mf t)) x v) t := by
  have h1 := hψd t ht x (v 0) (v 1)
  have hev : (fun r => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S r) (ψ r)).inner x
      (v 0) (v 1)) =ᶠ[𝓝 t] fun s => 1 / (2 * (flowExtinctionTime S - s)) *
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric s) (ψ s)).inner x (v 0) (v 1) := by
    have hlt : t < flowExtinctionTime S := hTeq ▸ ht.2
    filter_upwards [Iio_mem_nhds hlt] with r hr
    exact gauge_inner_eq S (ψ r) hr x (v 0) (v 1)
  refine (h1.congr_of_eventuallyEq hev).congr_deriv ?_
  have hv : (fun j => mfderiv I I (ψ t) x (v j)) =
      vec2 (mfderiv I I (ψ t) x (v 0)) (mfderiv I I (ψ t) x (v 1)) := by
    funext j
    fin_cases j <;> rfl
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply, smul_eq_mul,
    Metric.Convergence.pullbackTensor02FieldCross_apply]
  rw [hM t ⟨ht₀.1.trans ht.1, ht.2⟩, hv]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [ConnectedSpace M] in
theorem gauge_joint (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (hTeq : T = flowExtinctionTime S) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) (Ioo t₀ T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ioo t₀ T) (x : M)
    (W0 W1 : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (∞ : WithTop ℕ∞)
      (fun q : ℝ × M => (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S q.1) (ψ q.1)).inner
        q.2 (W0 q.2) (W1 q.2)) (t, x) := by
  have hreg : Ioo t₀ T ⊆ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).regular :=
    fun r hr => (⟨ht₀.1.trans hr.1, hr.2⟩ : r ∈ Ioo 0 T)
  have hg := DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.metricCLMSection_contMDiffOn hS.smoothMetric hreg
  have hP := pullbackFamily_inner_contMDiffAt (I := I) (fun r => S.metric r) isOpen_Ioo hg
    ψ hψ W0 W1 ht x
  have hlt : t < flowExtinctionTime S := hTeq ▸ ht.2
  have hc : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => 1 / (2 * (flowExtinctionTime S - q.1))) (t, x) := by
    have h1 : ContDiffAt ℝ ∞ (fun r : ℝ => 1 / (2 * (flowExtinctionTime S - r))) t := by
      have hne : 2 * (flowExtinctionTime S - t) ≠ 0 := by
        have := sub_pos.2 hlt; positivity
      exact contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_id)) hne
    exact ContMDiffAt.comp (g := fun r : ℝ => 1 / (2 * (flowExtinctionTime S - r)))
      (f := Prod.fst) (t, x) h1.contMDiffAt contMDiffAt_fst
  refine (hc.mul hP).congr_of_eventuallyEq ?_
  have hnhds : Iio (flowExtinctionTime S) ×ˢ (univ : Set M) ∈ 𝓝 (t, x) :=
    (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hlt, trivial⟩
  filter_upwards [hnhds] with q hq
  rw [gauge_inner_eq S (ψ q.1) hq.1, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner]
  rfl

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem gauge_forward_limit (h : SmoothRiemannianMetric I M)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hTeq : T = flowExtinctionTime S) (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hdecay : ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ T, ∀ x,
      (flowExtinctionTime S - t) ^ (2 + q) *
          normSq0S (S.metric t) x (2 + q) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 2 (Mf t) q x) ≤
        C * (flowExtinctionTime S - t) ^ γ)
    (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) (Ioo t₀ T ×ˢ univ))
    (hψd : ∀ t ∈ Ioo t₀ T, ∀ x (v w : TangentSpace I x),
        HasDerivAt (fun s => 1 / (2 * (flowExtinctionTime S - s)) *
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric s) (ψ s)).inner x v w)
          (1 / (flowExtinctionTime S - t) *
            tracelessHessAt (S.metric t) (f t) (ψ t x)
              (vec2 (mfderiv I I (ψ t) x v) (mfderiv I I (ψ t) x w))) t)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ T) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ kInf : SmoothRiemannianMetric I M,
      (∀ σ, -(1 / 2) * Real.log (1 - t₁ / flowExtinctionTime S) ≤ σ → ∀ x : M,
        ∀ v : TangentSpace I x, lam * h.inner x v v ≤ (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
          (normalizedFlowMetric S (flowExtinctionTime S * (1 - Real.exp (-2 * σ))))
          (ψ (flowExtinctionTime S * (1 - Real.exp (-2 * σ))))).inner x v v) ∧
      (∀ x : M, ∀ v : TangentSpace I x, lam * h.inner x v v ≤ kInf.inner x v v) ∧
      (∀ q : ℕ, ∃ B : ℝ, ∀ x : M, metricCovDerivNorm (I := I) q kInf h x ≤ B ∧
        ∀ σ, -(1 / 2) * Real.log (1 - t₁ / flowExtinctionTime S) ≤ σ →
          metricCovDerivNorm (I := I) q (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
            (normalizedFlowMetric S (flowExtinctionTime S * (1 - Real.exp (-2 * σ))))
            (ψ (flowExtinctionTime S * (1 - Real.exp (-2 * σ))))) h x ≤ B) ∧
      (∀ N : ℕ, ∃ B β : ℝ, 0 < β ∧ ∀ σ, -(1 / 2) * Real.log (1 - t₁ / flowExtinctionTime S) ≤ σ →
        ∀ q : ℕ, q ≤ N → ∀ x : M,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := I) q (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
            (normalizedFlowMetric S (flowExtinctionTime S * (1 - Real.exp (-2 * σ))))
            (ψ (flowExtinctionTime S * (1 - Real.exp (-2 * σ))))) kInf h x ≤
          B * Real.exp (-(β * σ))) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  set Tst := flowExtinctionTime S with hTst
  have hTpos : 0 < Tst := hTeq ▸ hT
  have ht₁T : t₁ < Tst := hTeq ▸ ht₁.2
  set s₁ := -(1 / 2) * Real.log (1 - t₁ / Tst) with hs₁
  have harg : 0 < 1 - t₁ / Tst := by
    rw [sub_pos, div_lt_one hTpos]; exact ht₁T
  have hθs₁ : Real.exp (-2 * s₁) = 1 - t₁ / Tst := by
    rw [hs₁, show -2 * (-(1 / 2) * Real.log (1 - t₁ / Tst)) = Real.log (1 - t₁ / Tst) by ring,
      Real.exp_log harg]
  have hθU : ∀ σ, s₁ ≤ σ → Tst * (1 - Real.exp (-2 * σ)) ∈ Ioo t₀ T := by
    intro σ hσ
    have he : Real.exp (-2 * σ) ≤ Real.exp (-2 * s₁) :=
      Real.exp_le_exp.2 (by linarith only [hσ])
    have hepos := Real.exp_pos (-2 * σ)
    rw [hθs₁] at he
    constructor
    · have ht₁le : t₁ ≤ Tst * (1 - Real.exp (-2 * σ)) := by
        have h2 : Tst * (t₁ / Tst) = t₁ := by field_simp
        nlinarith only [he, hTpos, h2]
      exact ht₁.1.trans_le ht₁le
    · rw [hTeq]; nlinarith only [hepos, hTst, hTpos]
  refine exists_metric_limit_of_reparam (I := I) h
    (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t))
    (fun t => (1 / (Tst - t)) • Metric.Convergence.pullbackTensor02FieldCross (ψ t) (Mf t)) (U := Ioo t₀ T)
    (fun t ht x W0 W1 => gauge_joint S hS hTeq ht₀ ψ hψ ht x W0 W1)
    (fun t ht x v => gauge_hasDerivAt S hTeq f Mf hM ht₀ ψ hψd ht x v)
    (fun σ => Tst * (1 - Real.exp (-2 * σ))) (fun σ => Tst * (2 * Real.exp (-2 * σ))) s₁
    (by fun_prop) (fun σ => by
      have h1 : HasDerivAt (fun σ : ℝ => -2 * σ) (-2) σ := by
        simpa using (hasDerivAt_id σ).const_mul (-2)
      have h2 := (h1.exp.const_sub 1).const_mul Tst
      convert h2 using 1
      ring) hθU ?_
  intro q
  obtain ⟨C, γ, hγ, hC⟩ := hdecay q
  refine ⟨2 * Real.sqrt (2 ^ (q + 2) * max C 0 * Tst ^ γ), γ, hγ, fun σ hσ x => ?_⟩
  have hU := hθU σ hσ
  have hlt : Tst * (1 - Real.exp (-2 * σ)) < Tst := hTeq ▸ hU.2
  have hb := gauge_velocity_bound S Mf ψ q hC (t := Tst * (1 - Real.exp (-2 * σ)))
    ⟨hU.1.le, hU.2⟩ hlt x
  have hτ : Tst - Tst * (1 - Real.exp (-2 * σ)) = Tst * Real.exp (-2 * σ) := by ring
  rw [hτ] at hb
  have hepos := Real.exp_pos (-2 * σ)
  have hτpos : 0 < Tst * Real.exp (-2 * σ) := mul_pos hTpos hepos
  rw [abs_of_pos (by positivity : (0 : ℝ) < Tst * (2 * Real.exp (-2 * σ)))]
  calc Tst * (2 * Real.exp (-2 * σ)) * tensor02CovDerivNormWith q
        ((1 / (Tst - Tst * (1 - Real.exp (-2 * σ)))) •
          Metric.Convergence.pullbackTensor02FieldCross (ψ (Tst * (1 - Real.exp (-2 * σ))))
            (Mf (Tst * (1 - Real.exp (-2 * σ)))))
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S (Tst * (1 - Real.exp (-2 * σ))))
          (ψ (Tst * (1 - Real.exp (-2 * σ)))))
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S (Tst * (1 - Real.exp (-2 * σ))))
          (ψ (Tst * (1 - Real.exp (-2 * σ))))) x
      ≤ Tst * (2 * Real.exp (-2 * σ)) * (1 / (Tst * Real.exp (-2 * σ)) *
          Real.sqrt (2 ^ (q + 2) * max C 0 * (Tst * Real.exp (-2 * σ)) ^ γ)) := by
        rw [hτ]
        exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * Real.sqrt (2 ^ (q + 2) * max C 0 * (Tst * Real.exp (-2 * σ)) ^ γ) := by
        field_simp
    _ = 2 * Real.sqrt (2 ^ (q + 2) * max C 0 * Tst ^ γ) * Real.exp (-(γ * σ)) := by
        rw [Real.mul_rpow hTpos.le hepos.le, ← Real.exp_mul,
          show 2 ^ (q + 2) * max C 0 * (Tst ^ γ * Real.exp (-2 * σ * γ)) =
            (2 ^ (q + 2) * max C 0 * Tst ^ γ) * Real.exp (-(γ * σ)) ^ 2 by
              rw [← Real.exp_nat_mul]; ring_nf,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le]
        ring

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem gauge_backward_bounds (h : SmoothRiemannianMetric I M)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hTeq : T = flowExtinctionTime S) (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hdecay : ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ T, ∀ x,
      (flowExtinctionTime S - t) ^ (2 + q) *
          normSq0S (S.metric t) x (2 + q) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 2 (Mf t) q x) ≤
        C * (flowExtinctionTime S - t) ^ γ)
    (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) (Ioo t₀ T ×ˢ univ))
    (hψd : ∀ t ∈ Ioo t₀ T, ∀ x (v w : TangentSpace I x),
        HasDerivAt (fun s => 1 / (2 * (flowExtinctionTime S - s)) *
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric s) (ψ s)).inner x v w)
          (1 / (flowExtinctionTime S - t) *
            tracelessHessAt (S.metric t) (f t) (ψ t x)
              (vec2 (mfderiv I I (ψ t) x v) (mfderiv I I (ψ t) x w))) t)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo t₀ T) :
    ∃ lam : ℝ, 0 < lam ∧
      (∀ σ, 0 ≤ σ → ∀ x : M, ∀ v : TangentSpace I x, lam * h.inner x v v ≤
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S (t₀ + (t₁ - t₀) * Real.exp (-σ)))
          (ψ (t₀ + (t₁ - t₀) * Real.exp (-σ)))).inner x v v) ∧
      (∀ q : ℕ, ∃ B : ℝ, ∀ x : M, ∀ σ, 0 ≤ σ →
          metricCovDerivNorm (I := I) q (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric
            (normalizedFlowMetric S (t₀ + (t₁ - t₀) * Real.exp (-σ)))
            (ψ (t₀ + (t₁ - t₀) * Real.exp (-σ)))) h x ≤ B) := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  set Tst := flowExtinctionTime S with hTst
  have hd10 : 0 < t₁ - t₀ := sub_pos.2 ht₁.1
  have ht₁T : t₁ < Tst := hTeq ▸ ht₁.2
  have hθU : ∀ σ, 0 ≤ σ → t₀ + (t₁ - t₀) * Real.exp (-σ) ∈ Ioo t₀ T := by
    intro σ hσ
    have he1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hσ])
    have he0 := Real.exp_pos (-σ)
    constructor
    · nlinarith only [he0, hd10]
    · nlinarith only [he1, hd10, ht₁.2]
  have hbdv : ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ σ, 0 ≤ σ → ∀ x : M,
      |(fun σ => -((t₁ - t₀) * Real.exp (-σ))) σ| * tensor02CovDerivNormWith (I := I) q
        ((fun t => (1 / (Tst - t)) • Metric.Convergence.pullbackTensor02FieldCross (ψ t) (Mf t))
          ((fun σ => t₀ + (t₁ - t₀) * Real.exp (-σ)) σ))
        ((fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t))
          ((fun σ => t₀ + (t₁ - t₀) * Real.exp (-σ)) σ))
        ((fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t))
          ((fun σ => t₀ + (t₁ - t₀) * Real.exp (-σ)) σ)) x ≤
        C * Real.exp (-(γ * σ)) := by
    intro q
    obtain ⟨C, γ, hγ, hC⟩ := hdecay q
    set τ₁ := Tst - t₁ with hτ₁
    set τ₀ := Tst - t₀ with hτ₀
    have hτ₁pos : 0 < τ₁ := sub_pos.2 ht₁T
    refine ⟨(t₁ - t₀) * (1 / τ₁ * Real.sqrt (2 ^ (q + 2) * max C 0 * τ₀ ^ γ)), 1, one_pos,
      fun σ hσ x => ?_⟩
    have hU := hθU σ hσ
    have hlt : t₀ + (t₁ - t₀) * Real.exp (-σ) < Tst := hTeq ▸ hU.2
    have hb := gauge_velocity_bound S Mf ψ q hC (t := t₀ + (t₁ - t₀) * Real.exp (-σ))
      ⟨hU.1.le, hU.2⟩ hlt x
    set τ := Tst - (t₀ + (t₁ - t₀) * Real.exp (-σ)) with hτ
    have he1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hσ])
    have he0 := Real.exp_pos (-σ)
    have hτ1 : τ₁ ≤ τ := by rw [hτ, hτ₁]; nlinarith only [he1, hd10]
    have hτ0 : τ ≤ τ₀ := by rw [hτ, hτ₀]; nlinarith only [he0, hd10]
    have hτpos : 0 < τ := hτ₁pos.trans_le hτ1
    have hb2 : 1 / τ * Real.sqrt (2 ^ (q + 2) * max C 0 * τ ^ γ) ≤
        1 / τ₁ * Real.sqrt (2 ^ (q + 2) * max C 0 * τ₀ ^ γ) := by
      refine mul_le_mul (one_div_le_one_div_of_le hτ₁pos hτ1) (Real.sqrt_le_sqrt ?_)
        (Real.sqrt_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hτpos.le hτ0 hγ.le) (by positivity)
    rw [abs_neg, abs_of_pos (mul_pos hd10 he0), show Real.exp (-(1 * σ)) = Real.exp (-σ) by
      rw [one_mul]]
    calc (t₁ - t₀) * Real.exp (-σ) * tensor02CovDerivNormWith q
          ((1 / (Tst - (t₀ + (t₁ - t₀) * Real.exp (-σ)))) •
            Metric.Convergence.pullbackTensor02FieldCross (ψ (t₀ + (t₁ - t₀) * Real.exp (-σ)))
              (Mf (t₀ + (t₁ - t₀) * Real.exp (-σ))))
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S (t₀ + (t₁ - t₀) * Real.exp (-σ)))
            (ψ (t₀ + (t₁ - t₀) * Real.exp (-σ))))
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S (t₀ + (t₁ - t₀) * Real.exp (-σ)))
            (ψ (t₀ + (t₁ - t₀) * Real.exp (-σ)))) x
        ≤ (t₁ - t₀) * Real.exp (-σ) *
            (1 / τ₁ * Real.sqrt (2 ^ (q + 2) * max C 0 * τ₀ ^ γ)) :=
          mul_le_mul_of_nonneg_left (hb.trans hb2) (by positivity)
      _ = _ := by ring
  obtain ⟨lam, hlam, _kInf, hlo, -, hbd, -⟩ := exists_metric_limit_of_reparam (I := I) h
    (fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t))
    (fun t => (1 / (Tst - t)) • Metric.Convergence.pullbackTensor02FieldCross (ψ t) (Mf t)) (U := Ioo t₀ T)
    (fun t ht x W0 W1 => gauge_joint S hS hTeq ht₀ ψ hψ ht x W0 W1)
    (fun t ht x v => gauge_hasDerivAt S hTeq f Mf hM ht₀ ψ hψd ht x v)
    (fun σ => t₀ + (t₁ - t₀) * Real.exp (-σ)) (fun σ => -((t₁ - t₀) * Real.exp (-σ))) 0
    (by fun_prop) (fun σ => by
      have h2 := ((hasDerivAt_neg σ).exp.const_mul (t₁ - t₀)).const_add t₀
      convert h2 using 1
      ring) hθU hbdv
  exact ⟨lam, hlam, hlo, fun q => by
    obtain ⟨B, hB⟩ := hbd q
    exact ⟨B, fun x σ hσ => (hB x).2 σ hσ⟩⟩

omit [NeZero (Module.finrank ℝ E)] [ConnectedSpace M] in
theorem gauge_limit_bounds
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hTeq : T = flowExtinctionTime S) (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hdecay : ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ T, ∀ x,
      (flowExtinctionTime S - t) ^ (2 + q) *
          normSq0S (S.metric t) x (2 + q) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 2 (Mf t) q x) ≤
        C * (flowExtinctionTime S - t) ^ γ)
    (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) (Ioo t₀ T ×ˢ univ))
    (hψd : ∀ t ∈ Ioo t₀ T, ∀ x (v w : TangentSpace I x),
        HasDerivAt (fun s => 1 / (2 * (flowExtinctionTime S - s)) *
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric s) (ψ s)).inner x v w)
          (1 / (flowExtinctionTime S - t) *
            tracelessHessAt (S.metric t) (f t) (ψ t x)
              (vec2 (mfderiv I I (ψ t) x v) (mfderiv I I (ψ t) x w))) t)
 :
    ∃ lam : ℝ, 0 < lam ∧ ∃ kInf : SmoothRiemannianMetric I M,
      (∀ t ∈ Ico t₀ T, ∀ x (v : TangentSpace I x), lam * (S.metric 0).inner x v v ≤
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)).inner x v v) ∧
      (∀ x (v : TangentSpace I x), lam * (S.metric 0).inner x v v ≤ kInf.inner x v v) ∧
      (∀ q : ℕ, ∃ B : ℝ, (∀ x, metricCovDerivNorm q kInf (S.metric 0) x ≤ B) ∧
        ∀ t ∈ Ico t₀ T, ∀ x, metricCovDerivNorm q
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) (S.metric 0) x ≤ B) ∧
      (∀ N : ℕ, ∃ B β : ℝ, 0 < β ∧ ∀ t ∈ Ico t₀ T, ∀ q ≤ N, ∀ x,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf
          (S.metric 0) x ≤ B * (flowExtinctionTime S - t) ^ β) := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
  set h := S.metric 0 with hh
  set Tst := flowExtinctionTime S with hTst
  have hTpos : 0 < Tst := hTeq ▸ hT
  set t₁ := (t₀ + T) / 2 with ht₁def
  have ht₁ : t₁ ∈ Ioo t₀ T :=
    ⟨by linarith only [ht₀.2, ht₁def], by linarith only [ht₀.2, ht₁def]⟩
  have ht₁T : t₁ < Tst := hTeq ▸ ht₁.2
  obtain ⟨lamA, hlamA, kInf, hloA, hloInf, hbdA, hrateA⟩ :=
    gauge_forward_limit h S hS hTeq f Mf hM ht₀ hdecay ψ hψ hψd ht₁
  obtain ⟨lamB, hlamB, hloB, hbdB⟩ :=
    gauge_backward_bounds h S hS hTeq f Mf hM ht₀ hdecay ψ hψ hψd ht₁
  set K : ℝ → SmoothRiemannianMetric I M :=
    fun t => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t) with hK
  obtain ⟨C₀, hC₀⟩ := DifferentialGeometry.Geometry.Metric.Convergence.metricUniformEquivalentOn_of_compact (I := I) h (K t₀)
  have hC₀1 : 1 ≤ C₀ := hC₀.1
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le one_pos hC₀1
  have hfwd : ∀ t, t₁ ≤ t → t < T → ∃ σ, -(1 / 2) * Real.log (1 - t₁ / Tst) ≤ σ ∧
      Tst * (1 - Real.exp (-2 * σ)) = t ∧
      Real.exp (-2 * σ) = (Tst - t) / Tst := by
    intro t ht1 htT
    have htT' : t < Tst := hTeq ▸ htT
    have harg : 0 < 1 - t / Tst := by rw [sub_pos, div_lt_one hTpos]; exact htT'
    refine ⟨-(1 / 2) * Real.log (1 - t / Tst), ?_, ?_, ?_⟩
    · have hle : 1 - t / Tst ≤ 1 - t₁ / Tst := by
        have hdiv : t₁ / Tst ≤ t / Tst := div_le_div_of_nonneg_right ht1 hTpos.le
        linarith only [hdiv]
      have hlog := Real.log_le_log harg hle
      linarith only [hlog]
    · rw [show -2 * (-(1 / 2) * Real.log (1 - t / Tst)) = Real.log (1 - t / Tst) by ring,
        Real.exp_log harg]
      field_simp
      ring
    · rw [show -2 * (-(1 / 2) * Real.log (1 - t / Tst)) = Real.log (1 - t / Tst) by ring,
        Real.exp_log harg]
      field_simp
  have hbwd : ∀ t, t₀ < t → t ≤ t₁ → ∃ σ, 0 ≤ σ ∧ t₀ + (t₁ - t₀) * Real.exp (-σ) = t := by
    intro t ht0 ht1
    have hd : 0 < t₁ - t₀ := sub_pos.2 ht₁.1
    have hr0 : 0 < (t - t₀) / (t₁ - t₀) := div_pos (sub_pos.2 ht0) hd
    have hr1 : (t - t₀) / (t₁ - t₀) ≤ 1 := by rw [div_le_one hd]; linarith only [ht1]
    refine ⟨-Real.log ((t - t₀) / (t₁ - t₀)), ?_, ?_⟩
    · have hlog := Real.log_nonpos hr0.le hr1; linarith only [hlog]
    · rw [neg_neg, Real.exp_log hr0]
      field_simp
      ring
  set lam := min (min lamA lamB) C₀⁻¹ with hlam
  have hlam0 : 0 < lam := lt_min (lt_min hlamA hlamB) (inv_pos.2 hC₀pos)
  have hhnn : ∀ x (v : TangentSpace I x), 0 ≤ h.inner x v v := by
    intro x v
    by_cases hv : v = 0
    · subst hv; simp
    · exact (h.pos x v hv).le
  have hlowAll : ∀ t ∈ Ico t₀ T, ∀ x (v : TangentSpace I x), lam * h.inner x v v ≤
      (K t).inner x v v := by
    intro t ht x v
    have hv := hhnn x v
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      have hC0v := (hC₀.2 x (Set.mem_univ x) v).1
      have hlamC : lam ≤ C₀⁻¹ := min_le_right _ _
      nlinarith only [hC0v, hlamC, hv, hK]
    · rcases le_or_gt t t₁ with h1 | h1
      · obtain ⟨σ, hσ, rfl⟩ := hbwd t h0 h1
        have hB := hloB σ hσ x v
        have hlamB' : lam ≤ lamB := (min_le_left _ _).trans (min_le_right _ _)
        change lam * h.inner x v v ≤
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S (t₀ + (t₁ - t₀) * Real.exp (-σ)))
            (ψ (t₀ + (t₁ - t₀) * Real.exp (-σ)))).inner x v v
        nlinarith only [hB, hlamB', hv, hK]
      · obtain ⟨σ, hσ, hσt, -⟩ := hfwd t h1.le ht.2
        have h2 := hloA σ hσ x v
        rw [hσt] at h2
        have hlamA' : lam ≤ lamA := (min_le_left _ _).trans (min_le_left _ _)
        change lam * h.inner x v v ≤
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)).inner x v v
        nlinarith only [h2, hlamA', hv, hK]
  have hlowInf' : ∀ x (v : TangentSpace I x), lam * h.inner x v v ≤ kInf.inner x v v := by
    intro x v
    have hInf := hloInf x v
    have hv := hhnn x v
    have hlamA' : lam ≤ lamA := (min_le_left _ _).trans (min_le_left _ _)
    nlinarith only [hInf, hlamA', hv]
  have hbdAll : ∀ q : ℕ, ∃ B : ℝ, (∀ x, metricCovDerivNorm q kInf h x ≤ B) ∧
      ∀ t ∈ Ico t₀ T, ∀ x, metricCovDerivNorm q (K t) h x ≤ B := by
    intro q
    obtain ⟨BA, hBA⟩ := hbdA q
    obtain ⟨BB, hBB⟩ := hbdB q
    obtain ⟨B0, hB0⟩ := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDerivNorm_bddOn (I := I) isCompact_univ q (K t₀) h
    refine ⟨max (max BA BB) B0, fun x => ((hBA x).1).trans (le_trans (le_max_left _ _)
      (le_max_left _ _)), fun t ht x => ?_⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      exact (hB0 x (Set.mem_univ x)).trans (le_max_right _ _)
    · rcases le_or_gt t t₁ with h1 | h1
      · obtain ⟨σ, hσ, rfl⟩ := hbwd t h0 h1
        exact (hBB x σ hσ).trans ((le_max_right _ _).trans (le_max_left _ _))
      · obtain ⟨σ, hσ, hσt, -⟩ := hfwd t h1.le ht.2
        have := (hBA x).2 σ hσ
        rw [hσt] at this
        exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨lam, hlam0, kInf, hlowAll, hlowInf', hbdAll, fun N => ?_⟩
  obtain ⟨B, β, hβ, hB⟩ := hrateA N
  have hex : ∀ q ∈ Finset.range (N + 1), ∃ Bq : ℝ, (∀ x, metricCovDerivNorm q kInf h x ≤ Bq) ∧
      ∀ t ∈ Ico t₀ T, ∀ x, metricCovDerivNorm q (K t) h x ≤ Bq := fun q _ => hbdAll q
  choose Bq hBq using hex
  set D := ∑ q ∈ (Finset.range (N + 1)).attach, max (Bq q.1 q.2) 0 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => le_max_right _ _
  set τ₁ := Tst - t₁ with hτ₁
  have hτ₁pos : 0 < τ₁ := sub_pos.2 ht₁T
  refine ⟨max (|B| / Tst ^ (β / 2)) (2 * D / τ₁ ^ (β / 2)), β / 2, by positivity,
    fun t ht q hq x => ?_⟩
  have htT' : t < Tst := hTeq ▸ ht.2
  have hτpos : 0 < Tst - t := sub_pos.2 htT'
  rcases lt_or_ge t t₁ with h1 | h1
  · have hqmem : q ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    have h2 := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricDerivNorm_le_covNorm_add (I := I) q (K t) kInf h x
    have hb1 := (hBq q hqmem).2 t ht x
    have hb2 := (hBq q hqmem).1 x
    have hBqD : max (Bq q hqmem) 0 ≤ D :=
      Finset.single_le_sum (f := fun q : {q // q ∈ Finset.range (N + 1)} => max (Bq q.1 q.2) 0)
        (fun _ _ => le_max_right _ _) (Finset.mem_attach _ ⟨q, hqmem⟩)
    have hτle : τ₁ ^ (β / 2) ≤ (Tst - t) ^ (β / 2) :=
      Real.rpow_le_rpow hτ₁pos.le (by linarith only [h1, hτ₁]) (by positivity)
    have hτ₁β : 0 < τ₁ ^ (β / 2) := Real.rpow_pos_of_pos hτ₁pos _
    calc DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (K t) kInf h x ≤ 2 * D := by
          linarith only [h2, hb1, hb2, hBqD, le_max_left (Bq q hqmem) 0]
      _ = 2 * D / τ₁ ^ (β / 2) * τ₁ ^ (β / 2) := by field_simp
      _ ≤ 2 * D / τ₁ ^ (β / 2) * (Tst - t) ^ (β / 2) :=
          mul_le_mul_of_nonneg_left hτle (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · obtain ⟨σ, hσ, hσt, hexp⟩ := hfwd t h1 ht.2
    have h2 := hB σ hσ q hq x
    rw [hσt] at h2
    have hexpβ : Real.exp (-(β * σ)) = ((Tst - t) / Tst) ^ (β / 2) := by
      rw [← hexp, ← Real.exp_mul]
      congr 1
      ring
    rw [hexpβ, Real.div_rpow hτpos.le hTpos.le] at h2
    have hTβ : 0 < Tst ^ (β / 2) := Real.rpow_pos_of_pos hTpos _
    calc DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (K t) kInf h x ≤ B * ((Tst - t) ^ (β / 2) / Tst ^ (β / 2)) := h2
      _ ≤ |B| / Tst ^ (β / 2) * (Tst - t) ^ (β / 2) := by
          rw [mul_div_assoc', div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)) hTβ.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

theorem surfaceFlow_gauge_limit_round (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) (hTeq : T = flowExtinctionTime S)
    (f : ℝ → C^∞⟮I, M; ℝ⟯)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2) (Ioo 0 T ×ˢ univ))
    (hfeq : ∀ t ∈ Ico 0 T, (∫ x, f t x ∂riemannianVolumeMeasure I M (S.metric t)) = 0 ∧
      ∀ x, ΔG (S.metric t) (f t) x = S.scalar t x - 1 / (flowExtinctionTime S - t))
    (Mf : ℝ → TensorField.Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2)
    (hM : ∀ t ∈ Ioo 0 T, ∀ x, Mf t x = tracelessHessAt (S.metric t) (f t) x)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T)
    (hdecay : ∀ q : ℕ, ∃ C γ : ℝ, 0 < γ ∧ ∀ t ∈ Ico t₀ T, ∀ x,
      (flowExtinctionTime S - t) ^ (2 + q) *
          normSq0S (S.metric t) x (2 + q) (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (S.metric t) 2 (Mf t) q x) ≤
        C * (flowExtinctionTime S - t) ^ γ)
    (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M)) (hψ0 : ∀ x, ψ t₀ x = x)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => ψ q.1 q.2) (Ioo t₀ T ×ˢ univ))
    (hψc : ∀ x, ContinuousWithinAt (fun s => ψ s x) (Ici t₀) t₀)
    (hψd : ∀ t ∈ Ioo t₀ T, ∀ x (v w : TangentSpace I x),
        HasDerivAt (fun s => 1 / (2 * (flowExtinctionTime S - s)) *
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (S.metric s) (ψ s)).inner x v w)
          (1 / (flowExtinctionTime S - t) *
            tracelessHessAt (S.metric t) (f t) (ψ t x)
              (vec2 (mfderiv I I (ψ t) x v) (mfderiv I I (ψ t) x w))) t)
    {c : ℝ} (hc : 0 < c)
    (hlow : ∀ t ∈ Ico 0 T, ∀ x, c ≤ S.scalar t x * (2 * (flowExtinctionTime S - t))) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ kInf : SmoothRiemannianMetric I M,
      (∀ t ∈ Ico t₀ T, ∀ x (v : TangentSpace I x), lam * (S.metric 0).inner x v v ≤
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)).inner x v v) ∧
      (∀ q : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₀ T, ∀ x, metricCovDerivNorm q
        (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) (S.metric 0) x ≤ B) ∧
      (∀ N : ℕ, ∃ B β : ℝ, 0 < β ∧ ∀ t ∈ Ico t₀ T, ∀ q ≤ N, ∀ x,
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm q (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf
          (S.metric 0) x ≤ B * (flowExtinctionTime S - t) ^ β) ∧
      ∀ x, metricScalarAt kInf x = 2 := by
  refine (fun (_ : ∀ x, ψ t₀ x = x) (_ : ∀ x, ContinuousWithinAt (fun s => ψ s x) (Ici t₀) t₀)
    (_ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => f q.1 q.2)
      (Ioo 0 T ×ˢ univ)) => ?_) hψ0 hψc hf
  obtain ⟨lam, hlam, kInf, hlo, -, hbd, hrate⟩ :=
    gauge_limit_bounds S hS hTeq f Mf hM ht₀ hdecay ψ hψ hψd
  obtain ⟨C₀, γ₀, hγ₀, hC₀⟩ := hdecay 0
  have hR := gauge_limit_round_scalar hdim S hS hscal hTeq f hfeq Mf hM ht₀ hγ₀ hC₀ ψ hc hlow
    hlam kInf hlo hbd hrate
  refine ⟨lam, hlam, kInf, hlo, fun q => ?_, hrate, hR⟩
  obtain ⟨B, -, hB⟩ := hbd q
  exact ⟨B, hB⟩

end DifferentialGeometry.Geometry
