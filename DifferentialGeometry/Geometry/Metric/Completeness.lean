module

public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
public import DifferentialGeometry.Geometry.Metric.Family.Comparison

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

open Bundle
open scoped Manifold ContDiff Bundle Topology

namespace DifferentialGeometry

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
structure RiemannianMetricComplete
    (g : SmoothRiemannianMetric I M) : Prop where
  complete :
    letI : IsManifold I 1 M :=
      IsManifold.of_le (I := I) (M := M) (n := ∞)
        (by decide : (1 : WithTop ℕ∞) ≤ ∞)
    letI : TopologicalSpace.MetrizableSpace M :=
      Manifold.metrizableSpace I M
    letI : T3Space M := inferInstance
    letI : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E
        (fun x : M => TangentSpace I x) :=
      ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
    CompleteSpace M

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem riemannianEDistOf_le_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [T2Space U] (x y : U) :
    riemannianEDistOf (I := I) g (x : M) (y : M) ≤
      riemannianEDistOf (I := I) (g.restrictOpen (I := I) U) x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun gamma => ?_
  refine le_iInf fun hgamma => ?_
  let gammaM : Path (x : M) (y : M) := gamma.map continuous_subtype_val
  have hgammaM : CMDiff 1 gammaM :=
    (contMDiff_subtype_val (I := I) (U := U)).comp hgamma
  refine iInf_le_of_le gammaM (iInf_le_of_le hgammaM ?_)
  refine MeasureTheory.lintegral_mono fun t => ?_
  apply ENNReal.ofReal_le_ofReal
  apply Real.sqrt_le_sqrt
  have hval : MDifferentiableAt I I (Subtype.val : U → M) (gamma t) :=
    ((contMDiff_subtype_val (I := I) (U := U)).contMDiffAt).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hgammaDiff : MDifferentiableAt (𝓡∂ 1) I gamma t :=
    hgamma.mdifferentiableAt (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hcomp :=
    mfderiv_comp_apply t hval hgammaDiff (1 : TangentSpace (𝓡∂ 1) t)
  rw [mfderiv_subtype_val_apply (I := I) U (gamma t)] at hcomp
  change g.inner (gamma t : M)
      (mfderiv (𝓡∂ 1) I (Subtype.val ∘ gamma) t
        (1 : TangentSpace (𝓡∂ 1) t))
      (mfderiv (𝓡∂ 1) I (Subtype.val ∘ gamma) t
        (1 : TangentSpace (𝓡∂ 1) t)) ≤
    g.inner (gamma t : M)
      (mfderiv (𝓡∂ 1) I gamma t (1 : TangentSpace (𝓡∂ 1) t))
      (mfderiv (𝓡∂ 1) I gamma t (1 : TangentSpace (𝓡∂ 1) t))
  rw [hcomp]

namespace Geometry.Metric

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem isCompact_riemannianClosedBallOf_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (p : U) (r : ℝ)
    (hK : IsCompact (riemannianClosedBallOf g (p : M) r))
    (hsub : riemannianClosedBallOf g (p : M) r ⊆ U) :
    IsCompact (riemannianClosedBallOf (g.restrictOpen U) p r) := by
  have hK' : IsCompact (Subtype.val ⁻¹' riemannianClosedBallOf g (p : M) r : Set U) :=
    U.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hK
      (by rw [Subtype.range_coe]; exact hsub)
  refine hK'.of_isClosed_subset (isClosed_riemannianClosedBallOf _ p r) ?_
  intro x hx
  exact (riemannianEDistOf_le_restrictOpen g U p x).trans hx

end Geometry.Metric

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem isCompact_closedBall_of_inner_le (g G : SmoothRiemannianMetric I M) {x : M}
    {r c : ℝ} (hc : 0 < c)
    (hcomp : ∀ y v, G.inner y v v ≤ c * g.inner y v v)
    (h : IsCompact (riemannianClosedBallOf G x r)) :
    IsCompact (riemannianClosedBallOf g x (r / Real.sqrt c)) := by
  have hsub : riemannianClosedBallOf g x (r / Real.sqrt c) ⊆
      riemannianClosedBallOf G x r := by
    intro y hy
    have hle := edistOf_le_of_quad g G hc hcomp x y
    calc
      riemannianEDistOf G x y ≤
          ENNReal.ofReal (Real.sqrt c) * riemannianEDistOf g x y := hle
      _ ≤ ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (r / Real.sqrt c) :=
        mul_le_mul' le_rfl hy
      _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg c)]
        congr 1
        field_simp [ne_of_gt (Real.sqrt_pos.2 hc)]
  exact h.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g x _) hsub

namespace RiemannianMetricComplete

omit [CompleteSpace E] in
theorem of_compact {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M) :
    RiemannianMetricComplete (I := I) g := by
  constructor
  infer_instance

omit [CompleteSpace E] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem restrictOpen_of_isClosed
    (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete (I := I) g)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U] [T2Space U]
    (hU : IsClosed (U : Set M)) :
    RiemannianMetricComplete (I := I) (g.restrictOpen (I := I) U) := by
  let : IsManifold I 1 U :=
    IsManifold.of_le (I := I) (M := U) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace U := Manifold.metrizableSpace I U
  let : T3Space U := inferInstance
  refine ⟨?_⟩
  let : RiemannianBundle (fun x : U => TangentSpace I x) :=
    ⟨(g.restrictOpen (I := I) U).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : U => TangentSpace I x) :=
    ⟨⟨(g.restrictOpen (I := I) U).inner,
      (g.restrictOpen (I := I) U).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace U := EMetricSpace.ofRiemannianMetric I U
  refine EMetric.complete_of_cauchySeq_tendsto (γ := U) fun s hs => ?_
  have hsTarget : ∀ ε > (0 : ENNReal), ∃ N,
      ∀ m, N ≤ m → ∀ n, N ≤ n →
        riemannianEDistOf (I := I) (g.restrictOpen (I := I) U)
          (s m) (s n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    change edist (s m) (s n) < ε
    exact hN m hm n hn
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  have hsSource : CauchySeq (fun n => (s n : M)) :=
    EMetric.cauchySeq_iff.mpr (by
      intro ε hε
      obtain ⟨N, hN⟩ := hsTarget ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      change riemannianEDistOf (I := I) g (s m : M) (s n : M) < ε
      exact (riemannianEDistOf_le_restrictOpen (I := I) g U (s m) (s n)).trans_lt
        (hN m hm n hn))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hsSource
  have hxU : x ∈ U :=
    hU.mem_of_tendsto hx (Filter.Eventually.of_forall fun n => (s n).2)
  exact ⟨⟨x, hxU⟩, tendsto_subtype_rng.mpr hx⟩

omit [CompleteSpace E] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem of_lower
    {g h : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g)
    {c : Real} (hc : 0 < c)
    (hlower : ∀ x : M, ∀ v : TangentSpace I x,
      c * g.inner x v v ≤ h.inner x v v) :
    RiemannianMetricComplete (I := I) h := by
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ∞)
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : TopologicalSpace.MetrizableSpace M :=
    Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  refine ⟨?_⟩
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨h.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun x : M => TangentSpace I x) :=
    ⟨h.inner, h.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let a : ENNReal := ENNReal.ofReal (Real.sqrt c)
  have ha0 : a ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 hc))
  have hatop : a ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  have hdist : ∀ x y : M,
      a * riemannianEDistOf (I := I) g x y ≤
        riemannianEDistOf (I := I) h x y := by
    intro x y
    rw [← edistOf_scale (I := I) c hc g x y]
    exact edistOf_mono (I := I) _ _ (by
      intro z v
      simpa only [scaleMetric_inner] using hlower z v) x y
  refine EMetric.complete_of_cauchySeq_tendsto (γ := M) fun s hs => ?_
  have hsTarget : ∀ ε > (0 : ENNReal), ∃ N,
      ∀ m, N ≤ m → ∀ n, N ≤ n →
        riemannianEDistOf (I := I) h (s m) (s n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    change edist (s m) (s n) < ε
    exact hN m hm n hn
  change ∃ x, Filter.Tendsto s Filter.atTop (𝓝 x)
  let : RiemannianBundle (fun x : M => TangentSpace I x) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E
      (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  have hsSource : CauchySeq s := EMetric.cauchySeq_iff.mpr (by
    intro ε hε
    have haε : 0 < a * ε := ENNReal.mul_pos ha0 (ne_of_gt hε)
    obtain ⟨N, hN⟩ := hsTarget (a * ε) haε
    refine ⟨N, fun m hm n hn => ?_⟩
    change riemannianEDistOf (I := I) g (s m) (s n) < ε
    apply (ENNReal.mul_lt_mul_iff_right ha0 hatop).mp
    exact lt_of_le_of_lt (hdist (s m) (s n)) (hN m hm n hn))
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hsSource
  exact ⟨x, hx⟩

omit [CompleteSpace E] in
theorem scaleMetric
    {g : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g)
    (c : Real) (hc : 0 < c) :
    RiemannianMetricComplete (I := I) (scaleMetric (I := I) c hc g) := by
  exact of_lower hg hc (fun x v => by rw [scaleMetric_inner])

omit [CompleteSpace E] in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
theorem of_uniformEquiv
    {g h : SmoothRiemannianMetric I M}
    (hg : RiemannianMetricComplete (I := I) g)
    {C : Real} (hC : 1 ≤ C)
    (hcomp : ∀ x : M, ∀ v : TangentSpace I x,
      C⁻¹ * g.inner x v v ≤ h.inner x v v ∧
      h.inner x v v ≤ C * g.inner x v v) :
    RiemannianMetricComplete (I := I) h := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  exact of_lower hg (c := C⁻¹) (inv_pos.mpr hCpos) (fun x v => (hcomp x v).1)

end RiemannianMetricComplete

theorem riemannianMetricComplete_of_abs_ricci_le
    [IsManifold I 1 M] (g : ℝ → SmoothRiemannianMetric I M) {a b K s t : ℝ}
    (hpde : ∀ r ∈ Set.Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (g u).inner x v w)
        ((-2 : ℝ) * metricRicciAt (g r) x (vec2 v w)) (Set.Icc a b) r)
    (hric : ∀ r ∈ Set.Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |metricRicciAt (g r) x (vec2 v v)| ≤ K * (g r).inner x v v)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hcomplete : RiemannianMetricComplete (g t)) :
    RiemannianMetricComplete (g s) := by
  have hderiv : ∀ r ∈ Set.Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun u => (g u).inner x v v) d (Set.Icc a b) r ∧
        |d| ≤ (2 * K) * (g r).inner x v v := by
    intro r hr x v
    refine ⟨_, hpde r hr x v v, ?_⟩
    rw [abs_mul, abs_neg, abs_two]
    calc
      2 * |metricRicciAt (g r) x (vec2 v v)| ≤
          2 * (K * (g r).inner x v v) :=
        mul_le_mul_of_nonneg_left (hric r hr x v) (by norm_num)
      _ = (2 * K) * (g r).inner x v v := by ring
  refine RiemannianMetricComplete.of_lower hcomplete
    (c := Real.exp (-(2 * K * |s - t|))) (Real.exp_pos _) ?_
  intro x v
  have hbound := inner_le_exp_mul_inner_of_abs_deriv_le g x v
    (fun r hr => hderiv r hr x v) ht hs
  rw [abs_sub_comm t s] at hbound
  calc
    Real.exp (-(2 * K * |s - t|)) * (g t).inner x v v ≤
        Real.exp (-(2 * K * |s - t|)) *
          (Real.exp (2 * K * |s - t|) * (g s).inner x v v) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = (g s).inner x v v := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

end DifferentialGeometry

end
