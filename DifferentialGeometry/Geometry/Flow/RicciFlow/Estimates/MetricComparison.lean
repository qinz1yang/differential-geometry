module

public import DifferentialGeometry.Analysis.Calculus.SmoothExtension.BoundaryDerivLimit
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Family.Comparison
public import DifferentialGeometry.Geometry.Metric.Variation.TimeDerivativeBounds

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

open scoped _root_.Manifold ContDiff _root_.Bundle _root_.Topology

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank Real E)] [CompleteSpace E] [I.Boundaryless]
  [SigmaCompactSpace M] [T2Space M] in
omit [IsManifold I 1 M] in
private theorem tensor_eval_cont
    {K : Set Real}
    {A : (t : Real) → (x : M) →
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x}
    (hA : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K A)
    (x : M) (v w : TangentSpace I x) :
    ContinuousOn (fun s : Real ↦ A s x (vec2 v w)) K := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hA.eval_continuous (P := {s : Real // s ∈ K}) (τ := Subtype.val)
    (b := fun _ ↦ x) continuous_subtype_val (fun p ↦ p.2) continuous_const
    (v := fun i _ ↦ vec2 v w i) (fun _ ↦ continuous_const)

section

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricPDE_Icc
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {a b : Real}
    (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) :
    ∀ t ∈ Set.Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : Real ↦ (S.metric s).inner x v w)
        ((-2 : Real) * ricciTensor (I := I) (S.metric t) x v w)
        (Set.Icc a b) t := by
  have hmetricCont : ∀ x : M, ∀ v w : TangentSpace I x,
      ContinuousOn (fun s : Real ↦ (S.metric s).inner x v w)
        (Set.Icc a b) := by
    intro x v w
    refine (tensor_eval_cont (I := I) hS.smoothMetric.metricTensor_cont x v w).mono ?_
    exact hslab
  have hricCont : ∀ x : M, ∀ v w : TangentSpace I x,
      ContinuousOn
        (fun s : Real ↦
          (-2 : Real) * ricciTensor (I := I) (S.metric s) x v w)
        (Set.Icc a b) := by
    intro x v w
    have hcont := (tensor_eval_cont (I := I) hS.ricciCont x v w).mono hslab
    refine (hcont.congr fun s _ ↦ ?_).const_mul (-2)
    simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply,
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
    exact (metricRicciAt_apply_eq_ricciTensor (S.metric s) x v w).symm
  intro t ht x v w
  apply Analysis.Calculus.SmoothExtension.hasDerivWithinAt_Icc_of_hasDerivAt_Ioo
    (hmetricCont x v w) (hricCont x v w) ?_ ht
  intro s hs
  have hraw := metricDerivAt (I := I) S hS (⟨s, hreg hs⟩ : Analysis.TimeInterval.RealTimeInterval.RegularTime D) x v w
  simpa [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor] using hraw

end

omit [NeZero (Module.finrank Real E)] [SigmaCompactSpace M] in
theorem metric_inner_antitoneOn_of_ricci_nonnegative
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {a b : Real}
    (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioc a b ⊆ D.regular)
    (hRic : ∀ t ∈ Set.Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      0 ≤ ricciTensor (I := I) (S.metric t) x v v)
    (x : M) (v : TangentSpace I x) :
    AntitoneOn (fun t : Real ↦ (S.metric t).inner x v v)
      (Set.Icc a b) := by
  have hpde := metricPDE_Icc (I := I) S hS hslab
    (fun t ht => hreg ⟨ht.1, ht.2.le⟩)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
  · intro t ht
    exact (hpde t ht x v v).continuousWithinAt
  · intro t ht
    exact (hpde t (interior_subset ht) x v v).mono interior_subset
  · intro t ht
    have hnonneg := hRic t (interior_subset ht) x v
    nlinarith

section

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem edistCont_Icc
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {a b K : Real}
    (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular)
    (hric : ∀ t ∈ Set.Icc a b, ∀ x : M,
      ∀ v : TangentSpace I x,
        |ricciTensor (I := I) (S.metric t) x v v| ≤
          K * (S.metric t).inner x v v)
    (O : M) :
    ContinuousOn
      (fun p : Real × M ↦
        riemannianEDistOf (I := I) (S.metric p.1) O p.2)
      (Set.Icc a b ×ˢ (Set.univ : Set M)) := by
  have hpde := metricPDE_Icc (I := I) S hS hslab hreg
  intro p hp
  let A : Real × M → Real := fun q ↦ 2 * K * |q.1 - p.1|
  let d₀ : Real × M → ENNReal := fun q ↦
    riemannianEDistOf (I := I) (S.metric p.1) O q.2
  have hA : Continuous A :=
    continuous_const.mul (continuous_fst.sub continuous_const).abs
  have hd₀ : Continuous d₀ := by
    have hdist : Continuous (fun y : M ↦
        riemannianEDistOf (I := I) (S.metric p.1) O y) := by
      unfold riemannianEDistOf
      exact DifferentialGeometry.Geometry.Comparison.Distance.continuous_riemannianEDist
        (I := I) (S.metric p.1) O
    exact hdist.comp continuous_snd
  have hlo : Continuous (fun q : Real × M ↦
      ENNReal.ofReal (Real.sqrt (Real.exp (-A q)))) :=
    ENNReal.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (Real.continuous_exp.comp hA.neg))
  have hhi : Continuous (fun q : Real × M ↦
      ENNReal.ofReal (Real.sqrt (Real.exp (A q)))) :=
    ENNReal.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (Real.continuous_exp.comp hA))
  have hlo_mul : Continuous (fun q : Real × M ↦
      ENNReal.ofReal (Real.sqrt (Real.exp (-A q))) * d₀ q) :=
    hlo.ennreal_mul hd₀
      (fun q ↦ Or.inl (ne_of_gt
        (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 (Real.exp_pos _)))))
      (fun _ ↦ Or.inr ENNReal.ofReal_ne_top)
  have hhi_mul : Continuous (fun q : Real × M ↦
      ENNReal.ofReal (Real.sqrt (Real.exp (A q))) * d₀ q) :=
    hhi.ennreal_mul hd₀
      (fun q ↦ Or.inl (ne_of_gt
        (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.2 (Real.exp_pos _)))))
      (fun _ ↦ Or.inr ENNReal.ofReal_ne_top)
  have hderiv : ∀ r ∈ Set.Icc a b, ∀ y : M, ∀ v : TangentSpace I y,
      ∃ d : ℝ, HasDerivWithinAt (fun u => (S.metric u).inner y v v) d (Set.Icc a b) r ∧
        |d| ≤ (2 * K) * (S.metric r).inner y v v := by
    intro r hr y v
    refine ⟨_, hpde r hr y v v, ?_⟩
    rw [abs_mul, abs_neg, abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hric r hr y v) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun q : Real × M ↦
      ENNReal.ofReal (Real.sqrt (Real.exp (-A q))) * d₀ q)
    (h := fun q : Real × M ↦
      ENNReal.ofReal (Real.sqrt (Real.exp (A q))) * d₀ q)
    ?_ ?_ ?_ ?_
  · change Filter.Tendsto _ (𝓝 p ⊓ Filter.principal (Set.Icc a b ×ˢ Set.univ)) _
    simpa only [A, d₀, sub_self, abs_zero, mul_zero, neg_zero,
      Real.exp_zero, Real.sqrt_one, ENNReal.ofReal_one, one_mul] using
      (hlo_mul.tendsto p).mono_left inf_le_left
  · change Filter.Tendsto _ (𝓝 p ⊓ Filter.principal (Set.Icc a b ×ˢ Set.univ)) _
    simpa only [A, d₀, sub_self, abs_zero, mul_zero, neg_zero,
      Real.exp_zero, Real.sqrt_one, ENNReal.ofReal_one, one_mul] using
      (hhi_mul.tendsto p).mono_left inf_le_left
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine le_edistOf_of_quad
      (I := I) (S.metric p.1) (S.metric q.1)
      (Real.exp_pos _) (fun y v ↦ ?_) O q.2
    have hts := inner_le_exp_mul_inner_of_abs_deriv_le (fun r => S.metric r) y v
      (fun r hr => hderiv r hr y v) hp.1 hq.1
    rw [abs_sub_comm p.1 q.1] at hts
    calc
      Real.exp (-(2 * K * |q.1 - p.1|)) * (S.metric p.1).inner y v v ≤
          Real.exp (-(2 * K * |q.1 - p.1|)) *
            (Real.exp (2 * K * |q.1 - p.1|) * (S.metric q.1).inner y v v) :=
        mul_le_mul_of_nonneg_left hts (Real.exp_pos _).le
      _ = (S.metric q.1).inner y v v := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · filter_upwards [self_mem_nhdsWithin] with q hq
    exact edistOf_le_of_quad
      (I := I) (S.metric p.1) (S.metric q.1)
      (Real.exp_pos _) (fun y v ↦
        inner_le_exp_mul_inner_of_abs_deriv_le (fun r => S.metric r) y v
          (fun r hr => hderiv r hr y v) hq.1 hp.1) O q.2

end

omit [NeZero (Module.finrank ℝ E)] in
theorem complete_of_ricBound
    {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    {a b K : Real}
    (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioc a b ⊆ D.regular)
    (hric : ∀ t ∈ Set.Icc a b, ∀ x : M,
      ∀ v : TangentSpace I x,
        |ricciTensor (I := I) (S.metric t) x v v| ≤
          K * (S.metric t).inner x v v)
    (ha : RiemannianMetricComplete (I := I) (S.metric a))
    {s : Real} (hs : s ∈ Set.Icc a b) :
    RiemannianMetricComplete (I := I) (S.metric s) := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hpde := metricPDE_Icc (I := I) S hS hslab (fun r hr => hreg ⟨hr.1, hr.2.le⟩)
  have hpde' : ∀ r ∈ Set.Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (S.metric u).inner x v w)
        ((-2 : ℝ) * metricRicciAt (S.metric r) x (vec2 v w))
        (Set.Icc a b) r := by
    intro r hr x v w
    simpa only [← metricRicciAt_apply_eq_ricciTensor] using hpde r hr x v w
  have hric' : ∀ r ∈ Set.Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |metricRicciAt (S.metric r) x (vec2 v v)| ≤
        K * (S.metric r).inner x v v := by
    intro r hr x v
    simpa only [← metricRicciAt_apply_eq_ricciTensor] using hric r hr x v
  exact riemannianMetricComplete_of_abs_ricci_le (g := fun r => S.metric r)
    hpde' hric' hs ⟨le_rfl, hs.1.trans hs.2⟩ ha

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.Estimates

open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M] [T2Space M]

theorem metric_inner_antitoneOn_of_ricci_nonnegative_interior
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {a b : ℝ}
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (hRic : ∀ s ∈ Set.Ioo a b, ∀ y : M, ∀ w : TangentSpace I y,
      0 ≤ S.ricciAt s y (vec2 w w))
    (x : M) (v : TangentSpace I x) :
    AntitoneOn (fun s : ℝ => (S.metric s).inner x v v) (Set.Icc a b) := by
  have hcont : ContinuousOn (fun s : ℝ => (S.metric s).inner x v v) D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.smoothMetric.metricTensor_cont.eval_continuous
      (P := {s : ℝ // s ∈ D.carrier}) (τ := Subtype.val) (b := fun _ => x)
      continuous_subtype_val (fun p => p.2) continuous_const
      (v := fun i _ => vec2 v v i) (fun _ => continuous_const)
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (f' := fun s => (-2 : ℝ) * S.ricciAt s x (vec2 v v)) (hcont.mono hslab)
  · intro s hs
    have hs' : s ∈ Set.Ioo a b := by simpa only [interior_Icc] using hs
    exact (metricDerivAt (I := I) S hS ⟨s, hreg hs'⟩ x v v).hasDerivWithinAt
  · intro s hs
    have hs' : s ∈ Set.Ioo a b := by simpa only [interior_Icc] using hs
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hRic s hs' x v)

end DifferentialGeometry.RicciFlow.Estimates

namespace DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

theorem complete_at_earlier_time_of_ricci_nonnegative
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a b s : ℝ}
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (hRic : ∀ t ∈ Set.Ioo a b, ∀ x : M, ∀ v : TangentSpace I x,
      0 ≤ S.ricciAt t x (vec2 v v))
    (hb : RiemannianMetricComplete (I := I) (S.metric b))
    (hs : s ∈ Set.Icc a b) :
    RiemannianMetricComplete (I := I) (S.metric s) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hcont : ∀ x : M, ∀ v : TangentSpace I x,
      ContinuousOn (fun r => (S.metric r).inner x v v) (Set.Icc s b) := by
    intro x v
    have hc : ContinuousOn (fun r => (S.metric r).inner x v v) D.carrier := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hS.smoothMetric.metricTensor_cont.eval_continuous
        (P := {r : ℝ // r ∈ D.carrier}) (τ := Subtype.val) (b := fun _ => x)
        continuous_subtype_val (fun p => p.2) continuous_const
        (v := fun i _ => vec2 v v i) (fun _ => continuous_const)
    exact hc.mono (fun q hq => hslab ⟨hs.1.trans hq.1, hq.2⟩)
  have hpde' : ∀ r ∈ Set.Ioo s b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (S.metric u).inner x v w)
        ((-2 : ℝ) * metricRicciAt (S.metric r) x (vec2 v w))
        (Set.Ioo s b) r := by
    intro r hr x v w
    have h := metricDerivAt (I := I) S hS
      ⟨r, hreg ⟨hs.1.trans_lt hr.1, hr.2⟩⟩ x v w
    have h' : HasDerivAt (fun u => (S.metric u).inner x v w)
        ((-2 : ℝ) * metricRicciAt (S.metric r) x (vec2 v w)) r := by
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using h
    exact h'.hasDerivWithinAt
  have hRic' : ∀ q ∈ Set.Ioo s b, ∀ x : M, ∀ u : TangentSpace I x,
      -(0 : ℝ) * (S.metric q).inner x u u ≤
        metricRicciAt (S.metric q) x (vec2 u u) := by
    intro q hq x u
    have h := hRic q ⟨hs.1.trans_lt hq.1, hq.2⟩ x u
    simpa only [zero_mul, neg_zero, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt] using h
  have hle : ∀ x : M, ∀ v : TangentSpace I x,
      (S.metric b).inner x v v ≤ (S.metric s).inner x v v := by
    intro x v
    have h := inner_le_exp_mul_of_ricci_lower_bound (g := fun r => S.metric r)
      (a := s) (b := b) (delta := 0) hs.2 hpde' hRic' x v (hcont x v)
    simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul] using h
  refine RiemannianMetricComplete.of_lower hb (c := 1) zero_lt_one ?_
  intro x v
  simpa only [one_mul] using hle x v

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow

open Set DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

theorem complete_of_abs_ricciTensor_le
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a b K s t : ℝ}
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hRic : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |ricciTensor (S.metric r) x v v| ≤ K * (S.metric r).inner x v v)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hcomplete : RiemannianMetricComplete (S.metric t)) :
    RiemannianMetricComplete (S.metric s) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  have hpde := metricPDE_Icc S hS hslab hreg
  have hpde' : ∀ r ∈ Icc a b, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun u => (S.metric u).inner x v w)
        ((-2 : ℝ) * metricRicciAt (S.metric r) x (vec2 v w)) (Icc a b) r := by
    intro r hr x v w
    simpa only [← metricRicciAt_apply_eq_ricciTensor] using hpde r hr x v w
  have hric' : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      |metricRicciAt (S.metric r) x (vec2 v v)| ≤
        K * (S.metric r).inner x v v := by
    intro r hr x v
    simpa only [← metricRicciAt_apply_eq_ricciTensor] using hRic r hr x v
  exact riemannianMetricComplete_of_abs_ricci_le (g := fun r => S.metric r)
    hpde' hric' hs ht hcomplete

theorem complete_of_curvature_bound
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn S D) {a b C s t : ℝ}
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hcurv : ∀ r ∈ Icc a b, ∀ x : M,
      normSq0S (S.metric r) x 4 (S.rm04 r x) ≤ C)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hcomplete : RiemannianMetricComplete (S.metric t)) :
    RiemannianMetricComplete (S.metric s) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact complete_of_abs_ricciTensor_le S hS hslab hreg
    (fun r hr x v => DifferentialGeometry.Geometry.Metric.Family.ricci_quadratic_form_bound_of_solution_curvature_bound
      S x v (hcurv r hr x)) hs ht hcomplete

end DifferentialGeometry.RicciFlow
