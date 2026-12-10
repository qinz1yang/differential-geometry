module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.Ramps
import all DifferentialGeometry.Geometry.Flow.CurveShortening.Ramps
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Product
public import DifferentialGeometry.Topology.LoopSpace.Loops
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

section RampSupport
namespace ProductCurve

end ProductCurve

namespace ProductCurve

end ProductCurve

private theorem ramp_angle_sq_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ) :
    c.angle g lambda x t ^ 2 ≤ 1 := by
  rcases eq_or_ne (c.speed g lambda x t) 0 with h0 | h0
  · have hang : c.angle g lambda x t = 0 := by
      rw [DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.angle_eq c g lambda x t, h0]
      simp
    rw [hang]
    norm_num
  · have hang : c.angle g lambda x t * c.speed g lambda x t =
        lambda * deriv (fun z => c.y z t) x := by
      rw [DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.angle_eq c g lambda x t]
      field_simp
    have hsp2 : c.speed g lambda x t ^ 2 =
        c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) :=
      Real.sq_sqrt (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.inner_X_self_nonneg c g lambda x t)
    have hinner : c.inner g lambda x t (c.X (I := I) x t) (c.X (I := I) x t) =
        (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
            (c.projection.X (I := I) x t) +
          lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2 :=
      DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.inner_X_self c g lambda x t
    have hsq : (c.angle g lambda x t * c.speed g lambda x t) ^ 2 ≤
        c.speed g lambda x t ^ 2 := by
      rw [hang, mul_pow, hsp2, hinner]
      nlinarith [DifferentialGeometry.metric_inner_self_nonneg (g t) (c.projection.lift x t)
        (c.projection.X (I := I) x t)]
    have hpos : 0 < c.speed g lambda x t ^ 2 := by positivity
    have heq : c.angle g lambda x t ^ 2 =
        (c.angle g lambda x t * c.speed g lambda x t) ^ 2 / c.speed g lambda x t ^ 2 := by
      field_simp
    rw [heq]
    exact (div_le_one hpos).mpr hsq

private theorem ramp_speed_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ} (hc : c.ImmersedOn (I := I) J)
    {x t : ℝ} (ht : t ∈ J) : 0 < c.speed g lambda x t := by
  have hX : c.X (I := I) x t ≠ 0 := hc x t ht
  rw [DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.speed, Real.sqrt_pos, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.inner_X_self]
  rcases eq_or_ne (c.projection.X (I := I) x t) 0 with h | h
  · have hdy : deriv (fun z => c.y z t) x ≠ 0 := by
      intro hd
      exact hX (by simp [DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.X, h, hd])
    have hprod : 0 < lambda ^ 2 * deriv (fun z => c.y z t) x ^ 2 :=
      mul_pos (pow_pos hlambda 2) (sq_pos_of_ne_zero hdy)
    have hzero : (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
        (c.projection.X (I := I) x t) = 0 := by simp [h]
    rw [hzero, zero_add]
    exact hprod
  · have hpos : 0 < (g t).inner (c.projection.lift x t) (c.projection.X (I := I) x t)
        (c.projection.X (I := I) x t) := (g t).pos _ _ h
    nlinarith [sq_nonneg (deriv (fun z => c.y z t) x), sq_nonneg lambda]

private theorem ramp_deriv_y_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ} (hc : c.IsSolutionOn g lambda J)
    {x t : ℝ} (ht : t ∈ J) (hangle : 0 < c.angle g lambda x t) :
    0 < deriv (fun z => c.y z t) x := by
  have hsp : 0 < c.speed g lambda x t :=
    ramp_speed_pos c g lambda hlambda hc.immersed ht
  have key : deriv (fun z => c.y z t) x =
      c.angle g lambda x t * c.speed g lambda x t / lambda := by
    rw [DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.angle_eq c g lambda x t]
    field_simp
  rw [key]
  exact div_pos (mul_pos hangle hsp) hlambda

private theorem ramp_degree_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {s v t : ℝ} (ht : t ∈ Icc s v)
    (hc : c.IsSolutionOn g lambda (Icc s v))
    (hangle : ∀ x t, t ∈ Icc s v → 0 < c.angle g lambda x t) :
    0 < c.degree := by
  have hmono : StrictMono (fun z => c.y z t) :=
    strictMono_of_deriv_pos (fun x => ramp_deriv_y_pos c g lambda hlambda hc ht (hangle x t ht))
  have hlt : c.y 0 t < c.y 1 t := hmono (by norm_num)
  have hincr : c.y 1 t = c.y 0 t + (c.degree : ℝ) := by
    simpa using c.increment 0 t
  have hreal : 0 < (c.degree : ℝ) := by linarith
  exact_mod_cast hreal

private theorem ramp_slice_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) {J : Set ℝ} (hc : c.IsSolutionOn g lambda J) {t : ℝ} (ht : t ∈ J) :
    Continuous (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => c.map z t) := by
  let f : ℝ → M × DifferentialGeometry.Topology.Homotopy.LoopModel.Circle := fun x => c.map (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) t
  have hfperiod : f 0 = f (0 + 1) := by
    simp only [f, zero_add, AddCircle.coe_zero, AddCircle.coe_period]
  have hproj : ContinuousOn (fun x : ℝ => c.projection.lift x t) (Icc (0:ℝ) (0 + 1)) :=
    (DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.space_slice_contMDiffOn (I := I) c.projection J hc.smooth.1 t ht).continuousOn.mono
      (fun x _ => mem_univ x)
  have hy : ContinuousOn (fun x : ℝ => c.y x t) (Icc (0:ℝ) (0 + 1)) := by
    have h := (DifferentialGeometry.Geometry.Flow.CurveShortening.slice_slice_contDiffOn c ht hc.smooth.2).continuousOn
    exact h.mono (fun x _ => mem_univ x)
  have hyc : ContinuousOn (fun x : ℝ => (c.y x t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
      (Icc (0:ℝ) (0 + 1)) :=
    (AddCircle.continuous_mk' (1:ℝ)).comp_continuousOn hy
  have hf : ContinuousOn f (Icc (0:ℝ) (0 + 1)) := by
    have h := hproj.prodMk hyc
    refine h.congr ?_
    intro x _
    exact Prod.ext rfl (c.lift_eq x t).symm
  have hlift := AddCircle.liftIco_continuous (p := (1:ℝ)) (a := (0:ℝ)) hfperiod hf
  refine hlift.congr ?_
  intro z
  have hz : z = ((AddCircle.equivIco (1:ℝ) 0 z).val : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) :=
    (AddCircle.coe_equivIco (p := (1:ℝ)) (a := (0:ℝ)) (y := z)).symm
  rw [hz, AddCircle.liftIco_coe_apply (AddCircle.equivIco (1:ℝ) 0 z).coe_prop]

private theorem ramp_slice_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ} (hc : c.IsSolutionOn g lambda J)
    (hangle : ∀ x t, t ∈ J → 0 < c.angle g lambda x t) (hdegree : c.degree = 1)
    {t : ℝ} (ht : t ∈ J) :
    Function.Injective (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => c.map z t) := by
  have hmono : StrictMono (fun x : ℝ => c.y x t) :=
    strictMono_of_deriv_pos (fun x => ramp_deriv_y_pos c g lambda hlambda hc ht (hangle x t ht))
  intro z₁ z₂ hz
  obtain ⟨x₁, hx₁I, hx₁⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z₁
  obtain ⟨x₂, hx₂I, hx₂⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) z₂
  have hsecond : (c.y x₁ t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = (c.y x₂ t : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) := by
    rw [c.lift_eq x₁ t, c.lift_eq x₂ t, hx₁, hx₂]
    exact congrArg Prod.snd hz
  have hsub : ((c.y x₁ t - c.y x₂ t : ℝ) : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) = 0 := by
    rw [AddCircle.coe_sub, hsecond, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hsub
  obtain ⟨n, hn⟩ := hsub
  simp only [zsmul_eq_mul, mul_one] at hn
  rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
  · have hy : c.y x₁ t < c.y x₂ t := hmono hlt
    have hx : x₂ < x₁ + 1 := by linarith [hx₁I.1, hx₂I.2]
    have hy2 : c.y x₂ t < c.y x₁ t + 1 := by
      have h := hmono hx
      change c.y x₂ t < c.y (x₁ + 1) t at h
      rw [c.increment x₁ t, hdegree] at h
      norm_num at h
      exact h
    have h1 : (n : ℝ) < 0 := by linarith
    have h2 : (-1 : ℝ) < (n : ℝ) := by linarith
    have h1' : n < 0 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < n := by exact_mod_cast h2
    omega
  · rw [← hx₁, ← hx₂, heq]
  · have hy : c.y x₂ t < c.y x₁ t := hmono hgt
    have hx : x₁ < x₂ + 1 := by linarith [hx₂I.1, hx₁I.2]
    have hy2 : c.y x₁ t < c.y x₂ t + 1 := by
      have h := hmono hx
      change c.y x₁ t < c.y (x₂ + 1) t at h
      rw [c.increment x₂ t, hdegree] at h
      norm_num at h
      exact h
    have h1 : (0 : ℝ) < (n : ℝ) := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < 1 := by exact_mod_cast h2
    omega

private theorem ramp_slice_isEmbedding {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ} (hc : c.IsSolutionOn g lambda J)
    (hangle : ∀ x t, t ∈ J → 0 < c.angle g lambda x t) (hdegree : c.degree = 1)
    {t : ℝ} (ht : t ∈ J) :
    Topology.IsEmbedding (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle => c.map z t) :=
  (Continuous.isClosedEmbedding (ramp_slice_continuous c g lambda hc ht)
    (ramp_slice_injective c g lambda hlambda hc hangle hdegree ht)).isEmbedding

private theorem productEmbeddedCoordinates_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) {J : Set ℝ}
    {d d' : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M} (h : ∀ z t, t ∈ J → d.map z t = d'.map z t) :
    ∀ x t, t ∈ J →
      DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates e d x t = DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates e d' x t := by
  intro x t ht
  have hm := h (x : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) t ht
  simp only [DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates, DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve.projection, DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap.lift]
  rw [hm]

private theorem productCylinder_generateFrom_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) {J : Set ℝ}
    {d d' : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M} (h : ∀ z t, t ∈ J → d.map z t = d'.map z t) :
    ∀ s ∈ {U | ∃ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, ∃ m : ℕ, ∃ ε : ℝ,
      0 < ε ∧ U = {d | ∃ ρ : ℝ, ρ < ε ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J,
        ‖iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates e d q.1 q.2)
            (univ ×ˢ J) p -
          iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates e c q.1 q.2)
            (univ ×ˢ J) p‖ ≤ ρ}},
    d ∈ s ↔ d' ∈ s := by
  rintro s ⟨c, m, ε, hε, rfl⟩
  have hjet : ∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ J),
      iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates e d q.1 q.2)
          (univ ×ˢ J) p =
        iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates e d' q.1 q.2)
          (univ ×ˢ J) p := fun p hp =>
    iteratedFDerivWithin_congr
      (s := (univ : Set ℝ) ×ˢ J)
      (fun q hq => productEmbeddedCoordinates_congr e h q.1 q.2 hq.2)
      ⟨mem_univ p.1, hp.2⟩ m
  constructor <;> rintro ⟨ρ, hρ, hb⟩ <;> refine ⟨ρ, hρ, fun p hp => ?_⟩
  · rw [← hjet p hp]; exact hb p hp
  · rw [hjet p hp]; exact hb p hp

private theorem productCylinder_continuousAt_congr {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) {J : Set ℝ}
    {P : Type*} [TopologicalSpace P] {f g : P → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M} {p : P}
    (h : ∀ᶠ q in 𝓝 p, ∀ z t, t ∈ J → (f q).map z t = (g q).map z t)
    (hg : @ContinuousAt P (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
      (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e J) g p) :
    @ContinuousAt P (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
      (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e J) f p := by
  simp only [ContinuousAt, TopologicalSpace.tendsto_nhds_generateFrom_iff] at hg ⊢
  rintro s ⟨c, m, ε, hε, rfl⟩ hfs
  have hp_eq : ∀ z t, t ∈ J → (f p).map z t = (g p).map z t :=
    fun z t ht => h.self_of_nhds z t ht
  have hgs : g p ∈ {d | ∃ ρ : ℝ, ρ < ε ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ J,
      ‖iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates e d q.1 q.2)
          (univ ×ˢ J) p -
        iteratedFDerivWithin ℝ m (fun q : ℝ × ℝ => DifferentialGeometry.Geometry.Flow.CurveShortening.productEmbeddedCoordinates e c q.1 q.2)
          (univ ×ˢ J) p‖ ≤ ρ} :=
    ((productCylinder_generateFrom_congr e hp_eq) _ ⟨c, m, ε, hε, rfl⟩).mp hfs
  filter_upwards [hg _ ⟨c, m, ε, hε, rfl⟩ hgs, h] with q hq hqeq
  exact ((productCylinder_generateFrom_congr e hqeq) _ ⟨c, m, ε, hε, rfl⟩).mpr hq

private theorem continuousAt_comp {α β X : Type*} (tα : TopologicalSpace α)
    (tβ : TopologicalSpace β) (tX : TopologicalSpace X) {f : α → β} {g : β → X} {x : α}
    (hg : @ContinuousAt β X tβ tX g (f x)) (hf : @ContinuousAt α β tα tβ f x) :
    @ContinuousAt α X tα tX (fun a => g (f a)) x := by
  have h1 : @Filter.Tendsto β X g (@nhds β tβ (f x)) (@nhds X tX (g (f x))) := hg
  have h2 : @Filter.Tendsto α β f (@nhds α tα x) (@nhds β tβ (f x)) := hf
  exact @Filter.Tendsto.comp α β X f g (@nhds α tα x) (@nhds β tβ (f x))
    (@nhds X tX (g (f x))) h1 h2

end RampSupport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [hT2 : T2Space M] [hCompact : CompactSpace M]
    [hNonempty : Nonempty M] [hBoundary : I.Boundaryless]

variable {D : Analysis.TimeInterval.RealTimeInterval} {a b s v : ℝ}

structure RampAngleInput {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (lambda s v : ℝ) where
  pde : ∀ (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (u₀ : ℝ), 0 < u₀ →
    c.IsSolutionOn B.family.metric lambda (Icc s v) →
    (∀ x, u₀ ≤ c.angle B.family.metric lambda x s) →
    ∀ x t, t ∈ Icc s v →
      derivWithin (c.angle B.family.metric lambda x) (Icc s v) t =
        c.ds B.family.metric lambda (c.ds B.family.metric lambda
          (c.angle B.family.metric lambda)) x t +
          (c.curvatureSq B.family.metric lambda x t + c.ricciTangent B.family lambda x t) *
            c.angle B.family.metric lambda x t
  comparison : ∀ (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (u₀ : ℝ), 0 < u₀ →
    c.IsSolutionOn B.family.metric lambda (Icc s v) →
    (∀ x, u₀ ≤ c.angle B.family.metric lambda x s) →
    ∀ x t, t ∈ Icc s v →
      u₀ * Real.exp (-B.B₀ * (t - s)) ≤ c.angle B.family.metric lambda x t

structure RampCurvatureInput {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) (J : Set ℝ) where
  slice_continuous_at_start : ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
    c.IsRampOn B.family.metric lambda {a} →
      Continuous (fun x : ℝ => c.angle B.family.metric lambda x a)
  curvature_envelope : ∀ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, c.IsSolutionOn B.family.metric lambda J →
    c.IsRampOn B.family.metric lambda {a} →
      ∀ x t, t ∈ J → c.curvature B.family.metric lambda x t ≤
        c.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t

structure RampExistenceInput {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) where
  exists_solution : ∀ c₀ : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, c₀.SmoothOn (I := I) {a} →
    c₀.IsRampOn B.family.metric lambda {a} →
    ∃ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      c.IsSolutionOn B.family.metric lambda (Icc a b) ∧
      c.IsRampOn B.family.metric lambda (Icc a b) ∧
      (∀ z, c.map z a = c₀.map z a) ∧
      (∀ x t, t ∈ Icc a b → c.curvature B.family.metric lambda x t ≤
        c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t)
  unique : ∀ (c₀ c d : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M),
    c.IsSolutionOn B.family.metric lambda (Icc a b) →
    d.IsSolutionOn B.family.metric lambda (Icc a b) →
    (∀ z, c.map z a = c₀.map z a) → (∀ z, d.map z a = c₀.map z a) →
    ∀ z t, t ∈ Icc a b → d.map z t = c.map z t

structure RampFamilyInput {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    {D : Analysis.TimeInterval.RealTimeInterval} {a b : ℝ} {N : ℕ}
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ)
    (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N) where
  local_dependence : ∀ (c₀ : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hs₀ : c₀.SmoothOn (I := I) {a})
      (hr₀ : c₀.IsRampOn B.family.metric lambda {a}),
    letI := DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductInitialTopology e a
    ∃ sol : (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) → c.SmoothOn (I := I) {a} →
        c.IsRampOn B.family.metric lambda {a} → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      @ContinuousAt
        {c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M // c.SmoothOn (I := I) {a} ∧
          c.IsRampOn B.family.metric lambda {a}}
        (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
        (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b))
        (fun d => sol d.1 d.2.1 d.2.2) ⟨c₀, hs₀, hr₀⟩ ∧
      ∀ (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hs : c.SmoothOn (I := I) {a})
        (hr : c.IsRampOn B.family.metric lambda {a}),
        (sol c hs hr).IsSolutionOn B.family.metric lambda (Icc a b) ∧
          (sol c hs hr).IsRampOn B.family.metric lambda (Icc a b) ∧
          ∀ z, (sol c hs hr).map z a = c.map z a

include hT2 hCompact hNonempty hBoundary

omit [SigmaCompactSpace M] [hCompact : CompactSpace M] [hNonempty : Nonempty M] [hBoundary : I.Boundaryless] in
theorem rfs_csf_ramp_angle (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda) (hsv : s < v)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hc : c.IsSolutionOn B.family.metric lambda (Icc s v))
    (u₀ : ℝ) (hu₀ : 0 < u₀) (hinit : ∀ x, u₀ ≤ c.angle B.family.metric lambda x s)
    (K : RampAngleInput (I := I) (M := M) (D := D) (a := a) (b := b) B lambda s v) :
    (∀ x t, t ∈ Icc s v →
      derivWithin (c.angle B.family.metric lambda x) (Icc s v) t =
        c.ds B.family.metric lambda (c.ds B.family.metric lambda
          (c.angle B.family.metric lambda)) x t +
          (c.curvatureSq B.family.metric lambda x t + c.ricciTangent B.family lambda x t) *
            c.angle B.family.metric lambda x t) ∧
    (∀ x t, t ∈ Icc s v →
      u₀ * Real.exp (-B.B₀ * (t - s)) ≤ c.angle B.family.metric lambda x t ∧
        c.angle B.family.metric lambda x t ≤ 1) ∧
    (∀ t ∈ Icc s v,
      c.integral B.family.metric lambda (c.angle B.family.metric lambda) t = c.degree * lambda) ∧
    0 < c.degree ∧
    (c.degree = 1 → ∀ t ∈ Icc s v, Topology.IsEmbedding (fun z => c.map z t)) := by
  have hpos : ∀ x t, t ∈ Icc s v → 0 < c.angle B.family.metric lambda x t := fun x t ht =>
    lt_of_lt_of_le (mul_pos hu₀ (Real.exp_pos _)) (K.comparison c u₀ hu₀ hc hinit x t ht)
  refine ⟨K.pde c u₀ hu₀ hc hinit, ?_, ?_, ?_, ?_⟩
  · intro x t ht
    exact ⟨K.comparison c u₀ hu₀ hc hinit x t ht,
      (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp
        (ramp_angle_sq_le_one c B.family.metric lambda x t))).2⟩
  · intro t ht
    exact DifferentialGeometry.Geometry.Flow.CurveShortening.productCurve_integral_angle c B.family.metric lambda hlambda hc ht
  · exact ramp_degree_pos c B.family.metric lambda hlambda ⟨le_rfl, hsv.le⟩ hc hpos
  · intro hdeg t ht
    exact ramp_slice_isEmbedding c B.family.metric lambda hlambda hc hpos hdeg ht

omit [SigmaCompactSpace M] [hCompact : CompactSpace M] [hNonempty : Nonempty M] [hBoundary : I.Boundaryless] in
theorem ramp_curvature_bound (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ)
    (J : Set ℝ)
    (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M)
    (hc : c.IsSolutionOn B.family.metric lambda J)
    (hramp : c.IsRampOn B.family.metric lambda {a})
    (K : RampCurvatureInput (I := I) (M := M) (D := D) (a := a) (b := b) B lambda J) :
    0 < c.initialMinAngle B.family.metric lambda a ∧
      ∀ x t, t ∈ J → c.curvature B.family.metric lambda x t ≤
        c.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t := by
  exact ⟨DifferentialGeometry.Geometry.Flow.CurveShortening.ramp_initialMinAngle_pos c B.family.metric lambda a
      (K.slice_continuous_at_start c hc hramp) hramp,
    K.curvature_envelope c hc hramp⟩

omit [SigmaCompactSpace M] [hCompact : CompactSpace M] [hNonempty : Nonempty M] [hBoundary : I.Boundaryless] in
theorem rfs_csf_ramp_existence (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ)
    (c₀ : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hsmooth : c₀.SmoothOn (I := I) {a})
    (hramp : c₀.IsRampOn B.family.metric lambda {a})
    (K : RampExistenceInput (I := I) (M := M) (D := D) (a := a) (b := b) B lambda) :
    ∃ c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      c.IsSolutionOn B.family.metric lambda (Icc a b) ∧
      c.IsRampOn B.family.metric lambda (Icc a b) ∧
      (∀ z, c.map z a = c₀.map z a) ∧
      (∀ x t, t ∈ Icc a b → c.curvature B.family.metric lambda x t ≤
        c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t) ∧
      (∀ d : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M, d.IsSolutionOn B.family.metric lambda (Icc a b) →
        (∀ z, d.map z a = c₀.map z a) →
        ∀ z t, t ∈ Icc a b → d.map z t = c.map z t) := by
  obtain ⟨c, hsol, hramp', hinit, hcurv⟩ := K.exists_solution c₀ hsmooth hramp
  exact ⟨c, hsol, hramp', hinit, hcurv,
    fun d hd hd0 z t ht => K.unique c₀ c d hsol hd hinit hd0 z t ht⟩

omit [SigmaCompactSpace M] [hCompact : CompactSpace M] [hNonempty : Nonempty M] [hBoundary : I.Boundaryless] in
theorem rfs_csf_ramp_family (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ)
    {N : ℕ} (e : DifferentialGeometry.Topology.LoopSpace.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P] (initial : P → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M)
    (hcontinuous : @Continuous P (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
      (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductInitialTopology e a) initial)
    (hsmooth : ∀ p, (initial p).SmoothOn (I := I) {a})
    (hramp : ∀ p, (initial p).IsRampOn B.family.metric lambda {a})
    (K : RampExistenceInput (I := I) (M := M) (D := D) (a := a) (b := b) B lambda)
    (L : RampFamilyInput (I := I) (M := M) (D := D) (a := a) (b := b) (N := N) B lambda e) :
    ∃ solutions : P → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      (@Continuous P (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
        (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b)) solutions) ∧
      ∀ p, (solutions p).IsSolutionOn B.family.metric lambda (Icc a b) ∧
        (solutions p).IsRampOn B.family.metric lambda (Icc a b) ∧
        ∀ z, (solutions p).map z a = (initial p).map z a :=
  letI instInit : TopologicalSpace (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) := DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductInitialTopology e a
  by
  classical
  have hdata : ∀ p : P, ∃ sol : (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) → c.SmoothOn (I := I) {a} →
        c.IsRampOn B.family.metric lambda {a} → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M,
      @ContinuousAt
        {c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M // c.SmoothOn (I := I) {a} ∧
          c.IsRampOn B.family.metric lambda {a}}
        (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
        (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b))
        (fun d => sol d.1 d.2.1 d.2.2) ⟨initial p, hsmooth p, hramp p⟩ ∧
      ∀ (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hs : c.SmoothOn (I := I) {a})
        (hr : c.IsRampOn B.family.metric lambda {a}),
        (sol c hs hr).IsSolutionOn B.family.metric lambda (Icc a b) ∧
          (sol c hs hr).IsRampOn B.family.metric lambda (Icc a b) ∧
          ∀ z, (sol c hs hr).map z a = c.map z a :=
    fun p => L.local_dependence (initial p) (hsmooth p) (hramp p)
  let S : P → (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) → c.SmoothOn (I := I) {a} →
      c.IsRampOn B.family.metric lambda {a} → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M := fun p => Classical.choose (hdata p)
  have hS : ∀ p : P, @ContinuousAt
        {c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M // c.SmoothOn (I := I) {a} ∧
          c.IsRampOn B.family.metric lambda {a}}
        (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
        (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b))
        (fun d => S p d.1 d.2.1 d.2.2) ⟨initial p, hsmooth p, hramp p⟩ ∧
      ∀ (c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) (hs : c.SmoothOn (I := I) {a})
        (hr : c.IsRampOn B.family.metric lambda {a}),
        (S p c hs hr).IsSolutionOn B.family.metric lambda (Icc a b) ∧
          (S p c hs hr).IsRampOn B.family.metric lambda (Icc a b) ∧
          ∀ z, (S p c hs hr).map z a = c.map z a :=
    fun p => Classical.choose_spec (hdata p)
  let solutions : P → DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M := fun p => S p (initial p) (hsmooth p) (hramp p)
  refine ⟨solutions, ?_, ?_⟩
  · refine (@continuous_iff_continuousAt P (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
      (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b)) (f := solutions)).mpr ?_
    intro p₀
    have hψ : @ContinuousAt P
        {c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M // c.SmoothOn (I := I) {a} ∧
          c.IsRampOn B.family.metric lambda {a}} inferInstance inferInstance
        (fun p => (⟨initial p, hsmooth p, hramp p⟩ :
          {c : DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M // c.SmoothOn (I := I) {a} ∧
            c.IsRampOn B.family.metric lambda {a}})) p₀ :=
      (hcontinuous.subtype_mk (fun p => ⟨hsmooth p, hramp p⟩)).continuousAt
    have hcand : @ContinuousAt P (DifferentialGeometry.Geometry.Flow.CurveShortening.ProductCurve M) inferInstance
        (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b))
        (fun p => S p₀ (initial p) (hsmooth p) (hramp p)) p₀ :=
      continuousAt_comp (inferInstance : TopologicalSpace P) inferInstance
        (DifferentialGeometry.Geometry.Flow.CurveShortening.smoothProductCylinderTopology e (Icc a b)) (hS p₀).1 hψ
    refine productCylinder_continuousAt_congr e ?_ hcand
    filter_upwards with p
    intro z t ht
    exact (K.unique (initial p) (S p (initial p) (hsmooth p) (hramp p))
      (S p₀ (initial p) (hsmooth p) (hramp p))
      ((hS p).2 (initial p) (hsmooth p) (hramp p)).1
      ((hS p₀).2 (initial p) (hsmooth p) (hramp p)).1
      ((hS p).2 (initial p) (hsmooth p) (hramp p)).2.2
      ((hS p₀).2 (initial p) (hsmooth p) (hramp p)).2.2 z t ht).symm
  · intro p
    exact ⟨((hS p).2 (initial p) (hsmooth p) (hramp p)).1,
      ((hS p).2 (initial p) (hsmooth p) (hramp p)).2.1,
      ((hS p).2 (initial p) (hsmooth p) (hramp p)).2.2⟩

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
