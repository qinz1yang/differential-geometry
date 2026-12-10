module

public import DifferentialGeometry.Geometry.Metric.Approximation.FiniteOrder
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Invariance
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Locality
public import DifferentialGeometry.Geometry.Metric.Distance.Closure
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

@[expose] public section

section MetricApproximationLocality

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph

open scoped _root_.Manifold ContDiff _root_.Topology ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

private theorem metricDerivNorm_pullbackMetricOn_restrict
    (Φ : PartialDiffeomorph I I M N ∞) (U V : TopologicalSpace.Opens M)
    (hU : (U : Set M) ⊆ Φ.source) (hVU : V ≤ U)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N) (a : ℕ) (x : V) :
    Convergence.metricDerivNorm a
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ V (fun _ hx => hU (hVU hx)) h) (g.restrictOpen V) (g.restrictOpen V) x =
    Convergence.metricDerivNorm a
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ U hU h) (g.restrictOpen U) (g.restrictOpen U)
      (TopologicalSpace.Opens.inclusion hVU x) := by
  have hpull : (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ U hU h).restrictOpenOfSubset hVU =
      DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ V (fun _ hx => hU (hVU hx)) h := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [SmoothRiemannianMetric.restrictSubset_inner]
    exact (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner Φ U hU h (TopologicalSpace.Opens.inclusion hVU y) v w).trans
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner Φ V (fun _ hy => hU (hVU hy)) h y v w).symm
  have hg : (g.restrictOpen U).restrictOpenOfSubset hVU = g.restrictOpen V := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rfl
  simpa only [hpull, hg] using
    Convergence.DerivativeNorm.Invariance.metricDerivNorm_flat hVU
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ U hU h) (g.restrictOpen U) (g.restrictOpen U) a x

theorem metricCkErrorOn_congr_of_eqOn_open
    (Φ Ψ : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hΦ : closure (U : Set M) ⊆ Φ.source) (hΨ : closure (U : Set M) ⊆ Ψ.source)
    (heq : Set.EqOn (Φ : M → N) (Ψ : M → N) U)
    (p : ℕ) (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N) :
    metricCkErrorOn Φ (closure (U : Set M)) p g h =
      metricCkErrorOn Ψ (closure (U : Set M)) p g h := by
  let SΦ : TopologicalSpace.Opens M := ⟨Φ.source, Φ.open_source⟩
  let SΨ : TopologicalSpace.Opens M := ⟨Ψ.source, Ψ.open_source⟩
  let W : TopologicalSpace.Opens M := SΦ ⊓ SΨ
  have hWΦ : (W : Set M) ⊆ Φ.source := fun _ hx => hx.1
  have hWΨ : (W : Set M) ⊆ Ψ.source := fun _ hx => hx.2
  let A := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ W hWΦ h
  let B := DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Ψ W hWΨ h
  let R := g.restrictOpen W
  have hnorm (a : ℕ) : Set.EqOn
      (fun z : W => Convergence.metricDerivNorm a A R R z)
      (fun z : W => Convergence.metricDerivNorm a B R R z)
      (Subtype.val ⁻¹' (U : Set M)) := by
    intro x hx
    apply Convergence.DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq
    filter_upwards [(U.isOpen.preimage continuous_subtype_val).mem_nhds hx] with y hy v w
    have hmap : (Φ : M → N) =ᶠ[𝓝 (y : M)] (Ψ : M → N) :=
      Filter.Eventually.mono (U.isOpen.mem_nhds hy) fun z hz => heq hz
    change (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ W hWΦ h).inner y v w =
      (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Ψ W hWΨ h).inner y v w
    rw [DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner, DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn_inner,
      hmap.eq_of_nhds, hmap.mfderiv_eq]
    rfl
  have hnormClosure (a : ℕ) : Set.EqOn
      (fun z : W => Convergence.metricDerivNorm a A R R z)
      (fun z : W => Convergence.metricDerivNorm a B R R z)
      (Subtype.val ⁻¹' closure (U : Set M)) := by
    have hcl : (Subtype.val : W → M) ⁻¹' closure (U : Set M) =
        closure ((Subtype.val : W → M) ⁻¹' (U : Set M)) :=
      W.isOpen.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage
        continuous_subtype_val (U : Set M)
    rw [hcl]
    exact (hnorm a).closure
      (Convergence.CovariantDerivative.metricDerivNorm_cont a A R R)
      (Convergence.CovariantDerivative.metricDerivNorm_cont a B R R)
  have hpoint (a : ℕ) (x : M) (hx : x ∈ closure (U : Set M)) :
      Convergence.metricDerivNorm a
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Φ SΦ Set.Subset.rfl h) (g.restrictOpen SΦ) (g.restrictOpen SΦ)
        ⟨x, hΦ hx⟩ =
      Convergence.metricDerivNorm a
        (DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.pullbackMetricOn Ψ SΨ Set.Subset.rfl h) (g.restrictOpen SΨ) (g.restrictOpen SΨ)
        ⟨x, hΨ hx⟩ := by
    let z : W := ⟨x, hΦ hx, hΨ hx⟩
    exact (metricDerivNorm_pullbackMetricOn_restrict Φ SΦ W Set.Subset.rfl hWΦ g h a z).symm.trans
      ((hnormClosure a hx).trans
        (metricDerivNorm_pullbackMetricOn_restrict Ψ SΨ W Set.Subset.rfl hWΨ g h a z))
  unfold metricCkErrorOn Convergence.metricCkENormOn
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun hx => ?_
    apply le_iSup_of_le (⟨x, hΨ hx⟩ : SΨ)
    apply le_iSup_of_le hx
    exact le_of_eq (congrArg ENNReal.ofReal (hpoint a x hx))
  · refine iSup_le fun x => iSup_le fun hx => ?_
    apply le_iSup_of_le (⟨x, hΦ hx⟩ : SΦ)
    apply le_iSup_of_le hx
    exact le_of_eq (congrArg ENNReal.ofReal (hpoint a x hx).symm)

theorem isMetricApproximationOn_congr_of_eqOn_open
    (Φ Ψ : PartialDiffeomorph I I M N ∞) (U : TopologicalSpace.Opens M)
    (hΦ : closure (U : Set M) ⊆ Φ.source) (hΨ : closure (U : Set M) ⊆ Ψ.source)
    (heq : Set.EqOn (Φ : M → N) (Ψ : M → N) U)
    (p : ℕ) (ε : ℝ) (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N) :
    isMetricApproximationOn Φ (closure (U : Set M)) p ε g h ↔
      isMetricApproximationOn Ψ (closure (U : Set M)) p ε g h := by
  simp only [isMetricApproximationOn, hΦ, hΨ, true_and,
    metricCkErrorOn_congr_of_eqOn_open Φ Ψ U hΦ hΨ heq p g h]

end DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph

end

end MetricApproximationLocality

section ClosedBall

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph

open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

theorem metricCkErrorOn_congr_of_eqOn_riemannianBallOf
    (Φ Ψ : PartialDiffeomorph I I M N ∞)
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (h : SmoothRiemannianMetric I N) (x : M) {r : ℝ} (hr : 0 < r)
    (hΦ : riemannianClosedBallOf g x r ⊆ Φ.source)
    (hΨ : riemannianClosedBallOf g x r ⊆ Ψ.source)
    (heq : Set.EqOn (Φ : M → N) (Ψ : M → N) (riemannianBallOf g x r)) (p : ℕ) :
    metricCkErrorOn Φ (riemannianClosedBallOf g x r) p g h =
      metricCkErrorOn Ψ (riemannianClosedBallOf g x r) p g h := by
  let U : TopologicalSpace.Opens M :=
    ⟨riemannianBallOf g x r,
      isOpen_lt (Comparison.Distance.continuous_riemannianEDist g x) continuous_const⟩
  have hcl : closure (U : Set M) = riemannianClosedBallOf g x r :=
    closure_riemannianBallOf g hg x hr
  have hleft : closure (U : Set M) ⊆ Φ.source := by rwa [hcl]
  have hright : closure (U : Set M) ⊆ Ψ.source := by rwa [hcl]
  simpa only [hcl] using metricCkErrorOn_congr_of_eqOn_open Φ Ψ U hleft hright heq p g h

theorem isMetricApproximationOn_congr_of_eqOn_riemannianBallOf
    (Φ Ψ : PartialDiffeomorph I I M N ∞)
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (h : SmoothRiemannianMetric I N) (x : M) {r : ℝ} (hr : 0 < r)
    (hΦ : riemannianClosedBallOf g x r ⊆ Φ.source)
    (hΨ : riemannianClosedBallOf g x r ⊆ Ψ.source)
    (heq : Set.EqOn (Φ : M → N) (Ψ : M → N) (riemannianBallOf g x r))
    (p : ℕ) (ε : ℝ) :
    isMetricApproximationOn Φ (riemannianClosedBallOf g x r) p ε g h ↔
      isMetricApproximationOn Ψ (riemannianClosedBallOf g x r) p ε g h := by
  simp only [isMetricApproximationOn, hΦ, hΨ, true_and,
    metricCkErrorOn_congr_of_eqOn_riemannianBallOf Φ Ψ g hg h x hr hΦ hΨ heq p]

end DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph

end ClosedBall

set_option autoImplicit false

namespace DifferentialGeometry

open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

def isMetricApproximationOnBall {D : Set M} (f : D → N)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (x : M) (r : ℝ) (p : ℕ) (ε : ℝ) : Prop :=
  0 < r ∧ riemannianClosedBallOf g x r ⊆ D ∧
    ∃ Φ : PartialDiffeomorph I I M N ∞,
      DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.isMetricApproximationOn Φ (riemannianClosedBallOf g x r) p ε g h ∧
      Set.EqOn (fun y : D => Φ y) f (Subtype.val ⁻¹' riemannianClosedBallOf g x r)

theorem isMetricApproximationOnBall.radius_pos
    {D : Set M} {f : D → N} {g : SmoothRiemannianMetric I M}
    {h : SmoothRiemannianMetric I N} {x : M} {r ε : ℝ} {p : ℕ}
    (hf : isMetricApproximationOnBall f g h x r p ε) : 0 < r :=
  hf.1

theorem isMetricApproximationOnBall.epsilon_pos
    {D : Set M} {f : D → N} {g : SmoothRiemannianMetric I M}
    {h : SmoothRiemannianMetric I N} {x : M} {r ε : ℝ} {p : ℕ}
    (hf : isMetricApproximationOnBall f g h x r p ε) : 0 < ε := by
  obtain ⟨Φ, hΦ, _⟩ := hf.2.2
  exact hΦ.epsilon_pos

theorem isMetricApproximationOnBall.basepoint_mem
    {D : Set M} {f : D → N} {g : SmoothRiemannianMetric I M}
    {h : SmoothRiemannianMetric I N} {x : M} {r ε : ℝ} {p : ℕ}
    (hf : isMetricApproximationOnBall f g h x r p ε) : x ∈ D := by
  apply hf.2.1
  change riemannianEDistOf g x x ≤ ENNReal.ofReal r
  rw [riemannianEDistOf_self]
  exact zero_le

theorem isMetricApproximationOnBall_congr_domain
    {D D' : Set M} (f : D → N) (f' : D' → N)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (x : M) (r : ℝ) (p : ℕ) (ε : ℝ)
    (hD : riemannianClosedBallOf g x r ⊆ D)
    (hD' : riemannianClosedBallOf g x r ⊆ D')
    (heq : ∀ y (hy : y ∈ riemannianClosedBallOf g x r), f ⟨y, hD hy⟩ = f' ⟨y, hD' hy⟩) :
    isMetricApproximationOnBall f g h x r p ε ↔
      isMetricApproximationOnBall f' g h x r p ε := by
  constructor
  · rintro ⟨hr, _, Φ, hΦ, hf⟩
    refine ⟨hr, hD', Φ, hΦ, ?_⟩
    intro y hy
    exact (hf (x := ⟨y, hD hy⟩) hy).trans (heq y hy)
  · rintro ⟨hr, _, Φ, hΦ, hf⟩
    refine ⟨hr, hD, Φ, hΦ, ?_⟩
    intro y hy
    exact (hf (x := ⟨y, hD' hy⟩) hy).trans (heq y hy).symm

theorem isMetricApproximationOnBall_restrict_iff
    {D D' : Set M} (hD'D : D' ⊆ D) (f : D → N)
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (x : M) (r : ℝ) (p : ℕ) (ε : ℝ)
    (hD' : riemannianClosedBallOf g x r ⊆ D') :
    isMetricApproximationOnBall (fun y : D' => f ⟨y, hD'D y.property⟩) g h x r p ε ↔
      isMetricApproximationOnBall f g h x r p ε := by
  exact isMetricApproximationOnBall_congr_domain _ f g h x r p ε hD'
    (hD'.trans hD'D) (fun _ _ => rfl)

theorem isMetricApproximationOnBall_univ_iff
    (f : M → N) (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (x : M) (r : ℝ) (p : ℕ) (ε : ℝ) :
    isMetricApproximationOnBall (fun y : (Set.univ : Set M) => f y) g h x r p ε ↔
      0 < r ∧ ∃ Φ : PartialDiffeomorph I I M N ∞,
        DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.isMetricApproximationOn Φ (riemannianClosedBallOf g x r) p ε g h ∧
        Set.EqOn (Φ : M → N) f (riemannianClosedBallOf g x r) := by
  constructor
  · rintro ⟨hr, _, Φ, hΦ, hf⟩
    exact ⟨hr, Φ, hΦ, fun y hy => hf (x := ⟨y, Set.mem_univ y⟩) hy⟩
  · rintro ⟨hr, Φ, hΦ, hf⟩
    exact ⟨hr, Set.subset_univ _, Φ, hΦ, fun y hy => hf hy⟩

section Complete

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]

theorem isMetricApproximationOnBall_iff_of_eqOn
    {D : Set M} (f : D → N)
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (h : SmoothRiemannianMetric I N) (x : M) {r : ℝ} (hr : 0 < r)
    (hD : riemannianClosedBallOf g x r ⊆ D)
    (Φ : PartialDiffeomorph I I M N ∞)
    (hΦ : riemannianClosedBallOf g x r ⊆ Φ.source)
    (heq : Set.EqOn (fun y : D => Φ y) f (Subtype.val ⁻¹' riemannianClosedBallOf g x r))
    (p : ℕ) (ε : ℝ) :
    isMetricApproximationOnBall f g h x r p ε ↔
      DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.isMetricApproximationOn Φ (riemannianClosedBallOf g x r) p ε g h := by
  constructor
  · rintro ⟨_, _, Ψ, hΨ, hf⟩
    have hmaps : Set.EqOn (Φ : M → N) (Ψ : M → N) (riemannianBallOf g x r) := by
      intro y hy
      have hy' : y ∈ riemannianClosedBallOf g x r :=
        (show riemannianEDistOf g x y < ENNReal.ofReal r from hy).le
      exact (heq (x := ⟨y, hD hy'⟩) hy').trans (hf (x := ⟨y, hD hy'⟩) hy').symm
    exact (DifferentialGeometry.Geometry.Metric.Approximation.PartialDiffeomorph.isMetricApproximationOn_congr_of_eqOn_riemannianBallOf
      Φ Ψ g hg h x hr hΦ hΨ.1 hmaps p ε).mpr hΨ
  · intro happrox
    exact ⟨hr, hD, Φ, happrox, heq⟩

end Complete

end DifferentialGeometry
