module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventProtectedBalls

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Comparison.Distance
   DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section helper

open Filter
open scoped _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

end helper

theorem terminal_ball_survives {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) {p : E.incoming.terminalRegularOpen} {q : Q.Carrier} {R r : ℝ}
    (hcross : E.RegularCrossing p.val q) (hr : 0 ≤ r) (hrR : r < R)
    (hprot : riemannianClosedBallOf E.outputMetric q R ⊆ interior (range E.oldOutput)) :
    ∀ x ∈ riemannianClosedBallOf E.terminal.metric p r,
      ∃ y ∈ riemannianClosedBallOf E.outputMetric q r, E.RegularCrossing x.val y := by
  obtain ⟨F, hsource, hp, hpq, hq, hFcross, hmetric⟩ := hcross.exists_survivor_partialDiffeomorph E
  have htarget : riemannianClosedBallOf E.outputMetric q R ⊆ F.target := by
    intro y hy
    obtain ⟨x, hx⟩ := E.exists_terminal_regularCrossing_of_mem_interior_oldOutput y (hprot hy)
    have hxs : x ∈ F.source := by
      rw [hsource]
      obtain ⟨G, hGsource, hxG, _, _, _, _⟩ := hx.exists_survivor_partialDiffeomorph E
      rw [hGsource] at hxG
      exact hxG
    have heq : F x = y := E.regularCrossing_right_unique (hFcross x hxs) hx
    exact heq ▸ F.map_source hxs
  have hcpt : IsCompact (riemannianClosedBallOf E.outputMetric q R) :=
    (isClosed_le (continuous_riemannianEDist E.outputMetric q) continuous_const).isCompact
  have hinverse (y : Q.Carrier) (hy : y ∈ F.target) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      E.outputMetric.inner y v w = E.terminal.metric.inner (F.symm y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F.symm y w) :=
    DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.inner_symm_of_inner
      E.terminal.metric E.outputMetric F (fun x hx v w => (hmetric x hx v w).symm) hy v w
  have hcenter : F.symm q = p := by
    rw [← hpq]
    exact F.left_inv' hp
  have hclosed : (F.symm : Q.Carrier → E.incoming.terminalRegularOpen) ''
      riemannianClosedBallOf E.outputMetric q r = riemannianClosedBallOf E.terminal.metric p r := by
    rw [← hcenter]
    exact DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorph.image_riemannianClosedBall_eq_of_isometric_on_compact_ball
      E.outputMetric E.terminal.metric F.symm q hr hrR hcpt htarget
      (fun y hy v => (hinverse y (htarget hy) v v).symm)
  intro x hx
  rw [← hclosed] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hyt : y ∈ F.target := htarget (riemannianClosedBallOf_mono E.outputMetric q hrR.le hy)
  refine ⟨y, hy, ?_⟩
  have hc := hFcross (F.symm y) (F.map_target hyt)
  have h2 : F (F.symm y) = y := F.right_inv' hyt
  exact (congrArg (fun z => E.RegularCrossing (F.symm y).val z) h2).mp hc

theorem event_survival {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (hslab : ∀ {u w : P.Carrier} {Kb ℓ R : ℝ}, 0 ≤ Kb → 0 ≤ ℓ →
      Real.exp (9 * Kb * (s - a)) * ℓ < R →
      (∀ t ∈ Ico a s, ∀ x ∈ riemannianBallOf (E.incoming.flow.metric t) u R,
        Real.sqrt (normSq0S (E.incoming.flow.metric t) x 4 (E.incoming.flow.rm04 t x)) ≤ Kb) →
      riemannianEDistOf (E.incoming.flow.metric a) u w < ENNReal.ofReal ℓ →
      ∃ u' w' : E.incoming.terminalRegularOpen, u'.val = u ∧ w'.val = w ∧
        riemannianEDistOf E.terminal.metric u' w' ≤ ENNReal.ofReal (Real.exp (9 * Kb * (s - a)) * ℓ))
    {u : P.Carrier} {q : Q.Carrier} (hcross : E.RegularCrossing u q) {Kb ℓ R A : ℝ}
    (hK : 0 ≤ Kb) (hℓ : 0 ≤ ℓ) (hroom : Real.exp (9 * Kb * (s - a)) * ℓ < R)
    (hRm : ∀ t ∈ Ico a s, ∀ x ∈ riemannianBallOf (E.incoming.flow.metric t) u R,
      Real.sqrt (normSq0S (E.incoming.flow.metric t) x 4 (E.incoming.flow.rm04 t x)) ≤ Kb)
    (hprot : riemannianBallOf E.outputMetric q A ⊆ interior (range E.oldOutput))
    (hA : Real.exp (9 * Kb * (s - a)) * ℓ < A)
    {w : P.Carrier} (hw : riemannianEDistOf (E.incoming.flow.metric a) u w < ENNReal.ofReal ℓ) :
    ∃ y, E.RegularCrossing w y ∧
      riemannianEDistOf E.outputMetric q y ≤ ENNReal.ofReal (Real.exp (9 * Kb * (s - a)) * ℓ) := by
  obtain ⟨u', w', hu', hw', hd⟩ := hslab hK hℓ hroom hRm hw
  have hr0 : 0 ≤ Real.exp (9 * Kb * (s - a)) * ℓ := by positivity
  have hcross' : E.RegularCrossing u'.val q := hu'.symm ▸ hcross
  have hmid : Real.exp (9 * Kb * (s - a)) * ℓ < (Real.exp (9 * Kb * (s - a)) * ℓ + A) / 2 := by
    linarith
  have hmidA : (Real.exp (9 * Kb * (s - a)) * ℓ + A) / 2 < A := by linarith
  have hprot' : riemannianClosedBallOf E.outputMetric q
      ((Real.exp (9 * Kb * (s - a)) * ℓ + A) / 2) ⊆ interior (range E.oldOutput) := by
    refine Set.Subset.trans ?_ hprot
    intro y hy
    exact lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hmidA)
  obtain ⟨y, hy1, hy2⟩ := terminal_ball_survives E hcross' hr0 hmid hprot' w' hd
  exact ⟨y, hw' ▸ hy2, hy1⟩

end DifferentialGeometry.RicciFlow.LongTime
