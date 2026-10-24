import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private local instance : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

theorem linkedCanonicalWindow_restrictCanonicalWindow
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} {E : MetricCutCapEvent P Q a s}
    {fixed : StaticCapScaffold} {D D' ε ε' : ℝ} {m m' : ℕ} {b : E.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) (hS : S.hasCanonicalWindow)
    (hD' : 0 < D') (hD'D : D' ≤ D) (hm : m' ≤ m) (hε : ε ≤ ε')
    (hcap : StandardCap.transitionEnd < D' + 1)
    (hlink : linkedCanonicalWindow S) :
    linkedCanonicalWindow (S.restrictCanonicalWindow hS hD' hD'D hm hε) := by
  obtain ⟨x₀, δ, k, d, w, hscale, hmetric, hcover, hδ, hk⟩ := hlink
  let w' := (w.weakenOrderAccuracy hm hε).restrictWindow hD' hD'D
  have heq : w.windowMetric = S.witness.windowMetric :=
    SmoothRiemannianMetric.ext_inner fun x v z =>
      (hmetric x v z).trans (S.window_inner x v z).symm
  have heq' : w'.windowMetric =
      (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.windowMetric := by
    rw [MetricCutCapEvent.PresentedStaticCap.restrictCanonicalWindow_windowMetric]
    dsimp only [w']
    rw [StandardCap.CanonicalStaticInsertionWitness.restrictWindow_windowMetric,
      StandardCap.CanonicalStaticInsertionWitness.weakenOrderAccuracy_windowMetric,
      heq]
  refine ⟨x₀, δ, k, d, w', hscale, ?_, ?_, hδ, hk⟩
  · intro x v z
    rw [heq']
    exact (S.restrictCanonicalWindow hS hD' hD'D hm hε).window_inner x v z
  · intro z
    obtain ⟨x, hx, hpoint⟩ := hcover z
    refine ⟨⟨x.val, hx.trans_lt hcap⟩, hx, ?_⟩
    change S.window
      ⟨x.val, (hx.trans_lt hcap).trans_le (add_le_add hD'D (le_refl 1))⟩ =
        S.inclusion (S.witness.cap z)
    exact hpoint

private theorem p5l_datum_transport {P P' : OrientedThreeStage.{u}} (hP : P = P')
    {U : TopologicalSpace.Opens P.Carrier} {U' : TopologicalSpace.Opens P'.Carrier}
    (hU : HEq U U') {h : SmoothRiemannianMetric ThreeModel U}
    {h' : SmoothRiemannianMetric ThreeModel U'} (hh : HEq h h')
    {δ : ℝ} {k : ℕ} (x₀ : U) (d : normalizedDatum h x₀ δ k) {A : ℝ} {hA : 0 < A}
    {D ε : ℝ} {m : ℕ}
    (w : StandardCap.CanonicalStaticInsertionWitness
      d A hA D m ε) :
    ∃ (x₀' : U') (d' : normalizedDatum h' x₀' δ k)
      (w' : StandardCap.CanonicalStaticInsertionWitness
        d' A hA D m ε),
      w'.windowMetric = w.windowMetric ∧ metricScalarAt h' x₀' = metricScalarAt h x₀ := by
  subst hP
  cases hU
  cases hh
  exact ⟨x₀, d, w, rfl, rfl⟩

theorem linkedCanonicalWindow_of_terminal_heq
    {P Q P' Q' : OrientedThreeStage.{u}} {a s a' s' : ℝ}
    {E : MetricCutCapEvent P Q a s} {E' : MetricCutCapEvent P' Q' a' s'}
    (hP : P = P')
    (hU : HEq E.incoming.terminalRegularOpen E'.incoming.terminalRegularOpen)
    (hh : HEq E.terminal.metric E'.terminal.metric)
    {fixed fixed' : StaticCapScaffold} (hfixed : fixed = fixed') {D ε : ℝ} {m : ℕ}
    {b : E.RetainedBoundaryIndex} {b' : E'.RetainedBoundaryIndex}
    (S : E.PresentedStaticCap fixed D m ε b) (S' : E'.PresentedStaticCap fixed' D m ε b')
    (hS' : S'.hasCanonicalWindow) (hdelta : S'.delta = S.delta)
    (hscale : S'.neck.scale = S.neck.scale)
    (hwin : S'.witness.windowMetric = S.witness.windowMetric)
    (hlink : linkedCanonicalWindow S) : linkedCanonicalWindow S' := by
  subst hfixed
  obtain ⟨x₀, δ, k, d, w, hscale0, hmetric, -, hδ, hk⟩ := hlink
  obtain ⟨-, -, -, -, -, -, -, hcover⟩ := hS'
  obtain ⟨x₀', d', w', hw', hsc'⟩ := p5l_datum_transport hP hU hh x₀ d w
  have heq : w.windowMetric = S.witness.windowMetric :=
    SmoothRiemannianMetric.ext_inner fun x v z =>
      (hmetric x v z).trans (S.window_inner x v z).symm
  refine ⟨x₀', δ, k, d', w', hsc'.trans (hscale0.trans hscale.symm), ?_, hcover,
    hδ.trans_eq hdelta.symm, hk⟩
  intro x v z
  rw [hw', heq, ← hwin]
  exact S'.window_inner x v z

end DifferentialGeometry.RicciFlow.LongTime
