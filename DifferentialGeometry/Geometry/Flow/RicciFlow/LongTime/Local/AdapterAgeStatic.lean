module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeCaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime.Local
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Window

open DifferentialGeometry.Topology.Manifold.Attachment in
private local instance quotientChartedSpace_P6M {B : ℝ} {hB : 0 < B} :
    ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace DifferentialGeometry.Geometry.Neck.transitionEnd_pos hB

open DifferentialGeometry.Topology.Manifold.Attachment in
private local instance quotientIsManifold_P6M {B : ℝ} {hB : 0 < B} :
    IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Surgery.StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold DifferentialGeometry.Geometry.Neck.transitionEnd_pos hB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}

theorem rescale_windowMetric_inner
    (w : Surgery.StandardCap.CanonicalStaticInsertionWitness d A hA D m ε) (c : ℝ) (hc : 0 < c)
    (hD : 0 < D) (x : StaticCap.standardCapWindow D) (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    (w.rescale c hc hD).windowMetric.inner x v z = w.windowMetric.inner x v z := by
  have hlaw := DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.canonicalStaticInsertionWitness_rescaling_laws w c hc
    (w.rescale c hc hD)
  have hgeo := hlaw.1
  have hout := hlaw.2.1
  have hwin : (w.rescale c hc hD).window = w.window :=
    ContinuousMap.ext fun y => congrFun hgeo.window y
  rw [Surgery.StandardCap.CanonicalStaticInsertionWitness.window_inner,
    Surgery.StandardCap.CanonicalStaticInsertionWitness.window_inner, hout, hwin, scaleMetric_inner,
    metricScalarAt_scaleMetric, mul_mul_mul_comm, inv_mul_cancel₀ hc.ne', one_mul]

end Window

section Presentation

variable {P Q D₀ N₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}

private local instance stageSecondCountable_P6M : SecondCountableTopology P.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier

section
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D₀ N₀} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
  {b : {b : X.trace.tubes.Boundary //
    ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore}}

def ofPresented {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b) :
    Surgery.TerminalStaticPresentation E.transition E.incoming.terminalRegularOpen
      E.terminal.metric E.outputMetric fixed D m ε b where
  delta := S.delta
  order := S.order
  neck := S.neck
  witness := S.witness
  inclusion := S.inclusion
  inclusion_smooth := S.inclusion_smooth
  inclusion_metric := S.inclusion_metric
  cap_eq := S.cap_eq
  attaching_eq := S.attaching_eq
  retainedPoint := S.retainedPoint
  retained_point_eq := S.retained_point_eq
  retained_eq := S.retained_eq

def toPresented {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {b : E.RetainedBoundaryIndex}
    (S : Surgery.TerminalStaticPresentation E.transition E.incoming.terminalRegularOpen
      E.terminal.metric E.outputMetric fixed D m ε b) :
    E.PresentedStaticCap fixed D m ε b where
  delta := S.delta
  order := S.order
  neck := S.neck
  witness := S.witness
  inclusion := S.inclusion
  inclusion_smooth := S.inclusion_smooth
  inclusion_metric := S.inclusion_metric
  cap_eq := S.cap_eq
  attaching_eq := S.attaching_eq
  retainedPoint := S.retainedPoint
  retained_point_eq := S.retained_point_eq
  retained_eq := S.retained_eq

def rescale {U : TopologicalSpace.Opens P.Carrier}
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    Surgery.TerminalStaticPresentation X U (scaleMetric μ⁻¹ (inv_pos.mpr hμ) h)
      (scaleMetric μ⁻¹ (inv_pos.mpr hμ) g) fixed D m ε b where
  delta := S.delta
  order := S.order
  neck := S.neck.rescale μ hμ
  witness := S.witness.rescale μ hμ
  inclusion := S.inclusion
  inclusion_smooth := S.inclusion_smooth
  inclusion_metric := by
    intro x V W
    exact congrArg (fun z : ℝ => μ⁻¹ * z) (S.inclusion_metric x V W)
  cap_eq := S.cap_eq
  attaching_eq := S.attaching_eq
  retainedPoint := S.retainedPoint
  retained_point_eq := S.retained_point_eq
  retained_eq := S.retained_eq

def castOpen {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) :
    Surgery.TerminalStaticPresentation X V h' g fixed D m ε b := by
  subst hUV
  obtain rfl := eq_of_heq hh
  exact S

private theorem castOpen_delta {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) :
    (Local.castOpen hUV hh S).delta = S.delta := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private theorem castOpen_scale {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) :
    (Local.castOpen hUV hh S).neck.scale = S.neck.scale := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private theorem castOpen_sphereMark {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) :
    (Local.castOpen hUV hh S).neck.sphereMark = S.neck.sphereMark := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private theorem castOpen_chart_val {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b)
    (x : StaticCap.neckBuffer (Local.castOpen hUV hh S).delta) (hx : x.1 ∈ StaticCap.neckBuffer S.delta) :
    ((Local.castOpen hUV hh S).neck.chart x).1 = (S.neck.chart ⟨x.1, hx⟩).1 := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private theorem castOpen_window {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) :
    (Local.castOpen hUV hh S).inclusion.comp (Local.castOpen hUV hh S).witness.window =
      S.inclusion.comp S.witness.window := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private def Canonical {U : TopologicalSpace.Opens P.Carrier}
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) : Prop :=
  ∃ (x₀ : U) (δ : ℝ) (k : ℕ) (d : normalizedDatum h x₀ δ k)
    (w : Surgery.StandardCap.CanonicalStaticInsertionWitness
      d fixed.collarLength fixed.collar_pos D m ε),
    metricScalarAt h x₀ = S.neck.scale ∧
    (∀ x (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x), w.windowMetric.inner x v z =
      S.neck.scale * g.inner ((S.inclusion.comp S.witness.window) x)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S.inclusion.comp S.witness.window) x v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (S.inclusion.comp S.witness.window) x z)) ∧
    ∀ z : Topology.Manifold.ThreeBall, ∃ x : StaticCap.standardCapWindow D,
      ‖x.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      (S.inclusion.comp S.witness.window) x = S.inclusion (S.witness.cap z)

private theorem castOpen_canonical {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {h' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) (hS : S.Canonical) :
    (Local.castOpen hUV hh S).Canonical := by
  subst hUV
  obtain rfl := eq_of_heq hh
  exact hS

private theorem real_rescale_mul_P6M {μ : ℝ} (hμ : 0 < μ) (s Y : ℝ) :
    s * Y = μ * s * (μ⁻¹ * Y) := by
  field_simp

private theorem rescale_canonical {U : TopologicalSpace.Opens P.Carrier}
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g : Q.Metric}
    (S : Surgery.TerminalStaticPresentation X U h g fixed D m ε b) (hS : S.Canonical)
    (μ : ℝ) (hμ : 0 < μ) : (Local.rescale S μ hμ).Canonical := by
  obtain ⟨x₀, δ, k, d, w, hscal, hwin, hcap⟩ := hS
  refine ⟨x₀, δ, k, d.rescaled μ⁻¹ (inv_pos.mpr hμ),
    w.rescale μ⁻¹ (inv_pos.mpr hμ) S.witness.radius_pos, ?_, ?_, hcap⟩
  · change metricScalarAt (scaleMetric μ⁻¹ (inv_pos.mpr hμ) h) x₀ = μ * S.neck.scale
    rw [metricScalarAt_scaleMetric, inv_inv, hscal]
  · intro x v z
    rw [rescale_windowMetric_inner, hwin x v z]
    exact real_rescale_mul_P6M hμ _ _

private theorem toPresented_canonical {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {b : E.RetainedBoundaryIndex}
    (S : Surgery.TerminalStaticPresentation E.transition E.incoming.terminalRegularOpen
      E.terminal.metric E.outputMetric fixed D m ε b) (hS : S.Canonical) :
    S.toPresented.hasCanonicalWindow := hS

private theorem ofPresented_canonical {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
    {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b)
    (hS : S.hasCanonicalWindow) : (ofPresented S).Canonical := hS

end

namespace MetricCutCapEvent.PresentedStaticCap
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s} {fixed : StaticCap.StaticCapScaffold} {D ε : ℝ}
  {m : ℕ} {b : E.RetainedBoundaryIndex}

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.rescale (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    (E.rescale μ hμ).PresentedStaticCap fixed D m ε b :=
  Local.toPresented
    (Local.castOpen
      (E.incoming.rescale_terminalRegularOpen μ hμ).symm
      (E.terminal.rescale_metric_heq μ hμ).symm
      (Local.rescale (Local.ofPresented S) μ hμ))

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.rescale_delta (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    (S.rescale μ hμ).delta = S.delta :=
  Local.castOpen_delta _ _ _

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.rescale_scale (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    (S.rescale μ hμ).neck.scale = μ * S.neck.scale :=
  Local.castOpen_scale _ _ _

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.rescale_sphereMark (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ)
    (hμ : 0 < μ) : (S.rescale μ hμ).neck.sphereMark = S.neck.sphereMark :=
  Local.castOpen_sphereMark _ _ _

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.rescale_chart_val (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ)
    (x : StaticCap.neckBuffer (S.rescale μ hμ).delta) (hx : x.1 ∈ StaticCap.neckBuffer S.delta) :
    ((S.rescale μ hμ).neck.chart x).1 = (S.neck.chart ⟨x.1, hx⟩).1 :=
  Local.castOpen_chart_val _ _ _ x hx

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.rescale_window (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    (S.rescale μ hμ).window = S.window :=
  Local.castOpen_window _ _ _

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_rescale (S : E.PresentedStaticCap fixed D m ε b)
    (hS : S.hasCanonicalWindow) (μ : ℝ) (hμ : 0 < μ) :
    (S.rescale μ hμ).hasCanonicalWindow := by
  unfold EventData.MetricCutCapEvent.PresentedStaticCap.rescale
  have h1 := Local.ofPresented_canonical S hS
  have h2 := Local.rescale_canonical (Local.ofPresented S) h1 μ hμ
  have h3 := Local.castOpen_canonical
    (E.incoming.rescale_terminalRegularOpen μ hμ).symm
    (E.terminal.rescale_metric_heq μ hμ).symm
    (Local.rescale (Local.ofPresented S) μ hμ) h2
  exact Local.toPresented_canonical _ h3

end MetricCutCapEvent.PresentedStaticCap

end Presentation

end DifferentialGeometry.RicciFlow.LongTime.Local
