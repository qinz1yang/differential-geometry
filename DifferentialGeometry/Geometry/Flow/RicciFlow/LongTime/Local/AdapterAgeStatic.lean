module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeCaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitnessTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Window

open DifferentialGeometry.Topology.Manifold.Attachment in
private local instance quotientChartedSpace_P6M {B : ℝ} {hB : 0 < B} :
    ChartedSpace ThreeSpace (StandardCap.InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace StandardCap.transitionEnd_pos hB

open DifferentialGeometry.Topology.Manifold.Attachment in
private local instance quotientIsManifold_P6M {B : ℝ} {hB : 0 < B} :
    IsManifold ThreeModel ∞ (StandardCap.InsertionQuotient hB) :=
  radialCapAttachment_isManifold StandardCap.transitionEnd_pos hB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
  {d : normalizedDatum g x₀ δ k} {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}

theorem rescale_windowMetric_inner
    (w : StandardCap.CanonicalStaticInsertionWitness d A hA D m ε) (c : ℝ) (hc : 0 < c)
    (hD : 0 < D) (x : standardCapWindow D) (v z : TangentSpace ThreeModel x) :
    (w.rescale c hc hD).windowMetric.inner x v z = w.windowMetric.inner x v z := by
  have hlaw := StandardCap.canonicalStaticInsertionWitness_rescaling_laws w c hc
    (w.rescale c hc hD)
  have hgeo := hlaw.1
  have hout := hlaw.2.1
  have hwin : (w.rescale c hc hD).window = w.window :=
    ContinuousMap.ext fun y => congrFun hgeo.window y
  rw [StandardCap.CanonicalStaticInsertionWitness.window_inner,
    StandardCap.CanonicalStaticInsertionWitness.window_inner, hout, hwin, scaleMetric_inner,
    metricScalarAt_scaleMetric, mul_mul_mul_comm, inv_mul_cancel₀ hc.ne', one_mul]

end Window

section Presentation

variable {P Q D₀ N₀ : OrientedThreeStage.{u}}

private local instance stageSecondCountable_P6M : SecondCountableTopology P.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier

private local instance opensLocallyCompact_P6M (U : TopologicalSpace.Opens P.Carrier) :
    LocallyCompactSpace U :=
  ChartedSpace.locallyCompactSpace ThreeSpace U

private local instance threeFinrank_P6M : Fact (Module.finrank ℝ ThreeSpace = 3) := ⟨by simp⟩

structure TerminalStaticPresentation_P6M
    (X : SmoothCutCapTransition P Q D₀ N₀)
    (U : TopologicalSpace.Opens P.Carrier) (h : SmoothRiemannianMetric ThreeModel U)
    (g : Q.Metric) (fixed : StaticCapScaffold) (D : ℝ) (m : ℕ) (ε : ℝ)
    (b : {b : X.trace.tubes.Boundary //
      ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore}) where
  delta : ℝ
  order : ℕ
  neck : NormalizedNeck h delta order
  witness : StaticCapWitness neck fixed D m ε
  inclusion : C(witness.Output, Q.Carrier)
  inclusion_smooth : IsSmoothEmbedding ThreeModel ThreeModel ∞ inclusion
  inclusion_metric : ∀ x V W, witness.metric.inner x V W =
    g.inner (inclusion x) (mfderiv ThreeModel ThreeModel inclusion x V)
      (mfderiv ThreeModel ThreeModel inclusion x W)
  cap_eq : ∀ x : ThreeBall,
    X.trace.presentation (X.trace.capping.cap b.1 x) = Sum.inl (inclusion (witness.cap x))
  attaching_eq : (witness.attaching : Sphere 2 → Sphere 2) = X.trace.capping.attaching b.1
  retainedPoint : (x : neckRetainedCollar delta) →
    {p : X.trace.tubes.core // p ∈ X.trace.retainedCore}
  retained_point_eq : ∀ x : neckRetainedCollar delta, ∀ hx : x.1 ∈ neckBuffer delta,
    (retainedPoint x).1.1 = (neck.chart ⟨x.1, hx⟩).1
  retained_eq : ∀ x,
    X.trace.presentation (X.trace.capping.coreInclusion (retainedPoint x).1) =
      Sum.inl (inclusion (witness.retained x))

namespace TerminalStaticPresentation_P6M

variable {X : SmoothCutCapTransition P Q D₀ N₀} {fixed : StaticCapScaffold} {D ε : ℝ} {m : ℕ}
  {b : {b : X.trace.tubes.Boundary //
    ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore}}

def ofPresented {a s : ℝ} {E : MetricCutCapEvent P Q a s}
    {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b) :
    TerminalStaticPresentation_P6M E.transition E.incoming.terminalRegularOpen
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

def toPresented {a s : ℝ} {E : MetricCutCapEvent P Q a s}
    {b : E.RetainedBoundaryIndex}
    (S : TerminalStaticPresentation_P6M E.transition E.incoming.terminalRegularOpen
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
    {h : SmoothRiemannianMetric ThreeModel U} {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    TerminalStaticPresentation_P6M X U (scaleMetric μ⁻¹ (inv_pos.mpr hμ) h)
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
    {h : SmoothRiemannianMetric ThreeModel U} {h' : SmoothRiemannianMetric ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) :
    TerminalStaticPresentation_P6M X V h' g fixed D m ε b := by
  subst hUV
  obtain rfl := eq_of_heq hh
  exact S

private theorem castOpen_delta {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric ThreeModel U} {h' : SmoothRiemannianMetric ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) :
    (S.castOpen hUV hh).delta = S.delta := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private theorem castOpen_scale {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric ThreeModel U} {h' : SmoothRiemannianMetric ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) :
    (S.castOpen hUV hh).neck.scale = S.neck.scale := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private theorem castOpen_sphereMark {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric ThreeModel U} {h' : SmoothRiemannianMetric ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) :
    (S.castOpen hUV hh).neck.sphereMark = S.neck.sphereMark := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private theorem castOpen_chart_val {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric ThreeModel U} {h' : SmoothRiemannianMetric ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b)
    (x : neckBuffer (S.castOpen hUV hh).delta) (hx : x.1 ∈ neckBuffer S.delta) :
    ((S.castOpen hUV hh).neck.chart x).1 = (S.neck.chart ⟨x.1, hx⟩).1 := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private theorem castOpen_window {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric ThreeModel U} {h' : SmoothRiemannianMetric ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) :
    (S.castOpen hUV hh).inclusion.comp (S.castOpen hUV hh).witness.window =
      S.inclusion.comp S.witness.window := by
  subst hUV
  obtain rfl := eq_of_heq hh
  rfl

private def Canonical {U : TopologicalSpace.Opens P.Carrier}
    {h : SmoothRiemannianMetric ThreeModel U} {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) : Prop :=
  ∃ (x₀ : U) (δ : ℝ) (k : ℕ) (d : normalizedDatum h x₀ δ k)
    (w : StandardCap.CanonicalStaticInsertionWitness
      d fixed.collarLength fixed.collar_pos D m ε),
    metricScalarAt h x₀ = S.neck.scale ∧
    (∀ x (v z : TangentSpace ThreeModel x), w.windowMetric.inner x v z =
      S.neck.scale * g.inner ((S.inclusion.comp S.witness.window) x)
        (mfderiv ThreeModel ThreeModel (S.inclusion.comp S.witness.window) x v)
        (mfderiv ThreeModel ThreeModel (S.inclusion.comp S.witness.window) x z)) ∧
    ∀ z : ThreeBall, ∃ x : standardCapWindow D,
      ‖x.val‖ ≤ StandardCap.transitionEnd ∧
      (S.inclusion.comp S.witness.window) x = S.inclusion (S.witness.cap z)

private theorem castOpen_canonical {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric ThreeModel U} {h' : SmoothRiemannianMetric ThreeModel V}
    (hh : HEq h h') {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) (hS : S.Canonical) :
    (S.castOpen hUV hh).Canonical := by
  subst hUV
  obtain rfl := eq_of_heq hh
  exact hS

private theorem real_rescale_mul_P6M {μ : ℝ} (hμ : 0 < μ) (s Y : ℝ) :
    s * Y = μ * s * (μ⁻¹ * Y) := by
  field_simp

private theorem rescale_canonical {U : TopologicalSpace.Opens P.Carrier}
    {h : SmoothRiemannianMetric ThreeModel U} {g : Q.Metric}
    (S : TerminalStaticPresentation_P6M X U h g fixed D m ε b) (hS : S.Canonical)
    (μ : ℝ) (hμ : 0 < μ) : (S.rescale μ hμ).Canonical := by
  obtain ⟨x₀, δ, k, d, w, hscal, hwin, hcap⟩ := hS
  refine ⟨x₀, δ, k, d.rescaled μ⁻¹ (inv_pos.mpr hμ),
    w.rescale μ⁻¹ (inv_pos.mpr hμ) S.witness.radius_pos, ?_, ?_, hcap⟩
  · change metricScalarAt (scaleMetric μ⁻¹ (inv_pos.mpr hμ) h) x₀ = μ * S.neck.scale
    rw [metricScalarAt_scaleMetric, inv_inv, hscal]
  · intro x v z
    rw [rescale_windowMetric_inner, hwin x v z]
    exact real_rescale_mul_P6M hμ _ _

private theorem toPresented_canonical {a s : ℝ} {E : MetricCutCapEvent P Q a s}
    {b : E.RetainedBoundaryIndex}
    (S : TerminalStaticPresentation_P6M E.transition E.incoming.terminalRegularOpen
      E.terminal.metric E.outputMetric fixed D m ε b) (hS : S.Canonical) :
    S.toPresented.hasCanonicalWindow := hS

private theorem ofPresented_canonical {a s : ℝ} {E : MetricCutCapEvent P Q a s}
    {b : E.RetainedBoundaryIndex} (S : E.PresentedStaticCap fixed D m ε b)
    (hS : S.hasCanonicalWindow) : (ofPresented S).Canonical := hS

end TerminalStaticPresentation_P6M

namespace MetricCutCapEvent.PresentedStaticCap

variable {a s : ℝ} {E : MetricCutCapEvent P Q a s} {fixed : StaticCapScaffold} {D ε : ℝ}
  {m : ℕ} {b : E.RetainedBoundaryIndex}

def rescale (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    (E.rescale μ hμ).PresentedStaticCap fixed D m ε b :=
  TerminalStaticPresentation_P6M.toPresented
    (((TerminalStaticPresentation_P6M.ofPresented S).rescale μ hμ).castOpen
      (E.incoming.rescale_terminalRegularOpen μ hμ).symm
      (E.terminal.rescale_metric_heq μ hμ).symm)

theorem rescale_delta (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    (S.rescale μ hμ).delta = S.delta :=
  TerminalStaticPresentation_P6M.castOpen_delta _ _ _

theorem rescale_scale (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    (S.rescale μ hμ).neck.scale = μ * S.neck.scale :=
  TerminalStaticPresentation_P6M.castOpen_scale _ _ _

theorem rescale_sphereMark (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ)
    (hμ : 0 < μ) : (S.rescale μ hμ).neck.sphereMark = S.neck.sphereMark :=
  TerminalStaticPresentation_P6M.castOpen_sphereMark _ _ _

theorem rescale_chart_val (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ)
    (x : neckBuffer (S.rescale μ hμ).delta) (hx : x.1 ∈ neckBuffer S.delta) :
    ((S.rescale μ hμ).neck.chart x).1 = (S.neck.chart ⟨x.1, hx⟩).1 :=
  TerminalStaticPresentation_P6M.castOpen_chart_val _ _ _ x hx

theorem rescale_window (S : E.PresentedStaticCap fixed D m ε b) (μ : ℝ) (hμ : 0 < μ) :
    (S.rescale μ hμ).window = S.window :=
  TerminalStaticPresentation_P6M.castOpen_window _ _ _

theorem hasCanonicalWindow_rescale (S : E.PresentedStaticCap fixed D m ε b)
    (hS : S.hasCanonicalWindow) (μ : ℝ) (hμ : 0 < μ) :
    (S.rescale μ hμ).hasCanonicalWindow := by
  unfold rescale
  have h1 := TerminalStaticPresentation_P6M.ofPresented_canonical S hS
  have h2 := (TerminalStaticPresentation_P6M.ofPresented S).rescale_canonical h1 μ hμ
  have h3 := ((TerminalStaticPresentation_P6M.ofPresented S).rescale μ hμ).castOpen_canonical
    (E.incoming.rescale_terminalRegularOpen μ hμ).symm
    (E.terminal.rescale_metric_heq μ hμ).symm h2
  exact TerminalStaticPresentation_P6M.toPresented_canonical _ h3

end MetricCutCapEvent.PresentedStaticCap

end Presentation

end DifferentialGeometry.RicciFlow.Surgery.Topology
