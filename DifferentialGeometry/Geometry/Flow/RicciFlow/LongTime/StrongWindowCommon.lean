module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongNeckFullCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckPullbackTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeckSurvivorSlab
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal Manifold ContDiff
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.RicciRestriction (metricScalarAt_restrictOpen)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u v

def HwinYoung (ε D₀ θ₀ Cu : ℝ) : Prop :=
  ∀ (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (Ctime Cgrad : ℝ≥0) (Dw θw τw : ℝ),
    0 < Dw → θw < 1 →
    ∃ (Rw : ℝ) (mw : ℕ), Dw + 1 < Rw ∧
    ∀ qcan : ℝ, 0 < qcan →
    ∃ (δmax ρmax εcap : ℝ), 0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters) (δbound ρbound : ℝ),
      p₀.modelAccuracy ≤ εcap → Rw ≤ p₀.modelRadius → mw ≤ p₀.modelOrder →
      δbound ≤ δmax → ρbound ≤ ρmax →
    ∀ H : Surgery.Topology.RetainedCoreHistory.{u}, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory) →
      p₀.recenterConstant * δbound ≤ 1 / 2 →
    ∀ (p : Surgery.Topology.CutoffParameters) (records : ∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p),
      H.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
    ∀ (k : Fin (H.eventCount + 1)) (s : ℝ) (Gk : (H.stage k).IncomingSlab (H.time k) s),
      Gk.flow.metric (H.time k) = H.initialMetric k →
      H.EventSlabsDerivative Ctime qcan k →
      Gk.DerivativeBoundBefore Ctime qcan s → Gk.GradientBoundBefore Cgrad qcan s →
      H.StronglyCanonicalWhereFull k Gk ε ε Cu (max Cu (Cgrad : ℝ)) qcan
        fun y t => H.CapWindowPoint records k y t Dw θw ∧
          ¬ H.CapWindowPoint records k y t D₀ θ₀ ∧ Gk.flow.scalar t y * (t - H.time k) < τw

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

structure _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.WindowDatum (H : Surgery.Topology.RetainedCoreHistory.{u}) {p : Surgery.Topology.CutoffParameters}
    (records : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (k : Fin (H.eventCount + 1)) (y : (H.stage k).Carrier) (t Dw θw : ℝ) where
  j : Fin H.eventCount
  hl : j.succ ≤ k
  A : Surgery.Topology.BackwardPointTrace H.toHistory j.succ k hl y
  b : (H.toHistory.event j).RetainedBoundaryIndex
  x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius
  hx : A.point j.succ le_rfl hl = ((records j).static b).window x
  hnorm : ‖x.val‖ < Dw + 1
  htime : t - H.time j.succ ≤ θw * (((records j).static b).neck.scale)⁻¹

variable {H : Surgery.Topology.RetainedCoreHistory.{u}} {p : Surgery.Topology.CutoffParameters}
  {records : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H.toHistory i p}
  {k : Fin (H.eventCount + 1)} {y : (H.stage k).Carrier} {t Dw θw : ℝ}

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.WindowDatum.scale (d : H.WindowDatum records k y t Dw θw) : ℝ :=
  ((records d.j).static d.b).neck.scale

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.WindowDatum.scale_pos (d : H.WindowDatum records k y t Dw θw) :
    0 < d.scale :=
  ((records d.j).static d.b).neck.scale_pos

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.capWindowPoint_iff_nonempty_windowDatum :
    H.CapWindowPoint records k y t Dw θw ↔ Nonempty (H.WindowDatum records k y t Dw θw) :=
  ⟨fun ⟨j, hl, A, b, x, hx, hn, ht⟩ => ⟨⟨j, hl, A, b, x, hx, hn, ht⟩⟩,
    fun ⟨d⟩ => ⟨d.j, d.hl, d.A, d.b, d.x, d.hx, d.hnorm, d.htime⟩⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.WindowDatum.late_or_far (d : H.WindowDatum records k y t Dw θw) {D₀ θ₀ : ℝ}
    (hnc : ¬ H.CapWindowPoint records k y t D₀ θ₀) :
    θ₀ * d.scale⁻¹ < t - H.time d.j.succ ∨
      (D₀ + 1 ≤ ‖d.x.val‖ ∧ t - H.time d.j.succ ≤ θ₀ * d.scale⁻¹) := by
  by_cases hT : θ₀ * d.scale⁻¹ < t - H.time d.j.succ
  · exact Or.inl hT
  · refine Or.inr ⟨?_, not_lt.mp hT⟩
    by_contra hx
    exact hnc ⟨d.j, d.hl, d.A, d.b, d.x, d.hx, not_le.mp hx, not_lt.mp hT⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.WindowDatum.late_iff {d : H.WindowDatum records k y t Dw θw} {θ₀ : ℝ} :
    θ₀ * d.scale⁻¹ < t - H.time d.j.succ ↔ θ₀ < d.scale * (t - H.time d.j.succ) := by
  rw [← div_eq_mul_inv, div_lt_iff₀ d.scale_pos, mul_comm]

end RetainedCoreHistory

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.time_lt_of_le (H : EventData.ObservedHistory.{u}) {k first : Fin (H.eventCount + 1)} {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) (hle : first ≤ k) : H.time first < s :=
  (H.time_strictMono.monotone hle).trans_lt G.lt

structure _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.SurvivorNeckPackage (H : EventData.ObservedHistory.{u}) (k : Fin (H.eventCount + 1)) {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) (first : Fin (H.eventCount + 1))
    (hle : first ≤ k) where
  gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first k hle)
  slab_eq : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ k),
    ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
      gflow τ = H.backwardSurvivorSlabMetric first k hle j hf hl τ
  cur_eq : ∀ τ ∈ Ico (H.time k) s,
    gflow τ = (G.flow.metric τ).restrictOpen (H.backwardSurvivorDomain first k hle)
  sol : IsSolutionOn ({ metric := gflow } :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)) (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s (H.time_lt_of_le G hle))

variable {H : EventData.ObservedHistory.{u}} {k : Fin (H.eventCount + 1)} {s : ℝ}
  {G : (H.stage k).IncomingSlab (H.time k) s} {first : Fin (H.eventCount + 1)} {hle : first ≤ k}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.nonempty_survivorNeckPackage (H : EventData.ObservedHistory.{u})
    {k : Fin (H.eventCount + 1)} {s : ℝ} (G : (H.stage k).IncomingSlab (H.time k) s)
    (first : Fin (H.eventCount + 1)) (hle : first ≤ k)
    (hinit : G.flow.metric (H.time k) = H.initialMetric k) :
    Nonempty (H.SurvivorNeckPackage k G first hle) := by
  obtain ⟨gflow, hslab, hcur, hsol⟩ :=
    H.exists_backwardSurvivor_incomingSlab_flow first k hle G hinit
  exact ⟨⟨gflow, hslab, hcur, hsol⟩⟩

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.SurvivorNeckPackage.flow (P : H.SurvivorNeckPackage k G first hle) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle) :=
  { metric := P.gflow }

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.SurvivorNeckPackage.full_of_strongNeck (P : H.SurvivorNeckPackage k G first hle)
    {eps t : ℝ} {y : (H.stage k).Carrier} (z : H.backwardSurvivorDomain first k hle)
    (hz : z.val = y) (htk : H.time k ≤ t) (hdepth : H.time first ≤ t - (G.flow.scalar t y)⁻¹)
    (nk : StrongNeck P.flow (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s (H.time_lt_of_le G hle)) eps z t) : H.HistoryStrongNeckFull k G eps y t :=
  ⟨first, hle, H.time_lt_of_le G hle, P.gflow, htk, hdepth, P.slab_eq, P.cur_eq, P.sol, z,
    hz, ⟨nk⟩⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.SurvivorNeckPackage.scalar_eq (P : H.SurvivorNeckPackage k G first hle) {t : ℝ}
    (ht : t ∈ Ico (H.time k) s) (z : H.backwardSurvivorDomain first k hle) :
    P.flow.scalar t z = G.flow.scalar t z.val := by
  change metricScalarAt (P.gflow t) z = metricScalarAt (G.flow.metric t) z.val
  rw [P.cur_eq t ht, metricScalarAt_restrictOpen]

end ObservedHistory

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
  [T2Space N] [SigmaCompactSpace N]

def mapIsometryLift {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [CompleteSpace E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {Z : Type*} [TopologicalSpace Z] [ChartedSpace H' Z]
    [IsManifold J ∞ Z] [T2Space Z]
    {k : ℝ → SmoothRiemannianMetric J Z} {g₁ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
    {g₂ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {F : Z → N} {V : Set Z} {times : Set ℝ}
    {order : ℕ} {eps : ℝ} (C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn k g₁ F V times order eps)
    (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞)
    (hiso : ∀ s, ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
      (g₂ s).inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) = (g₁ s).inner z v w)
    (hF : ∀ y ∈ V, MDifferentiableAt J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y) (hV : ∀ y ∈ V, F y ∈ e.source) :
    DifferentialGeometry.Geometry.Neck.MetricComparisonOn k g₂ (fun y => e (F y)) V times order eps where
  pullback := C.pullback
  pullback_eq s y hy v := by
    have hc : mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (fun y => e (F y)) y =
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e (F y)).comp (mfderiv J DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y) :=
      mfderiv_comp y (e.mdifferentiableAt (by decide) (hV y hy)) (hF y hy)
    rw [C.pullback_eq s y hy v, hc, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hiso s (F y) (hV y hy)]
  jet := C.jet
  jet_zero := C.jet_zero
  jet_succ := C.jet_succ
  equivalence := C.equivalence
  close := C.close

def strongNeckOfLocalPullback {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
    {ι : N → M} (hι : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ ι) (hinj : Function.Injective ι)
    {eps t : ℝ} {x : N} (nk : StrongNeck (S.localPullback ι hι) D eps x t) :
    StrongNeck S D eps (ι x) t := by
  have hex : ∃ e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞, e.source = univ ∧ (e : N → M) = ι := by
    obtain ⟨e, hs, -, hf'⟩ := DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
      (hι.isLocalDiffeomorphOn univ) isOpen_univ ⟨x, trivial⟩ hinj.injOn
    exact ⟨e, hs, hf'⟩
  have hspec := Classical.choose_spec hex
  let buildStrongNeck_C12X : ∀ (e : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N M ∞),
      (∀ y : N, y ∈ e.source) →
      ((e : N → M) = ι) →
      StrongNeck S D eps (ι x) t := by
    intro e hmem he
    have hQ : S.scalar t (ι x) = (S.localPullback ι hι).scalar t x :=
      (DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_scalar S ι hι t x).symm
    have hQpos : 0 < S.scalar t (ι x) := hQ ▸ nk.Q_pos
    let g₁ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N :=
      rescaledMetric (S.localPullback ι hι) t ((S.localPullback ι hι).scalar t x) nk.Q_pos
    let g₂ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M :=
      rescaledMetric S t (S.scalar t (ι x)) hQpos
    have hres_rescaled_localPull_C12X : ∀ s, g₁ s = localPullMetric (g₂ s) ι hι := by
      intro s
      change rescaledMetric (S.localPullback ι hι) t
          ((S.localPullback ι hι).scalar t x) nk.Q_pos s =
        localPullMetric (rescaledMetric S t (S.scalar t (ι x)) hQpos s) ι hι
      rw [DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.rescaledMetric_congr_scale S t hQpos nk.Q_pos hQ]
      simp only [rescaledMetric]
      rw [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.localPullback_metric]
      exact (DifferentialGeometry.localPullMetric_scaleMetric
        (S.metric (parabolicTime t ((S.localPullback ι hι).scalar t x) s)) ι hι
        ((S.localPullback ι hι).scalar t x) nk.Q_pos).symm
    have hiso : ∀ s, ∀ z ∈ e.source, ∀ v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel z,
        (g₂ s).inner (e z) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z v) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel e z w) =
          (g₁ s).inner z v w := by
      intro s z _ v w
      rw [hres_rescaled_localPull_C12X s]
      rw [localPullMetric_inner]
      rw [he]
    have hF : ∀ y ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹, MDifferentiableAt Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel nk.map y := fun y hy =>
      nk.map.mdifferentiableAt (by decide) (nk.domain hy)
    refine
      { eps_pos := nk.eps_pos
        eps_small := nk.eps_small
        Q_pos := hQpos
        cylinder := nk.cylinder
        map := nk.map.trans e
        center := nk.center
        center_eq := ?_
        domain := ?_
        time_domain := by rw [hQ]; exact nk.time_domain
        comparison := mapIsometryLift (k := nk.cylinder.metric)
          (g₁ := g₁) (g₂ := g₂) (F := nk.map)
          (V := univ ×ˢ Ioo (-eps⁻¹) eps⁻¹)
          (times := Icc (-1) 0) (order := ⌈eps⁻¹⌉₊) (eps := eps)
          nk.comparison e hiso hF (fun y _ => hmem _) }
    · rw [PartialDiffeomorph.trans_apply, nk.center_eq]
      exact congrFun he x
    · intro y hy
      rw [PartialDiffeomorph.trans_source]
      exact ⟨nk.domain hy, hmem _⟩
  exact buildStrongNeck_C12X (Classical.choose hex)
    (fun y => hspec.1.symm ▸ mem_univ y) hspec.2

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {k : Fin (H.eventCount + 1)} {s : ℝ}
  {G : (H.stage k).IncomingSlab (H.time k) s} {first : Fin (H.eventCount + 1)} {hle : first ≤ k}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.SurvivorNeckPackage.full_of_model (P : H.SurvivorNeckPackage k G first hle)
    {N : Type v} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]
    [T2Space N] (Ξ : N → H.backwardSurvivorDomain first k hle) (hΞ : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ Ξ)
    (hinj : Function.Injective Ξ) {q t₀ : ℝ} (hq : 0 < q) (ht₀ : t₀ ∈ Ico (H.time first) s)
    {DS : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := N))
    (hS : ∀ τ, S.metric τ = localPullMetric (scaleMetric q hq (P.gflow (t₀ + τ / q))) Ξ hΞ)
    {eps T : ℝ} {z : N} (nk : StrongNeck S DS eps z T) {y : (H.stage k).Carrier}
    (hyz : (Ξ z).val = y) (htk : H.time k ≤ t₀ + T / q) (hts : t₀ + T / q < s)
    (hdepth : H.time first ≤ t₀ + T / q - (G.flow.scalar (t₀ + T / q) y)⁻¹) :
    H.HistoryStrongNeckFull k G eps y (t₀ + T / q) := by
  have : SigmaCompactSpace (H.backwardSurvivorDomain first k hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorDomain first k hle).isOpen)
  set t := t₀ + T / q with ht
  have ht₀D : t₀ ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s
      (H.time_lt_of_le G hle)).carrier := ht₀
  have hscal : P.flow.scalar t (Ξ z) = G.flow.scalar t y := by
    rw [P.scalar_eq ⟨htk, hts⟩, hyz]
  have hSscal : S.scalar T z = q⁻¹ * G.flow.scalar t y := by
    change metricScalarAt (S.metric T) z = _
    rw [hS T, metricScalarAt_localPull, metricScalarAt_scaleMetric, ← ht, ← hscal]
    rfl
  have hRpos : 0 < G.flow.scalar t y := by
    have h := nk.Q_pos
    rw [hSscal] at h
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hq)).mp h
  have hD : Icc (T - (S.scalar T z)⁻¹) T ⊆
      (parabolicInterval (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s
        (H.time_lt_of_le G hle)) t₀ q ht₀D).carrier := by
    intro σ hσ
    change t₀ + σ / q ∈ Ico (H.time first) s
    rw [hSscal, mul_inv, inv_inv] at hσ
    have h1 : (T - q * (G.flow.scalar t y)⁻¹) / q ≤ σ / q :=
      div_le_div_of_nonneg_right hσ.1 hq.le
    have h2 : σ / q ≤ T / q := div_le_div_of_nonneg_right hσ.2 hq.le
    rw [sub_div, mul_div_cancel_left₀ _ hq.ne'] at h1
    constructor <;> linarith
  let nk₁ : StrongNeck (parabolicSolution (P.flow.localPullback Ξ hΞ) t₀ q hq) _ eps z T :=
    nk.ofMetricEq (fun τ => by
      rw [parabolicSolution_metric, hS τ, localPullMetric_scaleMetric]
      rfl) hD
  let nk₂ := (nk₁.ofParabolic t₀ q hq ht₀D T).castTime (show parabolicTime t₀ q T = t from rfl)
  let nk₃ : StrongNeck P.flow (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s (H.time_lt_of_le G hle)) eps (Ξ z) t := LongTime.strongNeckOfLocalPullback hΞ hinj nk₂
  exact P.full_of_strongNeck (Ξ z) hyz htk hdepth nk₃

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime

end
