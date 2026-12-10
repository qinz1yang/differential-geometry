module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpFamilyChange
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.TerminalWindowConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TerminalWindow

public section

section


open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open Set Function Filter Bundle _root_.Manifold
open scoped _root_.Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {X : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowSeq (I := I)}
variable {P : PointedRiemannianManifold (I := I)}
variable {subseq : Nat → Nat}
variable (Φ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedCGHMaps (I := I) X P subseq)


end DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit

end

end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.exists_halfLineMetricConvergenceData_of_expanding_windows
    {X : Compactness.Foundations.FlowSequence.{u}} (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hconnected : ConnectedSpace P.limit.M)
    (hprecompact : ∀ i, IsCompact (closure (P.maps.source i)))
    (hsourceconn : ∀ i, IsConnected (P.maps.source i))
    (hnested : ∀ i, closure (P.maps.source i) ⊆ P.maps.source (i + 1))
    (hcapture : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceCapture P.maps)
    (hnonnegative : SecLower P.limit.metric 0 Set.univ)
    (hzero : ∀ i, 0 ∈ (X.interval i).carrier)
    (hwindow : ∀ A : ℝ, ∀ᶠ i in atTop,
      Icc (-A) 0 ⊆ (X.interval i).carrier ∧ Ioo (-A) 0 ⊆ (X.interval i).regular)
    {C : ℝ} (hcurv : ∀ᶠ i in atTop, ∀ t ∈ (X.interval i).carrier,
      ∀ y, PointedFlowData.rmNormSq (X.term i) t y ≤ C) :
    let Φ := Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero
    ∃ (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Φ) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ)
      (_ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ),
      Nonempty (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData Φ P.limit.metric bf hsrc) := by
  classical
  let Φ := Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero
  have hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Φ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ.source_open i)
  have htgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Φ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Φ.target_open i)
  obtain ⟨bf⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.nonempty_bumpFamily Φ
  refine ⟨bf, hsrc, htgt, ?_⟩
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.nonempty_halfLineMetricConvergenceData (Φ := Φ)
  intro n ρ hρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((P.strictMono.comp hρ).tendsto_atTop.eventually (hwindow ((n : ℝ) + 2)))
  let k : ℕ → ℕ := fun i => ρ (i + N)
  have hk : StrictMono k := hρ.comp (fun _ _ h => Nat.add_lt_add_right h N)
  have hcarrier : ∀ i, Icc (-((n : ℝ) + 2)) 0 ⊆
      (X.interval (P.subseq (k i))).carrier :=
    fun i => (hN (i + N) (by omega)).1
  have hregular : ∀ i, Ioo (-((n : ℝ) + 2)) 0 ⊆
      (X.interval (P.subseq (k i))).regular :=
    fun i => (hN (i + N) (by omega)).2
  let L := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.staticTerminalLimitOfWindow P hcanonical hconnected
    hprecompact hsourceconn hnested hcapture hnonnegative k hk hcarrier hregular hcurv
  have hw : 0 < (n : ℝ) + 1 := by positivity
  have hwd : (n : ℝ) + 1 < (n : ℝ) + 2 := by linarith
  obtain ⟨cg, ksrc, ktgt, σ, hσ, gInf, hconv⟩ :=
    L.exists_bumpMetricConvergence_on_window hw hwd
  let τ : ℕ → ℕ := fun i => σ i + N
  have hτ : StrictMono τ := fun _ _ h => Nat.add_lt_add_right (hσ h) N
  refine ⟨τ, hτ, gInf, ?_⟩
  have hconv' := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence.mono (Φ := _) hconv
    (Set.Icc_subset_Icc (by linarith : -((n : ℝ) + 1) ≤ -(n : ℝ)) le_rfl)
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence.congr_source_metric hσ (hρ.comp hτ) hconv'
  intro i t ht x hx hy v w
  exact (Compactness.Fields.pointed_srcMetric_inner_eq_pullback
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold (L.windowSequence (hw.le.trans hwd.le))
      L.space L.subseq L.maps) ksrc (σ i) t x hx v w).trans
    (Compactness.Fields.pointed_srcMetric_inner_eq_pullback Φ hsrc
      ((ρ ∘ τ) i) t x hy v w).symm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem _root_.DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.window_bumpMetricConvergence_of_halfLine
    {X : Compactness.Foundations.FlowSequence.{u}} (P : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit (X.atTime 0))
    (hcanonical : ∀ k, P.convergence.metrics.domain k =
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.CanonicalMetricCompactness.canonicalSourceData P.maps k)
    (hconnected : ConnectedSpace P.limit.M)
    (hprecompact : ∀ i, IsCompact (closure (P.maps.source i)))
    (hsourceconn : ∀ i, IsConnected (P.maps.source i))
    (hnested : ∀ i, closure (P.maps.source i) ⊆ P.maps.source (i + 1))
    (hcapture : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricSourceCapture P.maps)
    (hnonnegative : SecLower P.limit.metric 0 Set.univ)
    (hzero : ∀ i, 0 ∈ (X.interval i).carrier)
    {bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    {hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)}
    (co : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.HalfLineMetricConvergenceData (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero)
      P.limit.metric bf hsrc)
    {A width C : ℝ} (hw : 0 < width) (hwd : width < A) (N : ℕ)
    (hcarrier : ∀ i, Icc (-A) 0 ⊆
      (X.interval (P.subseq (co.φ (i + N)))).carrier)
    (hregular : ∀ i, Ioo (-A) 0 ⊆
      (X.interval (P.subseq (co.φ (i + N)))).regular)
    (hcurv : ∀ᶠ i in atTop, ∀ t ∈ (X.interval i).carrier,
      ∀ y, PointedFlowData.rmNormSq (X.term i) t y ≤ C) :
    let k : ℕ → ℕ := fun i => co.φ (i + N)
    let hk : StrictMono k := co.strictMono.comp (fun _ _ h => Nat.add_lt_add_right h N)
    let L := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.staticTerminalLimitOfWindow P hcanonical hconnected
      hprecompact hsourceconn hnested hcapture hnonnegative k hk hcarrier hregular hcurv
    let Ψ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold (L.windowSequence (hw.le.trans hwd.le))
      L.space L.subseq L.maps
    ∃ (cg : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Ψ) (ksrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Ψ)
      (_ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Ψ),
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence Ψ L.space.metric cg ksrc id co.gInf (-width) 0 := by
  classical
  let k : ℕ → ℕ := fun i => co.φ (i + N)
  have hk : StrictMono k := co.strictMono.comp (fun _ _ h => Nat.add_lt_add_right h N)
  let L := DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.MetricCompactLimit.staticTerminalLimitOfWindow P hcanonical hconnected
    hprecompact hsourceconn hnested hcapture hnonnegative k hk hcarrier hregular hcurv
  let Ψ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold (L.windowSequence (hw.le.trans hwd.le))
    L.space L.subseq L.maps
  have ksrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Ψ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Ψ.source_open i)
  have ktgt : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Ψ := fun i =>
    DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (Ψ.target_open i)
  obtain ⟨cg⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.nonempty_bumpFamily Ψ
  refine ⟨cg, ksrc, ktgt, ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge width
  have hconv := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence.mono (Φ := _) (co.convergenceOn n)
    (Set.Icc_subset_Icc (neg_le_neg hn) le_rfl)
  have hshift : StrictMono (fun i : ℕ => i + N) :=
    fun _ _ h => Nat.add_lt_add_right h N
  have htail := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence.comp (Φ := _) hconv (fun i => i + N) hshift
  apply DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence.congr_source_metric (co.strictMono.comp hshift)
    strictMono_id htail
  intro i t ht x hx hy v w
  exact (Compactness.Fields.pointed_srcMetric_inner_eq_pullback
    (Compactness.Foundations.FlowSequence.singletonTimeMaps P.maps 0 hzero) hsrc
      ((co.φ ∘ fun i => i + N) i) t x hx v w).trans
    (Compactness.Fields.pointed_srcMetric_inner_eq_pullback Ψ ksrc i t x hy v w).symm

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end
