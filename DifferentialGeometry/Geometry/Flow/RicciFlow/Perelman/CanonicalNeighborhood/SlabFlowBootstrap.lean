module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabLimitMetricEquation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRicciTensorLimit
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartMetricJets
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabRm04Limit

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

public section

set_option autoImplicit false
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Coordinates

section ChartReconstruction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabGram_model_to_manifold
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (p : M)
    (i j : Fin (Module.finrank ℝ E))
    (hmodel : ContDiffOn ℝ ∞
      (fun q : ℝ × E => chartGramOnE (I := I) (g q.1) p i j q.2)
      (J ×ˢ (extChartAt I p).target)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => chartGramMatrix (I := I) (g q.1) p q.2 i j)
      (J ×ˢ (trivializationAt E (TangentSpace I) p).baseSet) := by
  let U := J ×ˢ (trivializationAt E (TangentSpace I) p).baseSet
  have hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun q : ℝ × M => (q.1, extChartAt I p q.2)) U := by
    refine ContMDiffOn.prodMk_space contMDiffOn_fst ?_
    refine (contMDiffOn_extChartAt (I := I) (n := ∞) (x := p)).comp
      contMDiffOn_snd ?_
    rintro ⟨t, x⟩ ⟨_, hx⟩
    apply Set.mem_preimage.mpr
    simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx
  have hmaps : MapsTo (fun q : ℝ × M => (q.1, extChartAt I p q.2)) U
      (J ×ˢ (extChartAt I p).target) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hxsrc : x ∈ (extChartAt I p).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx
    exact ⟨ht, (extChartAt I p).map_source hxsrc⟩
  have hcomp := hmodel.contMDiffOn.comp hf hmaps
  refine hcomp.congr ?_
  rintro ⟨t, x⟩ ⟨_, hx⟩
  have hxsrc : x ∈ (extChartAt I p).source := by
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    simpa only [trivializationAt_baseSet_eq_chartAt_source] using hx
  change chartGramMatrix (I := I) (g t) p x i j =
    chartGramMatrix (I := I) (g t) p ((extChartAt I p).symm (extChartAt I p x)) i j
  rw [(extChartAt I p).left_inv hxsrc]

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabMetricCLM_Ioo
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((g q.1).inner q.2))
      (Set.Ioo a b ×ˢ Set.univ) := by
  exact DifferentialGeometry.Geometry.Metric.metricCLMSection_jointContMDiffOn_of_chartGram_Ioo (I := I) g a b hgram

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabMetricFrame_Ioo
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hgram : ∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (I := I) (g p.1) x₀ p.2 i j)
        (Set.Ioo a b ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet))
    {Idx : Type*}
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E (∞ : WithTop ℕ∞) frame u) (i j : Idx) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (g p.1).inner p.2 (frame i p.2) (frame j p.2))
      (Set.Ioo a b ×ˢ u) := by
  have hψ : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2
        ((g q.1).inner q.2))
      (Set.Ioo a b ×ˢ u) :=
    (slabMetricCLM_Ioo (I := I) g a b hgram).mono
      (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (frame i p.2))
      (Set.Ioo a b ×ˢ u) :=
    (hframe.contMDiffOn i).comp contMDiffOn_snd (fun p hp => hp.2)
  have hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' E p.2 (frame j p.2))
      (Set.Ioo a b ×ˢ u) :=
    (hframe.contMDiffOn j).comp contMDiffOn_snd (fun p hp => hp.2)
  have happ := ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (E₃ := Bundle.Trivial M ℝ)
    (b := fun p : ℝ × M => p.2) (s := Set.Ioo a b ×ˢ u)
    (ψ := fun p : ℝ × M => (g p.1).inner p.2)
    (v := fun p : ℝ × M => frame i p.2)
    (w := fun p : ℝ × M => frame j p.2) hψ hv hw
  intro p hp
  have hpx := happ p hp
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hpx
  exact hpx.2

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] in
private theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.slabMetricFamilySmooth_of_gram
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a ≤ b)
    (hgram : ∀ (p : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M => chartGramMatrix (I := I) (g q.1) p q.2 i j)
        (Icc a b ×ˢ (trivializationAt E (TangentSpace I) p).baseSet))
    (hcoeff : ∀ (x : M) (v w : TangentSpace I x),
      ContinuousOn (fun t => (g t).inner x v w) (Icc a b))
    (htensor : DifferentialGeometry.Geometry.Metric.Family.tensor0SFamilyContinuousOnSet (I := I) 2 (Icc a b)
      (fun t x => metricTensorField (I := I) (g t) x)) :
    DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (TimeInterval.RealTimeInterval.closed a b hab) g := by
  have hgramOpen : ∀ (p : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun q : ℝ × M => chartGramMatrix (I := I) (g q.1) p q.2 i j)
        (Ioo a b ×ˢ (trivializationAt E (TangentSpace I) p).baseSet) :=
    fun p i j => (hgram p i j).mono fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, hq.2⟩
  by_cases hlt : a < b
  · have hcont : ∀ (p : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun q : ℝ × M => chartGramMatrix (I := I) (g q.1) p q.2 i j)
          (Ico a b ×ˢ (trivializationAt E (TangentSpace I) p).baseSet) :=
      fun p i j => (hgram p i j).continuousOn.mono
        (fun q hq => ⟨⟨hq.1.1, hq.1.2.le⟩, hq.2⟩)
    obtain ⟨htime, _, _, hframe⟩ :=
      DifferentialGeometry.Geometry.Metric.Family.metricFamilySmoothOn_of_chartGram (I := I) g hlt hgramOpen hcont
    exact ⟨htime, hcoeff, htensor, hframe⟩
  · refine ⟨?_, hcoeff, htensor, ?_⟩
    · intro x v w t ht
      exact (hlt (ht.1.trans ht.2)).elim
    · intro Idx _ frame u hframe i j p hp
      exact (hlt (hp.1.1.trans hp.1.2)).elim

end ChartReconstruction

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}

theorem IsSlabLimit.isSolutionOn_of_spatialJets
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hlim : IsSlabLimit L delta hd g)
    (hjets : ∀ (p : L.space.M) (r : ℕ) (i j : Fin (Module.finrank ℝ ThreeSpace)),
      ContinuousOn (fun q : ℝ × ThreeSpace => iteratedFDeriv ℝ r
        (chartGramOnE (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) p i j) q.2)
        (Icc (-delta) 0 ×ˢ (extChartAt DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel p).target)) :
    IsSolutionOn (flowOn (N := L.space.M)
       g) (TimeInterval.RealTimeInterval.closed (-delta) 0 (by linarith)) := by
  have hpde : ∀ t ∈ Ioo (-delta) 0, ∀ (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x),
      HasDerivAt (fun s => (g s).inner x v w)
        (-2 * ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v w) t :=
    fun t ht => IsSlabLimit.metric_hasDerivAt L hle hlim ht
  have hgram : ∀ (p : L.space.M) (i j : Fin (Module.finrank ℝ ThreeSpace)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) 𝓘(ℝ) ∞
        (fun q : ℝ × L.space.M => chartGramMatrix (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g q.1) p q.2 i j)
        (Icc (-delta) 0 ×ˢ (trivializationAt ThreeSpace (TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p).baseSet) := by
    intro p i j
    have hmodel := chartGramPi_contDiffOn_of_spatialJets g p (by linarith : -delta < 0)
      (isOpen_extChartAt_target (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) p) Subset.rfl (hjets p)
      hpde
    exact slabGram_model_to_manifold g (Icc (-delta) 0) p i j
      ((contDiffOn_pi.mp (contDiffOn_pi.mp hmodel i)) j)
  have hsmooth := slabMetricFamilySmooth_of_gram g (by linarith : -delta ≤ 0) hgram
    (IsSlabLimit.metricCoeff_continuousOn L hle hlim)
    (IsSlabLimit.metricTensor_cont L hle hlim)
  exact isSolutionOn_of_reg g hsmooth hpde
    (IsSlabLimit.scalar_continuousOn L hle hlim)
    (fun t ht x => scalarTime_of_joint g (Icc (-delta) 0)
      (uniqueDiffOn_Icc (by linarith)) hgram t ht x)
    (IsSlabLimit.ricciTensor_cont L hle hlim)
    (IsSlabLimit.rm04Tensor_cont L hle hlim)

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section x_descaf_design_111_09

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open _root_.Bundle Filter Set DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {X : Compactness.Foundations.FlowSequence.{u}} {depthBound : ℝ}

private theorem slabClosed_ricciCoeff_continuousOn
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    ContinuousOn (fun t => ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v w) (Set.Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hev := (slabComparison_ricciTensor_cont L hle hk hcomp hab hsub).eval_continuous
    (P := ↥(Set.Icc a b)) (τ := fun q => (q : ℝ)) (b := fun _ => x)
    continuous_subtype_val (fun q => q.2) continuous_const
    (v := fun j _ => vec2 v w j) (fun _ => continuous_const)
  refine hev.congr (fun q => ?_)
  exact metricRicciAt_apply_eq_ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g (q : ℝ)) x v w

theorem slabComparison_metric_hasDerivWithinAt
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta a b : ℝ}
    (hle : delta ≤ depthBound) {k : ℕ → ℕ} (hk : StrictMono k)
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hcomp : SlabComparison L delta k g) (hab : a < b)
    (hsub : Set.Icc a b ⊆ Set.Icc (-delta) 0)
    {t : ℝ} (ht : t ∈ Set.Icc a b)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v w) (Set.Icc a b) t := by
  have hf := slabComparison_metricCoeff_continuousOn L hle hcomp hab.le hsub x v w
  have hRic := slabClosed_ricciCoeff_continuousOn L hle hk hcomp hab.le hsub x v w
  apply Analysis.hasDerivIcc_of_int hab hf (continuousOn_const.mul hRic) _ ht
  intro s hs
  have ha := (hsub (Set.left_mem_Icc.mpr hab.le)).1
  have hb := (hsub (Set.right_mem_Icc.mpr hab.le)).2
  exact slabComparison_metric_hasDerivAt L hle hk hcomp
    ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩ x v w

theorem IsSlabLimit.metric_hasDerivWithinAt
    (L : Compactness.Limits.StaticTerminalLimit X depthBound) {delta : ℝ} {hd : 0 < delta}
    (hle : delta ≤ depthBound) {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M}
    (hlim : IsSlabLimit L delta hd g)
    {t : ℝ} (ht : t ∈ Set.Icc (-delta) 0)
    (x : L.space.M) (v w : TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel x) :
    HasDerivWithinAt (fun s => (g s).inner x v w)
      (-2 * ricciTensor (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (g t) x v w) (Set.Icc (-delta) 0) t := by
  obtain ⟨_, k, hk, hconv⟩ := hlim
  have hcomp : SlabComparison L delta k g := by
    intro K hK a b hab hsub order eps heps
    filter_upwards [hconv K hK a b hab hsub order eps heps] with i hi
    exact hi.2.2
  exact slabComparison_metric_hasDerivWithinAt L hle hk hcomp
    (by linarith) Set.Subset.rfl ht x v w

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end
end x_descaf_design_111_09
