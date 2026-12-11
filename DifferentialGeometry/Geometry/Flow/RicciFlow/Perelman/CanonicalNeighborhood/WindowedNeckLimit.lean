module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckLimitTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckParabolicTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckRegionBoundary
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LineCylinderNeck

public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem StrongNeck.eventually_transport_of_windowed_models
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha : ℝ} {p : L.M} (nk : StrongNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps p 0)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha) :
    ∀ᶠ i in atTop, ∃ nk' : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha)
        ((W (phi i)).embedding (F.map i p)) (t (phi i)),
      nk'.map = Geometry.Metric.partialDiffeomorphTransMixed nk.map
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let T := fun i => parabolicSolution (S (phi i)) (t (phi i))
    ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos
  have hT (i : ℕ) : IsSolutionOn (T i) _ :=
    parabolicSolution_isSolutionOn (S (phi i)) (hS (phi i)) (t (phi i))
      ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos (W (phi i)).time_mem
  let B : Set Geometry.Neck.Cylinder := univ ×ˢ Icc (-alpha⁻¹) alpha⁻¹
  have hB : IsCompact B := isCompact_univ.prod isCompact_Icc
  have hrad : alpha⁻¹ < eps⁻¹ :=
    inv_strictAnti₀ nk.eps_pos (heps.trans_le (Geometry.Neck.neckModelTolerance_le alpha))
  have hBsource : B ⊆ nk.map.source := by
    intro y hy
    exact nk.domain ⟨hy.1, (neg_lt_neg hrad).trans_le hy.2.1, hy.2.2.trans_lt hrad⟩
  let K := nk.map '' B
  have hK : IsCompact K := hB.image_of_continuousOn
    (nk.map.contMDiffOn_toFun.continuousOn.mono hBsource)
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace ThreeSpace L.M
  let _ : RegularSpace L.M := inferInstance
  obtain ⟨U, hUopen, hKU, _hUuniv, hUcompact⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  let U' : TopologicalSpace.Opens L.M := ⟨U, hUopen⟩
  let nk0 := nk.mono heps.le
    ((Geometry.Neck.neckModelTolerance_le alpha).trans_lt
      ((lt_add_of_pos_left alpha ha).trans (by simpa only [two_mul] using hsmall)))
  have houter : ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk0.map y ∈ K := by
    intro y hy
    exact ⟨y, ⟨hy.1, hy.2.1.le, hy.2.2.le⟩, rfl⟩
  have hcomp (A : ℝ) (hA : 0 < A) (order : ℕ) (eta : ℝ) (heta : 0 < eta) :
      ∀ᶠ i in atTop, closure U ⊆ (Psi i).source ∧
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (T i).metric
          (Psi i) (closure U) (Icc (-A) 0) order eta) :=
    WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      hUcompact hA order heta
  have hsource : ∀ᶠ i in atTop, (U' : Set L.M) ⊆ (Psi i).source :=
    (hcomp 1 zero_lt_one 0 1 zero_lt_one).mono fun _ hi => subset_closure.trans hi.1
  have hdinv : Tendsto (fun i => (delta (phi i))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hdelta.comp hphi, .of_forall fun i => (W (phi i)).eps_pos⟩)
  have htimes : ∀ A : ℝ, 0 < A → ∀ᶠ i in atTop,
      Icc (-A) 0 ⊆ (parabolicInterval (D (phi i)) (t (phi i))
        ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).time_mem).carrier ∧
      Ioo (-A) 0 ⊆ (parabolicInterval (D (phi i)) (t (phi i))
        ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).time_mem).regular := by
    intro A _hA
    refine (hdinv.eventually_ge_atTop A).mono fun i hi => ?_
    obtain ⟨hcarrier, hregular⟩ := (W (phi i)).normalized_window (hreg (phi i))
    exact ⟨(Icc_subset_Icc (neg_le_neg hi) le_rfl).trans hcarrier,
      (Ioo_subset_Ioo (neg_le_neg hi) le_rfl).trans hregular⟩
  have hcompare : ∀ A : ℝ, 0 < A → ∀ order : ℕ, ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (T i).metric
        (Psi i) U' (Icc (-A) 0) order eta) := by
    intro A hA order eta heta
    refine (hcomp A hA order eta heta).mono fun i hi => ?_
    obtain ⟨C⟩ := hi.2
    exact ⟨C.mono subset_closure le_rfl le_rfl⟩
  have hnecks := nk0.eventually_transport_of_comparisons L.isSolution ha hsmall U' hUcompact
    hK hKU houter T hT Psi hsource htimes hcompare
  refine hnecks.mono fun i hi => ?_
  obtain ⟨nk', hmap⟩ := hi
  have hh : ∃ out : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (Psi i p)
      (parabolicTime (t (phi i)) ((S (phi i)).scalar (t (phi i)) (x (phi i))) 0),
      out.map = Geometry.Metric.partialDiffeomorphTransMixed nk.map (Psi i) := by
    refine ⟨nk'.ofParabolic (t (phi i)) ((S (phi i)).scalar (t (phi i)) (x (phi i)))
      (W (phi i)).scalar_pos (W (phi i)).time_mem 0, ?_⟩
    exact hmap
  rw [parabolicTime_zero] at hh
  exact hh

theorem LocalNeck.eventually_transport_of_windowed_models
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha : ℝ} {p : L.M} {U : Set L.M} (nk : LocalNeck L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps p 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha) :
    ∀ᶠ i in atTop, ∃ nk' : LocalNeck (S (phi i)) (D (phi i)) (2 * alpha)
        ((W (phi i)).embedding (F.map i p)) (t (phi i))
        ((Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' U),
      nk'.strong.map = Geometry.Metric.partialDiffeomorphTransMixed nk.strong.map
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  have hh := nk.strong.eventually_transport_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps
  filter_upwards [hh] with i hi
  obtain ⟨nk', hmap⟩ := hi
  let Psi : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ :=
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hregion : nk'.region = Psi '' U := by
    change nk'.map '' (univ ×ˢ Icc (-10 : ℝ) 10) = Psi '' U
    calc
      nk'.map '' (univ ×ˢ Icc (-10 : ℝ) 10) =
          Psi '' (nk.strong.map '' (univ ×ˢ Icc (-10 : ℝ) 10)) := by
        rw [hmap]
        exact (Set.image_image (fun y : L.M => Psi y) nk.strong.map
          (univ ×ˢ Icc (-10 : ℝ) 10)).symm
      _ = Psi '' U := congrArg (fun V : Set L.M => Psi '' V) nk.region_eq.symm
  have hout : ∃ out : LocalNeck (S (phi i)) (D (phi i)) (2 * alpha)
      ((W (phi i)).embedding (F.map i p)) (t (phi i)) nk'.region,
      out.strong.map = Geometry.Metric.partialDiffeomorphTransMixed nk.strong.map Psi :=
    ⟨nk'.toLocalNeck, hmap⟩
  rwa [hregion] at hout

theorem eventually_strongNeck_of_windowed_models_of_line
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval) {kappaL : ℝ}
    (hL : IsAncientKappaSolution kappaL L) (hbase : PointedFlowScalarAtBase L 1)
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection L.M) (γ : ℝ → L.M)
    (hγ : ∀ a b, DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) (γ a) (γ b) = |a - b|)
    (hγ0 : γ 0 = L.basepoint)
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {alpha : ℝ} (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11) :
    ∀ᶠ i in atTop,
      Nonempty (StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i))) := by
  have htol : 0 < Geometry.Neck.neckModelTolerance alpha := Geometry.Neck.neckModelTolerance_pos ha
  let beta := min (Geometry.Neck.neckModelTolerance alpha / 2) (1 / 22)
  have hbeta : 0 < beta := lt_min (half_pos htol) (by norm_num)
  have hbeta1 : beta < 1 / 11 := (min_le_right _ _).trans_lt (by norm_num)
  have hbetaTol : beta < Geometry.Neck.neckModelTolerance alpha :=
    (min_le_left _ _).trans_lt (half_lt_self htol)
  obtain ⟨nk⟩ := KappaSolutions.exists_strongNeck_of_line L hL hbase o γ hγ hγ0 hbeta hbeta1
  let _ : ConnectedSpace L.M := hL.connected
  have hcomplete : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete (L.atTime 0) := hL.complete 0 (by simp)
  filter_upwards [StrongNeck.eventually_transport_of_windowed_models hS W hdelta hreg L
    hcomplete hphi F hcmp nk ha hsmall hbetaTol] with i hi
  obtain ⟨nk', _⟩ := hi
  have hpt : (W (phi i)).embedding (F.map i L.basepoint) = x (phi i) := by
    rw [show F.map i L.basepoint = (W (phi i)).model.basepoint from F.basepoint_map i]
    exact (W (phi i)).base_map
  exact ⟨hpt ▸ nk'⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
