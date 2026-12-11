module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalDiffeomorphTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalToleranceMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapCollarDepth
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedCanonicalBoundsLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalInnerRadius
public import DifferentialGeometry.Geometry.Neck.CanonicalMetricSandwich
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedShiTerminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedPositiveBufferedLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedNeckLimit
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonDistanceConvergence
public import DifferentialGeometry.Topology.Compactness.ProductChartThickening
public import DifferentialGeometry.Topology.Manifold.CollarReparametrization
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps t : ℝ} {x : M} {U : Set M}

theorem LocalCap.exists_isotopy_image_tube_strip
    (cap : LocalCap S D eps x t U) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∃ F : ℝ → M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M,
      ContMDiff (𝓘(ℝ).prod DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : ℝ × M => (F q.1).symm q.2) ∧
      F 0 = Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ∞ ∧
      (∀ s, F s x = x ∧ (F s).symm x = x) ∧
      (∀ s, F s '' U = U ∧ (F s).symm '' U = U) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        F s '' cap.tube = cap.tubeMap '' (univ ×ˢ Icc (s * d) 1)) ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ interior U \ {x} ∧
        ∀ s, EqOn (F s) id Kᶜ ∧ EqOn (F s).symm id Kᶜ := by
  have hsource : univ ×ˢ Icc (0 : ℝ) 0 ⊆ cap.tubeMap.source := by
    intro z hz
    exact cap.tube_domain ⟨hz.1, hz.2.1, hz.2.2.trans zero_le_one⟩
  have hband : cap.tubeMap '' (univ ×ˢ Icc (0 : ℝ) 0) ⊆ interior U \ {x} := by
    rintro y ⟨⟨z, a⟩, ha, rfl⟩
    have ha0 : a = 0 := le_antisymm ha.2.2 ha.2.1
    subst a
    have hfront : cap.tubeMap (z, 0) ∈ frontier cap.core.carrier :=
      cap.inner_boundary ▸ ⟨(z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    refine ⟨cap.core_inside (cap.core.compact.isClosed.frontier_subset hfront), ?_⟩
    intro heq
    have heq' : cap.tubeMap (z, 0) = x := heq
    rw [heq'] at hfront
    exact hfront.2 cap.center_inside
  obtain ⟨l, u, hl, hu, hsrc, himg⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_larger_product_chart_band
      cap.tubeMap.toOpenPartialHomeomorph le_rfl hsource
      (isOpen_interior.sdiff isClosed_singleton) hband
  let b := min u (1 / 2 : ℝ)
  have hb : 0 < b := lt_min hu (by norm_num)
  have hbu : b ≤ u := min_le_left _ _
  have hb1 : b < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let d := b / 2
  have hd : 0 < d := half_pos hb
  have hdb : d < b := half_lt_self hb
  have hsub : (univ : Set (Sphere 2)) ×ˢ Ioo l b ⊆ univ ×ˢ Ioo l u :=
    Set.prod_mono (subset_refl _) (Ioo_subset_Ioo le_rfl hbu)
  obtain ⟨φ, _, _, _, hmove, hpos, hfix, F, hF, hFi, hF0, htrack, _, K, hK, hKU, hFfix⟩ :=
    cap.tubeMap.exists_collar_reparametrization_isotopy ⟨hl, hb⟩
      ⟨hl.trans hd, hdb⟩ (hsub.trans hsrc)
  have hKO : K ⊆ interior U \ {x} := hKU.trans ((Set.image_mono hsub).trans himg)
  have hxK : x ∉ K := fun hx => (hKO hx).2 (mem_singleton x)
  have hKU' : K ⊆ U := fun y hy => interior_subset (hKO hy).1
  refine ⟨d, hd, hdb.trans hb1, F, hF, hFi, hF0, ?_, ?_, ?_, K, hK, hKO, hFfix⟩
  · intro s
    exact ⟨(hFfix s).1 hxK, (hFfix s).2 hxK⟩
  · intro s
    have hfixU := (hFfix s).1.mono (compl_subset_compl.mpr hKU')
    have hfixUi := (hFfix s).2.mono (compl_subset_compl.mpr hKU')
    constructor
    · apply compl_injective
      exact ((F s).toEquiv.image_compl U).symm.trans hfixU.image_eq_self
    · apply compl_injective
      exact ((F s).symm.toEquiv.image_compl U).symm.trans hfixUi.image_eq_self
  · intro s hs
    have hzero : φ s 0 = s * d := by
      simpa only [sub_zero, zero_add] using hmove s hs
    have hone : φ s 1 = 1 := (hfix s).1 (by
      intro h
      exact (not_lt_of_ge hb1.le) h.2)
    have hinterval : φ s '' Icc (0 : ℝ) 1 = Icc (s * d) 1 := by
      rw [(φ s).continuous.image_Icc_of_strictMono (strictMono_of_deriv_pos (hpos s)), hzero, hone]
    calc
      F s '' cap.tube =
          cap.tubeMap '' ((Prod.map id (φ s)) '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
        rw [← cap.tube_eq, image_image, image_image]
        exact image_congr fun z hz => htrack s z (cap.tube_domain hz)
      _ = cap.tubeMap '' (univ ×ˢ Icc (s * d) 1) := by
        rw [prodMap_image_prod, image_id, hinterval]

theorem LocalCap.exists_isotopy_with_strict_tube_depth [PreconnectedSpace M]
    (cap : LocalCap S D eps x t U) (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {r : ℝ}
    (hdepth : ∀ y ∈ frontier cap.core.carrier, r ≤ DifferentialGeometry.Geometry.Neck.metricDistance g x y) :
    ∃ F : ℝ → M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M,
      ContMDiff (𝓘(ℝ).prod DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : ℝ × M => F q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : ℝ × M => (F q.1).symm q.2) ∧
      F 0 = Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ∞ ∧
      (∀ s, F s x = x ∧ (F s).symm x = x) ∧
      (∀ s, F s '' U = U ∧ (F s).symm '' U = U) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∃ r' : ℝ, r < r' ∧
        ∀ y ∈ F s '' cap.tube, r' ≤ DifferentialGeometry.Geometry.Neck.metricDistance g x y) ∧
      ∃ K : Set M, IsCompact K ∧ K ⊆ interior U \ {x} ∧
        ∀ s, EqOn (F s) id Kᶜ ∧ EqOn (F s).symm id Kᶜ := by
  obtain ⟨d, hd, hd1, F, hF, hFi, hF0, hFx, hFU, htube, hsupport⟩ :=
    cap.exists_isotopy_image_tube_strip
  refine ⟨F, hF, hFi, hF0, hFx, hFU, ?_, hsupport⟩
  intro s hs
  rw [htube s ⟨hs.1.le, hs.2⟩]
  exact cap.exists_uniform_depth_on_tube_strip g hdepth (mul_pos hs.1 hd)
    ((mul_le_mul_of_nonneg_right hs.2 hd.le).trans (by simpa only [one_mul] using hd1.le))

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end

public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem LocalCap.exists_strict_tube_depth [PreconnectedSpace M]
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {eps alpha : ℝ} {x : M} {U : Set M} (cap : LocalCap S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps x 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha)
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) {r : ℝ}
    (hdepth : ∀ y ∈ frontier cap.core.carrier, r ≤ DifferentialGeometry.Geometry.Neck.metricDistance g x y) :
    ∃ cap' : LocalCap S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (2 * alpha) x 0 U, ∃ r' : ℝ, r < r' ∧
      ∀ y ∈ cap'.tube, r' ≤ DifferentialGeometry.Geometry.Neck.metricDistance g x y := by
  obtain ⟨F, hF, _hFi, hF0, hFx, hFU, hstrict, _hsupport⟩ :=
    cap.exists_isotopy_with_strict_tube_depth g hdepth
  let τ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hτ : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcap := LocalCap.eventually_transport_of_diffeomorph_tendsto hS cap ha hsmall heps
    F hF hF0 τ hτ
  obtain ⟨n, hn⟩ := hcap.exists
  obtain ⟨cap', htube, _hcore, _hmap⟩ := hn
  have hτmem : τ n ∈ Ioc (0 : ℝ) 1 := by
    dsimp only [τ]
    constructor
    · positivity
    · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  obtain ⟨r', hrr', hdist⟩ := hstrict (τ n) hτmem
  have hout : ∃ cap'' : LocalCap S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (2 * alpha) (F (τ n) x) 0 (F (τ n) '' U),
      ∃ r' : ℝ, r < r' ∧ ∀ y ∈ cap''.tube, r' ≤ DifferentialGeometry.Geometry.Neck.metricDistance g x y := by
    refine ⟨cap', r', hrr', ?_⟩
    intro y hy
    exact hdist y (htube ▸ hy)
  erw [(hFx (τ n)).1, (hFU (τ n)).1] at hout
  exact hout

theorem CanonicalWitness.exists_cap_with_strict_depth [PreconnectedSpace M]
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {eps alpha C1 C2 : ℝ} {x : M} (K : CanonicalWitness S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 x 0)
    (cap : LocalCap S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps x 0 K.domain.carrier)
    (hcap : ∃ depth, K.alternative = CanonicalAlternative.cap cap depth)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha) :
    ∃ K' : CanonicalWitness S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (2 * alpha) C1 C2 x 0,
      K'.domain = K.domain ∧ K'.radius = K.radius ∧
      ∃ cap' : LocalCap S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (2 * alpha) x 0 K'.domain.carrier, ∃ depth,
        K'.alternative = CanonicalAlternative.cap cap' depth ∧
        ∀ y ∈ cap'.tube,
          10000 / Real.sqrt (S.scalar 0 x) < DifferentialGeometry.Geometry.Neck.metricDistance (S.metric 0) x y := by
  obtain ⟨depth, heq⟩ := hcap
  have hfrontier : ∀ y ∈ frontier cap.core.carrier,
      10000 / Real.sqrt (S.scalar 0 x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric 0) x y := by
    intro y hy
    rw [← cap.overlap_eq] at hy
    exact depth y hy.2
  obtain ⟨cap', r', hrr', hdepth⟩ := cap.exists_strict_tube_depth hS ha hsmall heps
    (S.metric 0) hfrontier
  have hdeep : ∀ y ∈ cap'.tube,
      10000 / Real.sqrt (S.scalar 0 x) ≤ DifferentialGeometry.Geometry.Neck.metricDistance (S.metric 0) x y :=
    fun y hy => hrr'.le.trans (hdepth y hy)
  have hv : K.alternative.requiresVolume := by rw [heq]; trivial
  let K' : CanonicalWitness S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (2 * alpha) C1 C2 x 0 :=
    { K with
      eps_pos := by positivity
      eps_lt_one := by linarith
      alternative := CanonicalAlternative.cap cap' hdeep
      volume := fun _ => K.volume hv }
  exact ⟨K', rfl, rfl, cap', hdeep, rfl, fun y hy => hrr'.trans_le (hdepth y hy)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
end

end

public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Topology.Homotopy.LoopModel DifferentialGeometry.Geometry.Comparison.Distance

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem LocalCap.eventually_transport_of_windowed_models
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha : ℝ} {p : L.M} {U : Set L.M} (cap : LocalCap L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps p 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha) :
    ∀ᶠ i in atTop, ∃ cap' : LocalCap (S (phi i)) (D (phi i)) (2 * alpha)
        ((W (phi i)).embedding (F.map i p)) (t (phi i))
        ((Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' U),
      cap'.tube = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' cap.tube ∧
      cap'.core.carrier = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' cap.core.carrier ∧
      cap'.tubeMap = cap.tubeMap.trans
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  classical
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hnecks : ∀ j : Fin cap.chain.count, ∀ᶠ i in atTop,
      ∃ nk : StrongNeck (S (phi i)) (D (phi i)) (2 * alpha) (Psi i (cap.chain.centers j)) (t (phi i)),
        nk.map = Geometry.Metric.partialDiffeomorphTransMixed (cap.chain.necks j).map (Psi i) := by
    intro j
    exact (cap.chain.necks j).eventually_transport_of_windowed_models hS W hdelta hreg
      L hcomplete hphi F hcmp ha hsmall heps
  have hsource : ∀ᶠ i in atTop, U ⊆ (Psi i).source := by
    have hh := WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      cap.isCompact_carrier zero_lt_one 0 zero_lt_one
    exact hh.mono fun _ hi => hi.1
  have htol : eps ≤ 2 * alpha :=
    heps.le.trans ((Geometry.Neck.neckModelTolerance_le alpha).trans (by linarith))
  filter_upwards [eventually_all.mpr hnecks, hsource] with i hi hsrc
  choose necks hmap using hi
  refine ⟨LocalCap.mapOfNeckFamily (cap.monoEps htol hsmall) (Psi i) hsrc
    necks (fun j => hmap j), rfl, rfl, rfl⟩

theorem LocalCap.eventually_transport_with_depth_of_windowed_models
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha : ℝ} {U : Set L.M} (cap : LocalCap L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha)
    (hfar : ∀ y ∈ cap.tube, 10000 < DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y) :
    ∀ᶠ i in atTop, ∃ cap' : LocalCap (S (phi i)) (D (phi i)) (2 * alpha) (x (phi i)) (t (phi i))
        ((Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' U),
      (∀ z ∈ cap'.tube,
        10000 / Real.sqrt ((S (phi i)).scalar (t (phi i)) (x (phi i))) ≤
          DifferentialGeometry.Geometry.Neck.metricDistance ((S (phi i)).metric (t (phi i))) (x (phi i)) z) ∧
      cap'.tube = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' cap.tube ∧
      cap'.core.carrier = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
        (W (phi i)).embedding) '' cap.core.carrier ∧
      cap'.tubeMap = cap.tubeMap.trans
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace ThreeSpace L.M := L.charted
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ L.M := L.smooth
  let _ : ∀ j, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 (M j) := fun j => inferInstance
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel 1 L.M := inferInstance
  have hcont : Continuous (fun y : L.M => DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (ENNReal.continuousAt_toReal
      (riemannianEDistOf_ne_top (L.S.metric 0) L.basepoint y)).comp
        (continuous_riemannianEDist (L.S.metric 0) L.basepoint).continuousAt
  let z : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : cap.tube.Nonempty := by
    refine ⟨cap.tubeMap (z, 0), ?_⟩
    rw [← cap.tube_eq]
    exact ⟨(z, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  obtain ⟨y0, hy0, hmin⟩ := cap.isCompact_tube.exists_isMinOn hne hcont.continuousOn
  let d := DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y0
  have hd : 10000 < d := hfar y0 hy0
  have hd0 : 0 < d := lt_trans (by norm_num : (0 : ℝ) < 10000) hd
  let eta := min (1 / 4 : ℝ) ((d - 10000) / (2 * d))
  have hden : 0 < 2 * d := mul_pos (by norm_num) hd0
  have heta : 0 < eta := lt_min (by norm_num) (div_pos (sub_pos.mpr hd) hden)
  have heta4 : eta ≤ 1 / 4 := min_le_left _ _
  have hsurvive : 10000 ≤ Real.sqrt (1 - eta) * d := by
    have hgap := (le_div_iff₀ hden).mp
      (min_le_right (1 / 4 : ℝ) ((d - 10000) / (2 * d)))
    have hroot : 1 - eta ≤ Real.sqrt (1 - eta) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith only [mul_nonneg heta.le (by linarith only [heta4] : 0 ≤ 1 - eta)]
    exact (show 10000 ≤ (1 - eta) * d by nlinarith only [hgap, hd]).trans
      (mul_le_mul_of_nonneg_right hroot hd0.le)
  let Psi := fun i => Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  let g := fun i => rescaledMetric (S (phi i)) (t (phi i))
    ((S (phi i)).scalar (t (phi i)) (x (phi i))) (W (phi i)).scalar_pos
  have hcompare (K : Set L.M) (hK : IsCompact K) : ∀ᶠ i in atTop,
      K ⊆ (Psi i).source ∧
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (g i) (Psi i) K (Icc (-1 : ℝ) 0) 0 eta) :=
    WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      hK zero_lt_one 0 heta
  have hc : RiemannianMetricComplete (L.S.metric 0) :=
    ⟨MetricComplete.complete (L.atTime 0) hcomplete⟩
  have hdist := DifferentialGeometry.Geometry.Metric.Convergence.eventually_metricDistance_bounds_on_compact_of_comparisons
    L.S.metric g Psi (show (0 : ℝ) ∈ Icc (-1 : ℝ) 0 by norm_num)
    heta.le (lt_of_le_of_lt heta4 (by norm_num : (1 / 4 : ℝ) < 1))
    hc hcompare (cap.isCompact_tube.insert L.basepoint)
  have hcaps := cap.eventually_transport_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps
  filter_upwards [hdist, hcaps] with i hdi hci
  obtain ⟨cap', htube, hcore, hmap⟩ := hci
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hdeep : ∀ z ∈ cap'.tube,
      10000 / Real.sqrt ((S (phi i)).scalar (t (phi i)) (Psi i L.basepoint)) ≤
        DifferentialGeometry.Geometry.Neck.metricDistance ((S (phi i)).metric (t (phi i))) (Psi i L.basepoint) z := by
    intro z hz
    rw [htube] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hlo := (hdi L.basepoint (mem_insert _ _) y (mem_insert_of_mem _ hy)).1
    have hlower : 10000 ≤ DifferentialGeometry.Geometry.Neck.metricDistance (g i 0) (Psi i L.basepoint) (Psi i y) :=
      hsurvive.trans ((mul_le_mul_of_nonneg_left (hmin hy) (Real.sqrt_nonneg _)).trans hlo)
    simp only [g, rescaledMetric, parabolicTime_zero, DifferentialGeometry.Geometry.Neck.metricDistance, edistOf_scale,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hlower
    rw [hbase] at hlower ⊢
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (W (phi i)).scalar_pos)).mpr (by
      simpa only [mul_comm, DifferentialGeometry.Geometry.Neck.metricDistance] using hlower)
  have hout : ∃ cap' : LocalCap (S (phi i)) (D (phi i)) (2 * alpha) (Psi i L.basepoint)
        (t (phi i)) (Psi i '' U),
      (∀ z ∈ cap'.tube,
        10000 / Real.sqrt ((S (phi i)).scalar (t (phi i)) (Psi i L.basepoint)) ≤
          DifferentialGeometry.Geometry.Neck.metricDistance ((S (phi i)).metric (t (phi i))) (Psi i L.basepoint) z) ∧
      cap'.tube = Psi i '' cap.tube ∧ cap'.core.carrier = Psi i '' cap.core.carrier ∧
      cap'.tubeMap = cap.tubeMap.trans (Psi i) :=
    ⟨cap', hdeep, htube, hcore, hmap⟩
  rwa [hbase] at hout

theorem LocalCap.eventually_canonicalAlternative_of_windowed_models
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C : ℝ} {U : Set L.M} (cap : LocalCap L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha)
    (hfar : ∀ y ∈ cap.tube, 20000 ≤ DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y) :
    ∀ᶠ i in atTop, Nonempty (CanonicalAlternative (S (phi i)) (D (phi i)) (2 * alpha) C
      (x (phi i)) (t (phi i))
      ((Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) '' U)) := by
  filter_upwards [cap.eventually_transport_with_depth_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps (by
      intro y hy
      exact lt_of_lt_of_le (by norm_num : (10000 : ℝ) < 20000) (hfar y hy))] with i hi
  obtain ⟨cap', hdeep, _⟩ := hi
  exact ⟨CanonicalAlternative.cap cap' hdeep⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end

end

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold _root_.Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Comparison.Distance
open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

variable {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace ThreeSpace (M i)]
  [∀ i, IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]

theorem CanonicalWitness.eventually_image_of_windowed_models_of_cap_with_strict_depth
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (cap : LocalCap L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 K.domain.carrier)
    (hcap : ∃ depth, K.alternative = CanonicalAlternative.cap cap depth)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha)
    (hfar : ∀ y ∈ cap.tube, 10000 < DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y) :
    ∀ᶠ i in atTop, ∃ K' : CanonicalWitness (S (phi i)) (D (phi i)) (2 * alpha) (max C1 2)
        (max (sourceCurvatureBound 3 C2)
          (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
        (x (phi i)) (t (phi i)),
      K'.domain.carrier =
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ''
          K.domain.carrier ∧
      ∃ cap' depth, K'.alternative = CanonicalAlternative.cap cap' depth ∧
        cap'.tube = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
          (W (phi i)).embedding) '' cap.tube ∧
        cap'.core.carrier = (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i)
          (W (phi i)).embedding) '' cap.core.carrier ∧
        cap'.tubeMap = cap.tubeMap.trans
          (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) := by
  let _ : TopologicalSpace L.M := L.topology
  let _ : ChartedSpace ThreeSpace L.M := L.charted
  let _ : IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ L.M := L.smooth
  let _ : T2Space L.M := L.t2
  let _ : SigmaCompactSpace L.M := L.sigmaCompact
  let C := max (sourceCurvatureBound 3 C2)
    (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2)))
  have hC4 : 4 * C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCcurv : sourceCurvatureBound 3 C2 ≤ C := le_max_left _ _
  have hCgrad : 2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2) ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCtime : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2) ≤ C := by
    linarith [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant_pos (18 * sourceCurvatureBound 3 C2)]
  have hC2 : 0 < C2 := zero_lt_one.trans_le K.one_le_comparison_constant
  have hCinv2 : C⁻¹ ≤ (2 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 2 * C2)
      (by linarith : 2 * C2 ≤ C)
  have hCinv4 : C⁻¹ ≤ (4 * C2)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < 4 * C2) hC4
  have hv : K.alternative.requiresVolume := by
    obtain ⟨depth, hcap⟩ := hcap
    rw [hcap]
    trivial
  let Psi (i : ℕ) : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.M (M (phi i)) ∞ :=
    Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding
  have hsource : ∀ᶠ i in atTop, K.domain.carrier ⊆ (Psi i).source := by
    have hh := WindowedModelWitness.eventually_composed_comparison hS W hdelta
      (fun i s hs => ((W i).normalized_window (hreg i)).2 hs) L hcomplete hphi F hcmp
      K.domain.compact zero_lt_one 0 zero_lt_one
    exact hh.mono fun _ hi => hi.1
  have hballs := K.eventually_image_ball_sandwich_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hscalars := K.eventually_scalar_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hcurvature := K.eventually_curvature_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hvolume := K.eventually_volume_lower_bound_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar hv
  have hderivatives := K.eventually_scalar_derivative_bounds_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp hscalar
  have hcaps := cap.eventually_transport_with_depth_of_windowed_models hS W hdelta hreg
    L hcomplete hphi F hcmp ha hsmall heps hfar
  filter_upwards [hsource, hballs, hscalars, hcurvature, hvolume, hderivatives, hcaps]
    with i hsrc hball hscal hrm hvol hderiv hcap'
  obtain ⟨r, hrlo, hrhi, hrin, hrout⟩ := hball
  obtain ⟨cap', hdepth, htube, hcore, hmap⟩ := hcap'
  let U := K.domain.map (Psi i) hsrc
  have hbase : Psi i L.basepoint = x (phi i) := by
    change (W (phi i)).embedding (F.map i L.basepoint) = x (phi i)
    have hb : F.map i L.basepoint = (W (phi i)).model.basepoint := F.basepoint_map i
    rw [hb, (W (phi i)).base_map]
  have hcenter : x (phi i) ∈ interior U.carrier := by
    change x (phi i) ∈ interior (Psi i '' K.domain.carrier)
    rw [← K.domain.image_interior (Psi i) hsrc]
    exact ⟨L.basepoint, K.center_inside, hbase⟩
  let K' : CanonicalWitness (S (phi i)) (D (phi i)) (2 * alpha) (max C1 2) C (x (phi i)) (t (phi i)) := {
    Q_pos := (W (phi i)).scalar_pos
    time_mem := (W (phi i)).time_mem
    eps_pos := by positivity
    eps_lt_one := by linarith
    domain := U
    center_inside := hcenter
    radius := r
    radius_lower := hrlo
    radius_upper := hrhi
    ball_inside := hrin
    inside_ball := hrout
    scalar_bounds := by
      rintro y ⟨z, hz, rfl⟩
      have hb := hscal z hz
      exact ⟨(mul_le_mul_of_nonneg_right hCinv2 (W (phi i)).scalar_pos.le).trans hb.1,
        hb.2.trans (mul_le_mul_of_nonneg_right (by linarith : 2 * C2 ≤ C) (W (phi i)).scalar_pos.le)⟩
    rm_bound := by
      rintro y ⟨z, hz, rfl⟩
      exact (hrm z hz).trans (mul_le_mul_of_nonneg_right hCcurv (W (phi i)).scalar_pos.le)
    alternative := CanonicalAlternative.cap cap' hdepth
    volume := by
      intro _
      exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hCinv4
        (mul_nonneg (W (phi i)).scalar_pos.le (Real.sqrt_nonneg _)))).trans hvol
    gradient := by
      intro v
      exact (hderiv.1 v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCgrad (W (phi i)).scalar_pos.le)
          (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    time_derivative := (hderiv.2).trans (mul_le_mul_of_nonneg_right hCtime (sq_nonneg _)) }
  exact ⟨K', rfl, cap', hdepth, rfl, htube, hcore, hmap⟩

theorem CanonicalWitness.eventually_image_of_windowed_models_of_cap
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} {S : ∀ i, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M i)}
    (hS : ∀ i, IsSolutionOn (S i) (D i)) {delta : ℕ → ℝ} {kappa : ℝ}
    {x : ∀ i, M i} {t : ℕ → ℝ}
    (W : ∀ i, WindowedModelWitness (delta i) kappa (S i) (D i) (x i) (t i))
    (hdelta : Tendsto delta atTop (𝓝 0))
    (hreg : ∀ i, Ioo (t i - (delta i * (S i).scalar (t i) (x i))⁻¹) (t i) ⊆ (D i).regular)
    (L : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    [PreconnectedSpace L.M] (hcomplete : MetricComplete (L.atTime 0))
    {phi : ℕ → ℕ} (hphi : Tendsto phi atTop atTop)
    (F : Convergence.PointedRiemannianConvergenceMaps ⟨fun i => (W i).model.atTime 0⟩
      (L.atTime 0) phi)
    (hcmp : ∀ K : Set L.M, IsCompact K → ∀ A : ℝ, 0 < A → ∀ order : ℕ,
      ∀ eta : ℝ, 0 < eta → ∀ᶠ i in atTop,
        Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn L.S.metric (W (phi i)).model.S.metric
          (F.map i) K (Icc (-A) 0) order eta))
    {eps alpha C1 C2 : ℝ} (K : CanonicalWitness L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps C1 C2 L.basepoint 0)
    (hscalar : L.S.scalar 0 L.basepoint = 1)
    (cap : LocalCap L.S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps L.basepoint 0 K.domain.carrier)
    (hcap : ∃ depth, K.alternative = CanonicalAlternative.cap cap depth)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance (Geometry.Neck.neckModelTolerance alpha / 4)) :
    ∀ᶠ i in atTop, ∃ K' : CanonicalWitness (S (phi i)) (D (phi i)) (2 * alpha) (max C1 2)
        (max (sourceCurvatureBound 3 C2)
          (max (4 * C2) (2 * DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.windowedGoodPointConstant (18 * sourceCurvatureBound 3 C2))))
        (x (phi i)) (t (phi i)),
      K'.domain.carrier =
        (Geometry.Metric.partialDiffeomorphTransMixed (F.partialDiffeomorph i) (W (phi i)).embedding) ''
          K.domain.carrier ∧
      ∃ cap' depth, K'.alternative = CanonicalAlternative.cap cap' depth := by
  let beta := Geometry.Neck.neckModelTolerance alpha / 4
  have hb : 0 < beta := div_pos (Geometry.Neck.neckModelTolerance_pos ha) (by norm_num)
  have hbsmall : 2 * beta < 1 / 11 := by
    have hba := Geometry.Neck.neckModelTolerance_le alpha
    dsimp only [beta]
    linarith
  obtain ⟨K₀, hdomain, _hradius, cap₀, depth₀, hcap₀, hstrict⟩ :=
    K.exists_cap_with_strict_depth L.isSolution cap hcap hb hbsmall heps
  have htol : 2 * beta < Geometry.Neck.neckModelTolerance alpha := by
    dsimp only [beta]
    linarith [Geometry.Neck.neckModelTolerance_pos ha]
  have hfar : ∀ y ∈ cap₀.tube, 10000 < DifferentialGeometry.Geometry.Neck.metricDistance (L.S.metric 0) L.basepoint y := by
    intro y hy
    simpa only [hscalar, Real.sqrt_one, div_one] using hstrict y hy
  have hh := K₀.eventually_image_of_windowed_models_of_cap_with_strict_depth hS W hdelta hreg L hcomplete
    hphi F hcmp hscalar cap₀ ⟨depth₀, hcap₀⟩ ha hsmall htol hfar
  filter_upwards [hh] with i hi
  obtain ⟨K', himage, cap', depth, halt, _⟩ := hi
  exact ⟨K', by simpa only [hdomain] using himage, cap', depth, halt⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
