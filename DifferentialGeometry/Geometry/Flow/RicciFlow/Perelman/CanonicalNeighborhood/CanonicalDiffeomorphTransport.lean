module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalCapTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CanonicalToleranceMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CompactTimeComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.NeckLimitTransport
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.PullbackParameter
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.RadialCurvature

public section

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

open DifferentialGeometry.Geometry.Metric.Convergence in
theorem eventually_metricComparisonOn_of_diffeomorph_tendsto
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hS : IsSolutionOn S D)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hcarrier : D.carrier = Icc a b) (hregular : Ioo a b ⊆ D.regular)
    (Y : P → M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hY : ContMDiff (𝓘(ℝ, P).prod DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun p : P × M => Y p.1 p.2))
    {p₀ : P} (hY₀ : Y p₀ = _root_.Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ∞)
    (τ : ℕ → P) (hτ : Tendsto τ atTop (𝓝 p₀))
    {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hJsub : J ⊆ Icc c b)
    {K : Set M} (hK : IsCompact K) (order : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∀ᶠ n in atTop, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn S.metric S.metric
      (Y (τ n)) K J order epsilon) := by
  let U : TopologicalSpace.Opens M := ⊤
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  let T (n : ℕ) := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen (S.pullback (Y (τ n))) U
  have hT (n : ℕ) : IsSolutionOn (T n) _ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen _ (IsSolutionOn.pullback S hS (Y (τ n))) U
  let R := S.metric c
  have hclosed := solution_metricCLMSection_contMDiffOn_closed
    S hS hac hcb (by rw [hcarrier]) hregular
  have hconv : ∀ L : Set U, IsCompact L → ∀ r : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn L r ((T n).metric t)
          ((S.metric t).restrictOpen U) (R.restrictOpen U) < ε := by
    intro L hL r ε hε
    have hu := metricDerivNormSupOn_pullback_tendstoUniformlyOn
      S.metric isCompact_Icc hclosed Y hY hY₀ R (hL.image continuous_subtype_val) r
    have hh := (Metric.tendstoUniformlyOn_iff.mp hu) ε hε
    have hn := hτ.eventually hh
    apply eventually_atTop.mp
    filter_upwards [hn] with n hn
    intro t ht
    change metricDerivNormSupOn L r
      ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) (Y (τ n))).restrictOpen U)
      ((S.metric t).restrictOpen U) (R.restrictOpen U) < ε
    rw [DerivativeNorm.Restriction.metricDerivNormSupOn_restrictOpen]
    have hb := hn t ht
    simp only [Real.dist_eq, zero_sub, abs_neg] at hb
    exact (le_abs_self _).trans_lt hb
  apply eventually_metricComparisonOn_of_local_flow_convergence U T hT S hS hac hcb
    hcarrier hregular (R.restrictOpen U) hconv (fun _ => S.metric)
    (fun n => Y (τ n)) _ hJ hJsub hK (subset_univ K) order hepsilon
  intro n t x v w
  change ((DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (S.metric t) (Y (τ n))).restrictOpen U).inner
    x v w = _
  rw [SmoothRiemannianMetric.restrictOpen_inner]
  exact DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner (S.metric t) (Y (τ n)) (x : M) v w

theorem StrongNeck.eventually_transport_of_diffeomorph_tendsto
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {eps alpha : ℝ} {x : M} (nk : StrongNeck S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps x 0)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha)
    (Y : P → M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hY : ContMDiff (𝓘(ℝ, P).prod DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun p : P × M => Y p.1 p.2))
    {p₀ : P} (hY₀ : Y p₀ = _root_.Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ∞)
    (τ : ℕ → P) (hτ : Tendsto τ atTop (𝓝 p₀)) :
    ∀ᶠ n in atTop, ∃ nk' : StrongNeck S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (2 * alpha) (Y (τ n) x) 0,
      nk'.map = Geometry.Metric.partialDiffeomorphTransMixed nk.map (Y (τ n)).toPartialDiffeomorph := by
  let B : Set Geometry.Neck.Cylinder := univ ×ˢ Icc (-alpha⁻¹) alpha⁻¹
  have hB : IsCompact B := isCompact_univ.prod isCompact_Icc
  have hrad : alpha⁻¹ < eps⁻¹ :=
    inv_strictAnti₀ nk.eps_pos (heps.trans_le (Geometry.Neck.neckModelTolerance_le alpha))
  have hBsource : B ⊆ nk.map.source := by
    intro y hy
    exact nk.domain ⟨hy.1, (neg_lt_neg hrad).trans_le hy.2.1,
      hy.2.2.trans_lt hrad⟩
  let K := nk.map '' B
  have hK : IsCompact K := hB.image_of_continuousOn
    (nk.map.contMDiffOn_toFun.continuousOn.mono hBsource)
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace ThreeSpace M
  let _ : RegularSpace M := inferInstance
  obtain ⟨U, hUopen, hKU, _hUuniv, hUcompact⟩ :=
    exists_open_between_and_isCompact_closure hK isOpen_univ (subset_univ K)
  let U' : TopologicalSpace.Opens M := ⟨U, hUopen⟩
  let nk0 := nk.mono heps.le
    ((Geometry.Neck.neckModelTolerance_le alpha).trans_lt
      (by linarith only [ha, hsmall] : alpha < 1 / 11))
  have houter : ∀ y ∈ univ ×ˢ Ioo (-alpha⁻¹) alpha⁻¹, nk0.map y ∈ K := by
    intro y hy
    exact ⟨y, ⟨hy.1, hy.2.1.le, hy.2.2.le⟩, rfl⟩
  apply nk0.eventually_transport_of_comparisons hS ha hsmall U' hUcompact hK hKU houter
    (fun _ => S) (fun _ => hS) (fun n => (Y (τ n)).toPartialDiffeomorph)
  · exact Eventually.of_forall (fun _ => subset_univ _)
  · intro A _hA
    exact Eventually.of_forall (fun _ => ⟨fun _ ht => ht.2, fun _ ht => ht.2⟩)
  · intro A hA order delta hdelta
    let D := Analysis.TimeInterval.RealTimeInterval.closed (-A - 1) 0 (by linarith only [hA])
    have hwin : IsSolutionOn S D :=
      isSolutionOn_timeRestrict hS (fun _ ht => ht.2) (fun _ ht => ht.2)
    have hc := eventually_metricComparisonOn_of_diffeomorph_tendsto
      S hwin (a := -A - 1) (c := -A) (b := 0)
      (by linarith only []) (neg_neg_of_pos hA) rfl (Subset.rfl) Y hY hY₀ τ hτ
      (uniqueDiffOn_Icc (neg_neg_of_pos hA)) (Subset.rfl) hUcompact order hdelta
    filter_upwards [hc] with n hn
    obtain ⟨C⟩ := hn
    exact ⟨C.mono subset_closure le_rfl le_rfl⟩

theorem LocalCap.eventually_transport_of_diffeomorph_tendsto
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} (hS : IsSolutionOn S DifferentialGeometry.Geometry.Neck.ancientTimeInterval)
    {eps alpha : ℝ} {x : M} {U : Set M} (cap : LocalCap S DifferentialGeometry.Geometry.Neck.ancientTimeInterval eps x 0 U)
    (ha : 0 < alpha) (hsmall : 2 * alpha < 1 / 11)
    (heps : eps < Geometry.Neck.neckModelTolerance alpha)
    (Y : P → M ≃ₘ⟮DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ M)
    (hY : ContMDiff (𝓘(ℝ, P).prod DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun p : P × M => Y p.1 p.2))
    {p₀ : P} (hY₀ : Y p₀ = _root_.Diffeomorph.refl DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M ∞)
    (τ : ℕ → P) (hτ : Tendsto τ atTop (𝓝 p₀)) :
    ∀ᶠ n in atTop, ∃ cap' : LocalCap S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (2 * alpha) (Y (τ n) x) 0 (Y (τ n) '' U),
      cap'.tube = Y (τ n) '' cap.tube ∧
      cap'.core.carrier = Y (τ n) '' cap.core.carrier ∧
      cap'.tubeMap = cap.tubeMap.trans (Y (τ n)).toPartialDiffeomorph := by
  classical
  have hnecks : ∀ j : Fin cap.chain.count, ∀ᶠ n in atTop,
      ∃ nk : StrongNeck S DifferentialGeometry.Geometry.Neck.ancientTimeInterval (2 * alpha) (Y (τ n) (cap.chain.centers j)) 0,
        nk.map = Geometry.Metric.partialDiffeomorphTransMixed (cap.chain.necks j).map
          (Y (τ n)).toPartialDiffeomorph := by
    intro j
    exact StrongNeck.eventually_transport_of_diffeomorph_tendsto hS
      (cap.chain.necks j) ha hsmall heps Y hY hY₀ τ hτ
  have htol : eps ≤ 2 * alpha :=
    heps.le.trans ((Geometry.Neck.neckModelTolerance_le alpha).trans (by linarith))
  filter_upwards [eventually_all.mpr hnecks] with n hn
  choose necks hmap using hn
  exact ⟨LocalCap.mapOfNeckFamily (cap.monoEps htol hsmall)
    (Y (τ n)).toPartialDiffeomorph (subset_univ U) necks (fun j => hmap j), rfl, rfl, rfl⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
