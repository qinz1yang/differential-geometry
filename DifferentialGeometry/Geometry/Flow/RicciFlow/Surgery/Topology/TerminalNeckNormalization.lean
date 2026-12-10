module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialNeckLocalTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckSourceBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCanonicalCapture
public import DifferentialGeometry.Geometry.Neck.SpatialNormalization
public import DifferentialGeometry.Geometry.Neck.SpatialCylindricalChart
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.NormalizedPullback
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingDatum

@[expose] public section
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Manifold

noncomputable section

open Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.RicciFlow.Surgery.Topology

section Scalar

open DifferentialGeometry.Geometry.Curvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}
  {eps δ t : ℝ} {x : M}

theorem StrongNeck.scalar_upper_bound_neckBuffer (nk : StrongNeck S D eps x t)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (z : StaticCap.neckBuffer δ) :
    S.scalar t (nk.map z.val) ≤ (1 + 4323 * eps) * S.scalar t x := by
  obtain ⟨V, Φ, hmap, hbound⟩ := nk.exists_neckBuffer_pullback_bound hfit
  let C : Geometry.Neck.cylindricalChart DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (M := M) :=
    { domain := StaticCap.neckBuffer δ
      target := V
      chart := Φ
      scale := S.scalar t x
      scale_pos := nk.Q_pos }
  have hinv : (2 : ℝ) ≤ eps⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ nk.eps_pos).2
    linarith [nk.eps_small]
  have hceil : 2 ≤ Nat.ceil eps⁻¹ := by
    exact_mod_cast hinv.trans (Nat.le_ceil eps⁻¹)
  have hclose : C.metricCloseOn (S.metric t) eps Set.univ := by
    intro y _ j hj
    change metricDerivNorm j
      (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
        (scaleMetric (S.scalar t x) nk.Q_pos ((S.metric t).restrictOpen V)) Φ)
      _ _ y ≤ eps
    rw [Diffeomorph.pullbackMetricCross_scaleMetric,
      ← roundCylinderMetric_eq_geometry]
    exact hbound j (hj.trans hceil) y
  have hscalar := C.scalar_comparison_of_metricCloseOn (S.metric t) eps
    (by linarith [nk.eps_small]) hclose (Φ z : M)
    ⟨Φ z, ⟨z, Set.mem_univ _, rfl⟩, rfl⟩
  have hu := (abs_le.mp hscalar).2
  change metricScalarAt (S.metric t) (Φ z : M) / S.scalar t x - 1 ≤
    4323 * eps at hu
  rw [hmap] at hu
  apply (div_le_iff₀ nk.Q_pos).mp
  change metricScalarAt (S.metric t) (nk.map z.val) / S.scalar t x ≤ _
  linarith

end Scalar

universe u

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_terminal_neckBuffer_pullback_bound
    (G : P.IncomingSlab a s) {eps δ t : ℝ} {x : G.terminalRegularOpen}
    (nk : SpatialNeck (G.flow.metric t) eps x.val) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hregular : ∀ z : StaticCap.neckBuffer δ, nk.map z.val ∈ G.terminalRegularRegion) :
    ∃ (V : TopologicalSpace.Opens G.terminalRegularOpen)
      (Φ : StaticCap.neckBuffer δ ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ V),
      (∀ z : StaticCap.neckBuffer δ, (Φ z).val.val = nk.map z.val) ∧
      ∀ j ≤ ⌈eps⁻¹⌉₊, ∀ z : StaticCap.neckBuffer δ,
        metricDerivNorm j
          (DifferentialGeometry.scaleMetric (G.flow.scalar t x.val) nk.Q_pos
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
              (((G.flow.metric t).restrictOpen G.terminalRegularOpen).restrictOpen V) Φ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ)) z ≤ eps := by
  obtain ⟨W, Ψ, hmap, hbound⟩ := nk.exists_neckBuffer_pullback_bound hfit
  have hW : W ≤ G.terminalRegularOpen := by
    intro y hy
    obtain ⟨z, hz⟩ := Ψ.surjective ⟨y, hy⟩
    have hzy : (Ψ z : P.Carrier) = y := congrArg Subtype.val hz
    rw [← hzy, hmap]
    exact hregular z
  let V : TopologicalSpace.Opens G.terminalRegularOpen :=
    DerivativeNorm.Flat.nestedOpen (U := G.terminalRegularOpen) (V := W)
  let Φ : StaticCap.neckBuffer δ ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ V := Ψ.trans (DerivativeNorm.Flat.flatNestedDiffeo (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) hW)
  have hderiv (z : StaticCap.neckBuffer δ) : mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Φ z = mfderiv Geometry.Neck.CylinderModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel Ψ z := by
    have h₁ := DifferentialGeometry.mfderiv_subtypeVal_comp (I := Geometry.Neck.CylinderModel) (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Φ z
    have h₂ := DifferentialGeometry.mfderiv_subtypeVal_comp (I := Geometry.Neck.CylinderModel) (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
      (fun q => (Φ q).val) z
    have h₃ := DifferentialGeometry.mfderiv_subtypeVal_comp (I := Geometry.Neck.CylinderModel) (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) Ψ z
    rw [← h₁, ← h₂]
    exact h₃
  have hmetric : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (((G.flow.metric t).restrictOpen G.terminalRegularOpen).restrictOpen V) Φ =
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross ((G.flow.metric t).restrictOpen W) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro z v w
    simp only [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.restrictOpen_inner, hderiv]
    rfl
  refine ⟨V, Φ, hmap, ?_⟩
  rw [hmetric]
  exact hbound

theorem StrongNeck.exists_terminal_neckBuffer_pullback_bound
    (G : P.IncomingSlab a s) {eps δ t : ℝ} {x : G.terminalRegularOpen}
    (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.val t) (hfit : δ⁻¹ + 1 ≤ eps⁻¹)
    (hregular : ∀ z : StaticCap.neckBuffer δ, nk.map z.val ∈ G.terminalRegularRegion) :
    ∃ (V : TopologicalSpace.Opens G.terminalRegularOpen)
      (Φ : StaticCap.neckBuffer δ ≃ₘ⟮Geometry.Neck.CylinderModel, DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel⟯ V),
      (∀ z : StaticCap.neckBuffer δ, (Φ z).val.val = nk.map z.val) ∧
      ∀ j ≤ ⌈eps⁻¹⌉₊, ∀ z : StaticCap.neckBuffer δ,
        metricDerivNorm j
          (scaleMetric (G.flow.scalar t x.val) nk.Q_pos
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
              (((G.flow.metric t).restrictOpen G.terminalRegularOpen).restrictOpen V) Φ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ))
          (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ)) z ≤ eps := by
  exact DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_terminal_neckBuffer_pullback_bound G nk.toSpatialNeck hfit hregular

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem TerminalLimitMetric.eventually_moving_scalar_normalized_pullback_difference
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝[<] s))
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    {Q Q' : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) (hQ' : ∀ n, 0 < Q' n)
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop, qmin ≤ Q n ∧ Q n ≤ qmax)
    (hscale : Tendsto (fun n => Q' n - Q n) atTop (𝓝 0))
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (V : ℕ → TopologicalSpace.Opens G.terminalRegularOpen)
    (Φ : ∀ n, X ≃ₘ⟮I, Background.ThreeModel⟯ V n)
    (T : Set X) (hT : IsCompact T) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T,
      (Φ n x).1 ∈ K)
    (gRef : SmoothRiemannianMetric I X) (p : ℕ) :
    let gSource := fun n => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (((G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen).restrictOpen (V n))
      (Φ n)
    (∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j ≤ p,
      metricDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n))
        gRef gRef x ≤ 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      metricDerivNormSupOn T p
        (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Q' n) (hQ' n)
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))) gRef < ε := by
  intro gSource hclose ε hε
  let : SecondCountableTopology G.terminalRegularOpen :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  let : SigmaCompactSpace X := (Φ 0).toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  let : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by decide)
  let : IsManifold I 2 X := IsManifold.of_le (n := ∞) (by decide)
  let gSeq : ℕ → SmoothRiemannianMetric Background.ThreeModel G.terminalRegularOpen :=
    fun n => (G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  have hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j ≤ p, ∀ y ∈ K',
      metricDerivNorm j (gSeq n) L.metric L.metric y < δ := by
    intro δ hδ
    have hpoint (j : Fin (p + 1)) : ∀ᶠ n in atTop, ∀ y ∈ K',
        metricDerivNorm j.val (gSeq n) L.metric L.metric y < δ := by
      obtain ⟨d, hd, hb⟩ := L.converges K' hK' j.val δ hδ
      filter_upwards [hτ.eventually (Ioo_mem_nhdsLT hd.2)] with n hn
      intro y hy
      exact hb (τ n) hn y hy
    filter_upwards [eventually_all.mpr hpoint] with n hn
    intro j hj y hy
    exact hn ⟨j, Nat.lt_succ_of_le hj⟩ y hy
  have himage' : ∀ᶠ n in atTop, ∀ x ∈ T, (Φ n x).1 ∈ interior K' := by
    filter_upwards [himage] with n hn x hx
    exact hKK' (hn x hx)
  exact eventually_metricDerivNormSupOn_scale_pullback_lt
    (I := I) p gSeq L.metric hconv V Φ T hT U hU hTU himage'
    gSource (fun n => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))
    (fun n => rfl) (fun n => rfl) gRef hQ hQ' hqmin hrange hscale hclose ε hε

theorem TerminalLimitMetric.eventually_scalar_normalized_pullback_difference
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝[<] s))
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    {Q : ℕ → ℝ} (hQ : ∀ n, 0 < Q n) {Qlim : ℝ}
    (hQlim : 0 < Qlim) (hscale : Tendsto Q atTop (𝓝 Qlim))
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (V : ℕ → TopologicalSpace.Opens G.terminalRegularOpen)
    (Φ : ∀ n, X ≃ₘ⟮I, Background.ThreeModel⟯ V n)
    (T : Set X) (hT : IsCompact T) (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n))
    (hTU : ∀ n, T ⊆ U n)
    (himage : ∀ᶠ n in atTop, ∀ x ∈ T,
      (Φ n x).1 ∈ K)
    (gRef : SmoothRiemannianMetric I X) (p : ℕ) :
    let gSource := fun n => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (((G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen).restrictOpen (V n))
      (Φ n)
    (∀ᶠ n in atTop, ∀ x ∈ U n, ∀ j ≤ p,
      metricDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n))
        gRef gRef x ≤ 1 / 4) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      metricDerivNormSupOn T p
        (scaleMetric (Q n) (hQ n) (gSource n))
        (scaleMetric (Qlim) hQlim
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))) gRef < ε := by
  have hrange : ∀ᶠ n in atTop, Qlim / 2 ≤ Q n ∧ Q n ≤ Qlim + 1 := by
    filter_upwards [hscale.eventually (Ioo_mem_nhds
      (show Qlim / 2 < Qlim by linarith) (lt_add_one Qlim))] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  have hdifference : Tendsto (fun n => Qlim - Q n) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := Qlim)).sub hscale
  exact L.eventually_moving_scalar_normalized_pullback_difference hτ hK hQ
    (fun _ => hQlim) (half_pos hQlim) hrange hdifference V Φ T hT U hU hTU himage gRef p

private local instance neckSigmaCompact (δ : ℝ) : SigmaCompactSpace (StaticCap.neckBuffer δ) :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen StaticCap.NeckCylinderModel
      (StaticCap.neckBuffer δ).isOpen)

private theorem scalar_difference_tendsto_zero
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (x : ℕ → G.terminalRegularOpen) (hx : ∀ᶠ n in atTop, x n ∈ K) :
    Tendsto (fun n => metricScalarAt L.metric (x n) - G.flow.scalar (τ n) (x n).val)
      atTop (𝓝 0) := by
  apply _root_.Metric.tendsto_nhds.mpr
  intro eta heta
  filter_upwards [hx, hτ.eventually (L.eventually_scalar_close_on_compact hK heta)] with n hn hc
  rw [Real.dist_eq, sub_zero, abs_sub_comm]
  exact hc (x n) hn

private theorem center_mem_compact
    {τ : ℕ → ℝ} (x : ℕ → G.terminalRegularOpen)
    {eps δ : ℝ} (hδ : 0 < δ)
    (neck : ∀ n, SpatialNeck (G.flow.metric (τ n)) eps (x n).val)
    {K : Set G.terminalRegularOpen}
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ StaticCap.neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K) :
    ∀ᶠ n in atTop, x n ∈ K := by
  filter_upwards [hcapture] with n hn
  let z : StaticCap.neckBuffer δ := ⟨((neck n).center, 0), by
    have := inv_pos.mpr hδ
    constructor <;> linarith⟩
  have hz : z ∈ StaticCap.neckClosedTest δ := by
    change -δ⁻¹ ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ δ⁻¹
    constructor <;> linarith [inv_pos.mpr hδ]
  obtain ⟨y, hy, heq⟩ := hn z hz
  have he : y = x n := Subtype.ext (heq.trans (neck n).center_eq)
  exact he ▸ hy

theorem TerminalLimitMetric.eventually_normalizedNeck_of_moving_spatialNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : ℕ → G.terminalRegularOpen) (hx : ∀ n, 0 < metricScalarAt L.metric (x n))
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck (G.flow.metric (τ n)) eps (x n).1)
    (hregular : ∀ n, ∀ z : StaticCap.neckBuffer δ,
      (neck n).map z.1 ∈ G.terminalRegularRegion)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ StaticCap.neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K)
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop,
      qmin ≤ G.flow.scalar (τ n) (x n).val ∧ G.flow.scalar (τ n) (x n).val ≤ qmax) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center = x n ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  classical
  have hcharts := fun n => DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_terminal_neckBuffer_pullback_bound
    G (neck n) hfit (hregular n)
  choose V Φ hmap hsource using hcharts
  let gC := DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (StaticCap.neckBuffer δ)
  let gSource := fun n => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
    (((G.flow.metric (τ n)).restrictOpen G.terminalRegularOpen).restrictOpen (V n))
    (Φ n)
  let Q := fun n => G.flow.scalar (τ n) (x n).1
  have hQ : ∀ n, 0 < Q n := fun n => (neck n).Q_pos
  let Qterm := fun n => metricScalarAt L.metric (x n)
  have hxK : ∀ᶠ n in atTop, x n ∈ K := center_mem_compact x hδ neck hcapture
  have hscale : Tendsto (fun n => Qterm n - Q n) atTop (𝓝 0) :=
    scalar_difference_tendsto_zero L hτ hK x hxK
  have himage : ∀ᶠ n in atTop, ∀ z ∈ StaticCap.neckClosedTest δ, (Φ n z).1 ∈ K := by
    filter_upwards [hcapture] with n hn
    intro z hz
    obtain ⟨y, hy, heq⟩ := hn z hz
    have hyΦ : (Φ n z).1 = y := Subtype.ext ((hmap n z).trans heq.symm)
    exact hyΦ.symm ▸ hy
  have heps : eps ≤ 1 / 4 := (neck 0).eps_small.le.trans (by norm_num)
  have hclose : ∀ᶠ n in atTop, ∀ z ∈ (univ : Set (StaticCap.neckBuffer δ)), ∀ j ≤ k,
      metricDerivNorm j (scaleMetric (Q n) (hQ n) (gSource n)) gC gC z ≤ 1 / 4 :=
    Eventually.of_forall fun n z _ j hj => (hsource n j (hj.trans hk) z).trans heps
  have hnorm := L.eventually_moving_scalar_normalized_pullback_difference
    hτ hK hQ hx hqmin hrange hscale
    V Φ (StaticCap.neckClosedTest δ) (isCompact_neckClosedTest δ) (fun _ => univ)
    (fun _ => isOpen_univ) (fun _ => subset_univ _) himage gC k hclose
    ((δ - eps) / 2) (half_pos (sub_pos.mpr hepsδ))
  filter_upwards [hnorm] with n hn
  let gN := scaleMetric (Qterm n) (hx n)
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (L.metric.restrictOpen (V n)) (Φ n))
  have hterminal : metricDerivNormSupOn (StaticCap.neckClosedTest δ) k gN gC gC < δ := by
    apply lt_of_le_of_lt (Convergence.Time.metricDerivNormSupOn_le_of_forall (StaticCap.neckClosedTest δ) k
      gN gC gC (eps + (δ - eps) / 2)
      (add_nonneg (neck n).eps_pos.le (half_pos (sub_pos.mpr hepsδ)).le) ?_)
      (by linarith only [hepsδ])
    intro j hj z hz
    have ha := (Convergence.CovariantDerivative.derivNorm_le_sup (isCompact_neckClosedTest δ) hj
      (scaleMetric (Q n) (hQ n) (gSource n)) gN gC hz).trans hn.le
    have hb := hsource n j (hj.trans hk) z
    have ht := Convergence.CovariantDerivative.metricDerivNorm_triangle j gN
      (scaleMetric (Q n) (hQ n) (gSource n)) gC gC z
    rw [Convergence.CovariantDerivative.metricDerivNorm_symm j gN (scaleMetric (Q n) (hQ n) (gSource n)) gC z] at ht
    exact ht.trans ((add_le_add ha hb).trans_eq (add_comm _ _))
  let chart : C(StaticCap.neckBuffer δ, G.terminalRegularOpen) :=
    ⟨fun z => (Φ n z).1, continuous_subtype_val.comp (Φ n).continuous⟩
  have hchart : IsSmoothEmbedding StaticCap.NeckCylinderModel Background.ThreeModel ∞ chart := by
    apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv
      (contMDiff_subtype_val.comp (Φ n).contMDiff)
      (Subtype.val_injective.comp (Φ n).injective)
    · intro z
      change Function.Injective (mfderiv StaticCap.NeckCylinderModel Background.ThreeModel
        (fun q => (Φ n q).1) z)
      rw [DifferentialGeometry.mfderiv_subtypeVal_comp]
      exact ((Φ n).isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) z).injective
    · simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]
  have hmarked : chart ⟨((neck n).center, 0), by
      constructor <;> linarith only [inv_pos.mpr hδ]⟩ = x n := by
    apply Subtype.ext
    exact (hmap n _).trans (neck n).center_eq
  let N : StaticCap.NormalizedNeck L.metric δ k :=
    { delta_pos := hδ
      delta_lt_one := hδ1
      sphereMark := (neck n).center
      center := x n
      chart := chart
      chart_smooth := hchart
      marked := hmarked
      scale := Qterm n
      scale_pos := hx n
      scale_scalar := rfl
      normalizedMetric := gN
      normalized_inner := by
        intro z A B
        rw [scaleMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
          SmoothRiemannianMetric.restrictOpen_inner]
        change Qterm n * L.metric.inner (Φ n z).1
          (mfderiv StaticCap.NeckCylinderModel Background.ThreeModel (Φ n) z A)
          (mfderiv StaticCap.NeckCylinderModel Background.ThreeModel (Φ n) z B) = _
        change _ = Qterm n * L.metric.inner (Φ n z).1
          (mfderiv StaticCap.NeckCylinderModel Background.ThreeModel (fun q => (Φ n q).1) z A)
          (mfderiv StaticCap.NeckCylinderModel Background.ThreeModel (fun q => (Φ n q).1) z B)
        rw [DifferentialGeometry.mfderiv_subtypeVal_comp]
        rfl
      closeness := hterminal }
  exact ⟨N, rfl, rfl, hmap n⟩

theorem TerminalLimitMetric.eventually_normalizedNeck_of_moving_strongNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : ℕ → G.terminalRegularOpen) (hx : ∀ n, 0 < metricScalarAt L.metric (x n))
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, RicciFlow.Perelman.CanonicalNeighborhood.StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps (x n).1 (τ n))
    (hregular : ∀ n, ∀ z : StaticCap.neckBuffer δ,
      (neck n).map z.1 ∈ G.terminalRegularRegion)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ StaticCap.neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K)
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop,
      qmin ≤ G.flow.scalar (τ n) (x n).val ∧ G.flow.scalar (τ n) (x n).val ≤ qmax) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center = x n ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  exact L.eventually_normalizedNeck_of_moving_spatialNecks hτ x hx hδ hδ1 hepsδ hfit k hk
    (fun n => (neck n).toSpatialNeck) hregular hK hcapture hqmin hrange

theorem TerminalLimitMetric.eventually_normalizedNeck_of_spatialNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck (G.flow.metric (τ n)) eps x.1)
    (hregular : ∀ n, ∀ z : StaticCap.neckBuffer δ,
      (neck n).map z.1 ∈ G.terminalRegularRegion)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ StaticCap.neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  have hrange : ∀ᶠ n in atTop,
      metricScalarAt L.metric x / 2 ≤ G.flow.scalar (τ n) x.val ∧
        G.flow.scalar (τ n) x.val ≤ metricScalarAt L.metric x + 1 := by
    have hscale := (L.tendsto_metricScalarAt x).comp hτ
    filter_upwards [hscale.eventually (Ioo_mem_nhds
      (half_lt_self hx) (lt_add_one (metricScalarAt L.metric x)))] with n hn
    exact ⟨hn.1.le, hn.2.le⟩
  exact L.eventually_normalizedNeck_of_moving_spatialNecks hτ
    (fun _ => x) (fun _ => hx) hδ hδ1 hepsδ hfit k hk neck hregular hK hcapture
    (half_pos hx) hrange

theorem TerminalLimitMetric.eventually_normalizedNeck_of_strongNecks
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, RicciFlow.Perelman.CanonicalNeighborhood.StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 (τ n))
    (hregular : ∀ n, ∀ z : StaticCap.neckBuffer δ,
      (neck n).map z.1 ∈ G.terminalRegularRegion)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K)
    (hcapture : ∀ᶠ n in atTop, ∀ z ∈ StaticCap.neckClosedTest δ,
      (neck n).map z.1 ∈ Subtype.val '' K) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  exact L.eventually_normalizedNeck_of_spatialNecks hτ x hx hδ hδ1 hepsδ hfit k hk
    (fun n => (neck n).toSpatialNeck) hregular hK hcapture

private theorem TerminalLimitMetric.eventually_normalizedNeck_of_spatialNecks_of_scalar_control_of_pinching
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck
      (G.flow.metric (τ n)) eps x.1) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  classical
  let A := (1 + 4323 * eps) * (metricScalarAt L.metric x + 1)
  obtain ⟨Kold, hKold, hKregular, d, hd, hcapture⟩ :=
    G.exists_compact_subset_terminalRegularRegion_containing_scalar_sublevels
      hq hbound hPhi hpinch A
  let K : Set G.terminalRegularOpen := Subtype.val ⁻¹' Kold
  have himage : Subtype.val '' K = Kold := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hKregular hy⟩, hy, rfl⟩
  have hK : IsCompact K := by
    rw [_root_.Topology.IsEmbedding.isCompact_iff
      (_root_.Topology.IsEmbedding.subtypeVal (p := fun y => y ∈ G.terminalRegularOpen))]
    exact himage ▸ hKold
  have hcenter : ∀ᶠ n in atTop,
      G.flow.scalar (τ n) x.1 < metricScalarAt L.metric x + 1 :=
    ((L.tendsto_metricScalarAt x).comp hτ).eventually_lt_const (lt_add_one _)
  have hlate : ∀ᶠ n in atTop, ∀ z : StaticCap.neckBuffer δ, (neck n).map z.1 ∈ Kold := by
    filter_upwards [hcenter, hτ.eventually (Ioo_mem_nhdsLT hd.2)] with n hn ht
    intro z
    apply hcapture (τ n) ht
    have hz : z.val ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
      have hz' : -δ⁻¹ - 1 < z.val.2 ∧ z.val.2 < δ⁻¹ + 1 := z.property
      exact ⟨mem_univ _, by linarith [hz'.1], hz'.2.trans_le hfit⟩
    have hb := ((neck n).scalar_bounds_on_image_window ⟨z.val, hz, rfl⟩).2
    exact hb.trans (mul_le_mul_of_nonneg_left hn.le
      (by have := (neck n).eps_pos; positivity))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hlate
  have htail := L.eventually_normalizedNeck_of_spatialNecks
    (hτ.comp (tendsto_add_atTop_nat n₀)) x hx hδ hδ1 hepsδ hfit k hk
    (fun n => neck (n + n₀))
    (fun n z => hKregular (hn₀ (n + n₀) (by omega) z)) hK
    (Eventually.of_forall fun n z _ => by
      rw [himage]
      exact hn₀ (n + n₀) (by omega) z)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.mp htail
  apply eventually_atTop.mpr
  refine ⟨n₀ + n₁, fun n hn => ?_⟩
  have heq : n - n₀ + n₀ = n := Nat.sub_add_cancel (by omega)
  have hresult := hn₁ (n - n₀) (by omega)
  have hresult' : ∃ N : StaticCap.NormalizedNeck L.metric δ k, N.center = x ∧ N.sphereMark = (neck n).center ∧
      ∀ z, (N.chart z).1 = (neck n).map z.1 := by
    obtain ⟨N, hN, hm, hc⟩ := hresult
    refine ⟨N, hN, ?_, ?_⟩
    · exact hm.trans (congrArg (fun i => (neck i).center) heq)
    · intro z
      exact (hc z).trans (congrArg (fun i => (neck i).map z.1) heq)
  exact hresult'

theorem TerminalLimitMetric.eventually_normalizedNeck_of_spatialNecks_of_scalar_control
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck
      (G.flow.metric (τ n)) eps x.1) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    RicciFlow.Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  exact L.eventually_normalizedNeck_of_spatialNecks_of_scalar_control_of_pinching
    hτ hq hbound hPhi hpinch x hx hδ hδ1 hepsδ hfit k hk neck

theorem TerminalLimitMetric.eventually_normalizedNeck_of_strongNecks_of_scalar_control
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, RicciFlow.Perelman.CanonicalNeighborhood.StrongNeck
      G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 (τ n)) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  exact L.eventually_normalizedNeck_of_spatialNecks_of_scalar_control_of_pinching hτ hq hbound hPhi hpinch x hx hδ hδ1 hepsδ hfit k hk
    (fun n => (neck n).toSpatialNeck)

theorem TerminalLimitMetric.eventually_normalizedNeck_of_canonical_neighborhoods
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q epsCanonical C1 C2 : ℝ} (hq : 0 < q)
    (hcanonical : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      Nonempty (RicciFlow.Perelman.CanonicalNeighborhood.CanonicalWitness
        G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) epsCanonical C1 C2 y t))
    {Phi : ℝ → ℝ} (hPhi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction Phi)
    (hpinch : RicciFlow.Perelman.PhiAlmostNonnegative G.flow (Ico a s) Phi)
    (x : G.terminalRegularOpen) (hx : 0 < metricScalarAt L.metric x)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, RicciFlow.Perelman.CanonicalNeighborhood.StrongNeck
      G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps x.1 (τ n)) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center = x ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).1 = (neck n).map z.1 := by
  let C : ℝ≥0 := ⟨max C2 0, le_max_right _ _⟩
  have hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2 := by
    intro y t ht hy
    exact ((hcanonical y t ht hy).some.time_derivative).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact L.eventually_normalizedNeck_of_strongNecks_of_scalar_control hτ hq hbound
    hPhi hpinch x hx hδ hδ1 hepsδ hfit k hk neck

theorem TerminalLimitMetric.eventually_normalizedNeck_of_moving_spatialNecks_of_scalar_control
    (L : G.TerminalLimitMetric) {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝[<] s))
    {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ y : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    (x : ℕ → P.Carrier)
    {eps δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hepsδ : eps < δ)
    (hfit : δ⁻¹ + 1 ≤ eps⁻¹) (k : ℕ) (hk : k ≤ ⌈eps⁻¹⌉₊)
    (neck : ∀ n, SpatialNeck (G.flow.metric (τ n)) eps (x n))
    {qmin qmax : ℝ} (hqmin : 0 < qmin)
    (hrange : ∀ᶠ n in atTop,
      qmin ≤ G.flow.scalar (τ n) (x n) ∧ G.flow.scalar (τ n) (x n) ≤ qmax) :
    ∀ᶠ n in atTop, ∃ N : StaticCap.NormalizedNeck L.metric δ k,
      N.center.val = x n ∧ N.sphereMark = (neck n).center ∧
        ∀ z, (N.chart z).val = (neck n).map z.val := by
  classical
  obtain ⟨Phi,hPhi,hpinch⟩ :=
    RicciFlow.Perelman.exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  let A := (1 + 4323 * eps) * max qmax 0
  have heps : 0 < eps := (neck 0).eps_pos
  have hqmaxA : qmax ≤ A :=
    (le_max_left _ _).trans
      (le_mul_of_one_le_left (le_max_right _ _) (by linarith))
  obtain ⟨Kold,hKold,hKreg,d,hd,hcapture⟩ :=
    G.exists_compact_subset_terminalRegularRegion_containing_scalar_sublevels
      hq hbound hPhi hpinch A
  let K : Set G.terminalRegularOpen := Subtype.val ⁻¹' Kold
  have himage : Subtype.val '' K = Kold := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y,hKreg hy⟩,hy,rfl⟩
  have hK : IsCompact K := by
    rw [_root_.Topology.IsEmbedding.isCompact_iff
      (_root_.Topology.IsEmbedding.subtypeVal (p := fun y => y ∈ G.terminalRegularOpen))]
    exact himage ▸ hKold
  have hlate : ∀ᶠ n in atTop,
      x n ∈ Kold ∧ ∀ z : StaticCap.neckBuffer δ, (neck n).map z.val ∈ Kold := by
    filter_upwards [hrange,hτ.eventually (Ioo_mem_nhdsLT hd.2)] with n hn ht
    refine ⟨hcapture (τ n) ht (x n) (hn.2.trans hqmaxA),?_⟩
    intro z
    apply hcapture (τ n) ht
    have hz : z.val ∈ univ ×ˢ Ioo (-eps⁻¹) eps⁻¹ := by
      have hz' : -δ⁻¹ - 1 < z.val.2 ∧ z.val.2 < δ⁻¹ + 1 := z.property
      exact ⟨mem_univ _,by linarith [hz'.1],hz'.2.trans_le hfit⟩
    have hb := ((neck n).scalar_bounds_on_image_window ⟨z.val,hz,rfl⟩).2
    exact hb.trans (mul_le_mul_of_nonneg_left (hn.2.trans (le_max_left _ _)) (by positivity))
  have hclose := hτ.eventually (L.eventually_scalar_close_on_compact hK (half_pos hqmin))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hlate.and (hrange.and hclose))
  let x' : ℕ → G.terminalRegularOpen :=
    fun n => ⟨x (n+n₀),hKreg (hn₀ (n+n₀) (by omega)).1.1⟩
  have hxK (n : ℕ) : x' n ∈ K := (hn₀ (n+n₀) (by omega)).1.1
  have hxpos (n : ℕ) : 0 < metricScalarAt L.metric (x' n) := by
    have hlo := (hn₀ (n+n₀) (by omega)).2.1.1
    have hdiff := abs_lt.mp ((hn₀ (n+n₀) (by omega)).2.2 (x' n) (hxK n))
    change qmin ≤ metricScalarAt (G.flow.metric (τ (n+n₀))) (x' n).val at hlo
    linarith [hdiff.2]
  have hregular (n : ℕ) (z : StaticCap.neckBuffer δ) :
      (neck (n+n₀)).map z.val ∈ G.terminalRegularRegion :=
    hKreg ((hn₀ (n+n₀) (by omega)).1.2 z)
  have hout := L.eventually_normalizedNeck_of_moving_spatialNecks
    (hτ.comp (tendsto_add_atTop_nat n₀)) x' hxpos hδ hδ1 hepsδ hfit k hk
    (fun n => neck (n+n₀)) hregular hK
    (Eventually.of_forall fun n z _ => by
      rw [himage]
      exact (hn₀ (n+n₀) (by omega)).1.2 z) hqmin
    (Eventually.of_forall fun n => (hn₀ (n+n₀) (by omega)).2.1)
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp hout
  apply eventually_atTop.mpr
  refine ⟨n₀+n₁,?_⟩
  intro n hn
  have heq : n-n₀+n₀ = n := Nat.sub_add_cancel (by omega)
  obtain ⟨N,hcenter,hmark,hmap⟩ := hn₁ (n-n₀) (by omega)
  refine ⟨N,?_,?_,?_⟩
  · exact (congrArg Subtype.val hcenter).trans (congrArg x heq)
  · exact hmark.trans (congrArg (fun i => (neck i).center) heq)
  · intro z
    exact (hmap z).trans (congrArg (fun i => (neck i).map z.val) heq)

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
