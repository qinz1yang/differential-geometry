module

public import DifferentialGeometry.Analysis.Calculus.LeftBadLocalization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Geometry.Comparison.MetricConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventTimeAndHorizonSequenceExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventTransition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryNoncollapsePrefix.Basic

public section
section ClosedSlabLocalizationSource

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Convergence
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage.ClosedSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {u σ : ℝ}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.closedSlab_eventually_comparison (S : P.ClosedSlab u σ) (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝[<] σ, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (fun _ => S.flow.metric t)
      (fun _ => S.flow.metric σ) (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl
        (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier) univ {0} k δ) := by
  classical
  have : IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel 1 P.Carrier := IsManifold.of_le (n := ∞) (by decide)
  have hmain : ∀ᶠ t in 𝓝[<] σ, Nonempty (DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.MapMetricApproximationOn (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      univ (min δ (1 / 2)) k (id : P.Carrier → P.Carrier)
      (S.flow.metric t) (S.flow.metric σ)) := by
    exact DifferentialGeometry.Geometry.Comparison.eventually_mapMetricApproximationOn_of_tendsto_metricDerivNorm
      (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (l := 𝓝[<] σ)
      (g := fun t => S.flow.metric t) (ginf := S.flow.metric σ)
      (k := k) (δ := δ) hδ (by
        intro j hj
        refine _root_.Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
        obtain ⟨d, hd, hb⟩ := S.smoothUpTo.terminal_convergence P S.lt isCompact_univ j hε
        filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht x
        have hnn : 0 ≤ metricDerivNorm j (S.flow.metric t) (S.flow.metric σ)
            (S.flow.metric σ) x := by
          rw [metricDerivNorm]
          positivity
        simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn] using
          hb t ht x (mem_univ x))
  filter_upwards [hmain] with t ht
  obtain ⟨D⟩ := ht
  exact ⟨(DifferentialGeometry.Geometry.Neck.MetricComparisonOn.ofMapMetricApproximation D {0}).mono
    subset_rfl le_rfl (min_le_left _ _)⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.mem_terminalRegularOpen (S : P.ClosedSlab u σ) (y : P.Carrier) :
    y ∈ (S.restrictIncoming le_rfl S.lt le_rfl).terminalRegularOpen := by
  change y ∈ (S.restrictIncoming le_rfl S.lt le_rfl).terminalRegularRegion
  rw [S.terminalRegularRegion_eq_univ P]
  trivial

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.tendsto_scalar (S : P.ClosedSlab u σ) (y : P.Carrier) :
    Tendsto (fun t => metricScalarAt (S.flow.metric t) y) (𝓝[<] σ)
      (𝓝 (metricScalarAt (S.flow.metric σ) y)) := by
  have h := (S.endpointTerminalLimitMetric P).tendsto_metricScalarAt
    ⟨y, S.mem_terminalRegularOpen y⟩
  have he : metricScalarAt (S.endpointTerminalLimitMetric P).metric
      ⟨y, S.mem_terminalRegularOpen y⟩ = metricScalarAt (S.flow.metric σ) y :=
    RicciRestriction.metricScalarAt_restrictOpen _ _ _
  rw [he] at h
  exact h

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.gradient_bound_of_eventually (S : P.ClosedSlab u σ) (y : P.Carrier) {C2 C2' : ℝ}
    (hC : C2 ≤ C2') (hQ : 0 ≤ metricScalarAt (S.flow.metric σ) y)
    (hev : ∀ u' : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y, ∀ᶠ t in 𝓝[<] σ,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt (S.flow.metric t)) y u')| ≤
        C2 * metricScalarAt (S.flow.metric t) y *
          Real.sqrt (metricScalarAt (S.flow.metric t) y) *
          Real.sqrt ((S.flow.metric t).inner y u' u'))
    (w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
    |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt (S.flow.metric σ)) y w)| ≤
      C2' * metricScalarAt (S.flow.metric σ) y *
        Real.sqrt (metricScalarAt (S.flow.metric σ) y) *
        Real.sqrt ((S.flow.metric σ).inner y w w) := by
  set G := S.restrictIncoming le_rfl S.lt le_rfl
  set y' : G.terminalRegularOpen := ⟨y, S.mem_terminalRegularOpen y⟩
  have h1 := (S.endpointTerminalLimitMetric P).tendsto_scalar_differential y' w
  have h1' : Tendsto (fun t => (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ)
      (metricScalarAt (S.flow.metric t)) y w)) (𝓝[<] σ)
      (𝓝 (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt (S.flow.metric σ)) y w)) := by
    have hl := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.scalar_differential_restrictOpen G
      (S.flow.metric σ) y' w
    have hlim : (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ)
        (metricScalarAt (S.endpointTerminalLimitMetric P).metric) y' w) =
        (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt (S.flow.metric σ)) y w) :=
      hl
    rw [hlim] at h1
    refine h1.congr fun t => ?_
    exact DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.scalar_differential_restrictOpen G _ y' w
  have h2 := (S.endpointTerminalLimitMetric P).tendsto_inner y' w w
  have h2' : Tendsto (fun t => (S.flow.metric t).inner y w w) (𝓝[<] σ)
      (𝓝 ((S.flow.metric σ).inner y w w)) := h2
  have hsc := S.tendsto_scalar y
  have hR := ((tendsto_const_nhds (x := C2)).mul hsc).mul hsc.sqrt
  have hlim := le_of_tendsto_of_tendsto h1'.abs (hR.mul h2'.sqrt) (hev w)
  exact hlim.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hQ) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.spatialWitness_of_closedSlab (S : P.ClosedSlab u σ) {y : P.Carrier}
    {ηfine ηout C1 C2 m : ℝ} (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hηout : ηout < 1 / 11) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hm0 : 0 < m) (hm1 : m ≤ 1 / 2)
    (hQ : 0 < metricScalarAt (S.flow.metric σ) y)
    (hfine : ∀ᶠ t in 𝓝[<] σ, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) ηfine C1 C2 y,
      W.capTubeHasNeckChart ηfine ∧ W.HasMargins m)
    {C1out C2out : ℝ} (h1 : 2 * C1 ≤ C1out) (h2 : 1000 * C2 ≤ C2out) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric σ) ηout C1out C2out y,
      W.capTubeHasNeckChart ηout := by
  obtain ⟨t₀, W₀, -, -⟩ := hfine.exists
  have hf0 : 0 < ηfine := W₀.eps_pos
  have hfo : ηfine ≤ ηout / 2 := hle.trans (Geometry.Neck.neckModelTolerance_le _)
  have hα : 0 < ηout / 2 := by linarith
  have hsmall : 2 * (ηout / 2) < 1 / 11 := by linarith
  obtain ⟨δ, hδ, hT⟩ :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness.exists_uniform_comparison_transport_tolerance (P := P.Carrier) hα
      hsmall hm0 hm1 hC1 hC2 (half_pos hQ)
  have hlow : ∀ᶠ t in 𝓝[<] σ, metricScalarAt (S.flow.metric σ) y / 2 ≤
      metricScalarAt (S.flow.metric t) y :=
    (S.tendsto_scalar y).eventually (eventually_ge_nhds (half_lt_self hQ))
  have hC2o : C2 ≤ C2out := by linarith
  have hgrad := S.gradient_bound_of_eventually y hC2o hQ.le fun u' => by
    filter_upwards [hfine] with t ht
    obtain ⟨W, -, -⟩ := ht
    exact W.gradient u'
  obtain ⟨t, ⟨W, hWc, hWm⟩, ⟨Cmp⟩, hQt⟩ :=
    (hfine.and ((S.closedSlab_eventually_comparison
      (max 2 ⌈(2 * (ηout / 2))⁻¹⌉₊) hδ).and hlow)).exists
  have hnt : Geometry.Neck.neckModelTolerance (ηout / 2) < 1 / 11 :=
    (Geometry.Neck.neckModelTolerance_le _).trans_lt (by linarith)
  have hW'c := hWc.mono_eps hle hnt hle hnt
  have hW'm := hasMargins_monoEps hWm hle hnt
  have hcpt := (Geometry.Metric.isClosed_riemannianClosedBallOf
    (S.flow.metric t) y
    ((8 * C1 + 3 * ((ηout / 2)⁻¹ + 7) * Real.sqrt C2) /
      Real.sqrt (metricScalarAt (S.flow.metric t) y))).isCompact
  obtain ⟨Wo, hWo, -⟩ := hT (S.flow.metric t) y (W.monoEps hle hnt) hW'c hW'm hQt ⊤ hcpt
    (subset_univ _) P.Carrier (S.flow.metric σ)
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier) (subset_univ _)
    Cmp C2out h2 hgrad
  have h2α : 2 * (ηout / 2) = ηout := by ring
  rw [← h2α]
  exact ⟨Wo.enlargeConstants h1 le_rfl, hWo.enlarge_constants h1 le_rfl⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.closedSlab_eventually_edist_le (S : P.ClosedSlab u σ) (o y : P.Carrier) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ t in 𝓝[<] σ, riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric t) o y ≤
      riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric σ) o y + ENNReal.ofReal η := by
  by_cases htop : riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric σ) o y = ⊤
  · exact Eventually.of_forall fun t => by rw [htop, top_add]; exact le_top
  set d := (riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric σ) o y).toReal with hddef
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hd : riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric σ) o y = ENNReal.ofReal d :=
    (ENNReal.ofReal_toReal htop).symm
  set ε := min (1 / 2) (η / (2 * (d + 1))) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  set L := Real.sqrt ((1 - ε)⁻¹) with hLdef
  have hL0 : 0 < L := Real.sqrt_pos.mpr (inv_pos.mpr (by linarith))
  have hL2 : L ^ 2 = (1 - ε)⁻¹ := Real.sq_sqrt (inv_nonneg.mpr (by linarith))
  have hLd : L * d < d + η :=
    DifferentialGeometry.Analysis.sqrt_inv_sub_mul_lt_add_of_le hd0 hη hε0 hε1 (min_le_right _ _)
  filter_upwards [S.closedSlab_eventually_comparison 0 hε0] with t ⟨C⟩
  have hR : 0 < d + η := by positivity
  have hlower : ∀ z ∈ riemannianClosedBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric t) o (d + η),
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel z, (S.flow.metric t).inner z v v ≤
        L ^ 2 * (S.flow.metric σ).inner
          ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier) z)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier) z v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier) z v) := by
    intro z _ v
    have heq := C.pullback_eq 0 z (mem_univ z) (fun _ => v)
    have hcm := (C.equivalence 0 rfl z (mem_univ z) v).1
    rw [heq] at hcm
    rw [hL2, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    linarith
  have hcap := DifferentialGeometry.Geometry.Comparison.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
    (S.flow.metric t) (S.flow.metric σ)
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier) o hR hL0
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact (fun _ _ => mem_univ _)
    hlower
  have hy : y ∈ riemannianBallOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric σ)
      ((DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier) o)
      ((d + η) / L) := by
    change riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric σ) o y <
      ENNReal.ofReal ((d + η) / L)
    rw [hd, ENNReal.ofReal_lt_ofReal_iff (by positivity), lt_div_iff₀ hL0]
    linarith
  obtain ⟨z, hz, hzy⟩ := hcap hy
  have hzy' : z = y := hzy
  have hz' : riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric t) o y ≤
      ENNReal.ofReal (d + η) := hzy' ▸ hz
  refine hz'.trans ?_
  rw [hd, ENNReal.ofReal_add hd0 hη.le]

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.closedSlab_localizedBad (S : P.ClosedSlab u σ) {y o : P.Carrier}
    {ηfine ηout C1 C2 m : ℝ} (hle : ηfine ≤ Geometry.Neck.neckModelTolerance (ηout / 2))
    (hηout : ηout < 1 / 11) (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hm0 : 0 < m) (hm1 : m ≤ 1 / 2)
    (hQ : 0 < metricScalarAt (S.flow.metric σ) y) {C1out C2out : ℝ}
    (h1 : 2 * C1 ≤ C1out) (h2 : 1000 * C2 ≤ C2out)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric σ) ηout C1out C2out y,
      W.capTubeHasNeckChart ηout) (L : ℝ) (hL : 0 < L) :
    LeftLocalizedBadAt (X := fun _ : ℝ => P.Carrier) (fun t : ℝ => t)
      (fun t z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) ηfine C1 C2 z,
        W.capTubeHasNeckChart ηfine ∧ W.HasMargins m)
      (fun t z => metricScalarAt (S.flow.metric t) z)
      (fun t z => riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric t) o z)
      σ (metricScalarAt (S.flow.metric σ) y) L
      (riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric σ) o y) := by
  intro δ hδ ε hε
  have hbad : ∃ᶠ t in 𝓝[<] σ, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) ηfine C1 C2 y,
      W.capTubeHasNeckChart ηfine ∧ W.HasMargins m := by
    intro h
    exact hnot (S.spatialWitness_of_closedSlab hle hηout hC1 hC2 hm0 hm1 hQ
      (h.mono fun _ hn => not_not.mp hn) h1 h2)
  have hwin : ∀ᶠ t in 𝓝[<] σ, t ∈ Ioo (σ - δ) σ := Ioo_mem_nhdsLT (by linarith)
  have hratio : ∀ᶠ t in 𝓝[<] σ,
      |metricScalarAt (S.flow.metric t) y / metricScalarAt (S.flow.metric σ) y - 1| <
        ε := by
    have h := (S.tendsto_scalar y).div_const (metricScalarAt (S.flow.metric σ) y)
    rw [div_self hQ.ne'] at h
    exact (_root_.Metric.tendsto_nhds.mp h ε hε).mono fun t ht => by
      rw [Real.dist_eq] at ht
      exact ht
  have hdist := S.closedSlab_eventually_edist_le o y
    (by positivity : 0 < L / (4 * Real.sqrt (metricScalarAt (S.flow.metric σ) y)))
  obtain ⟨t, hb, ⟨hw, hr⟩, hdi⟩ := (hbad.and_eventually ((hwin.and hratio).and hdist)).exists
  exact ⟨t, y, hw.1, hw.2, hb, hr, hdi⟩

end OrientedThreeStage.ClosedSlab

end DifferentialGeometry.RicciFlow.LongTime
end
end ClosedSlabLocalizationSource

open DifferentialGeometry.Geometry.Metric.Convergence

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter Function TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {x : M}

theorem _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.one_le_radiusConstant {eps C1 C2 : ℝ} (W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness g eps C1 C2 x) :
    1 ≤ C1 := by
  have hsq : 0 < Real.sqrt (metricScalarAt g x) := Real.sqrt_pos.mpr W.Q_pos
  have h := W.radius_lower.trans W.radius_upper
  rw [inv_eq_one_div, div_le_div_iff_of_pos_right hsq] at h
  exact h

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Neck

namespace OrientedThreeStage.ClosedSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a σ : ℝ}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.witness_of_frequently_positive (S : P.ClosedSlab a σ) {y : P.Carrier}
    {ε η₁ C1₁ C2₁ C1 C2 : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (h1 : 2 * C1₁ ≤ C1) (h2 : 1000 * C2₁ ≤ C2)
    (hQ : 0 < metricScalarAt (S.flow.metric σ) y)
    (hgrad : ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt (S.flow.metric σ)) y w)| ≤
        C2 * metricScalarAt (S.flow.metric σ) y *
          Real.sqrt (metricScalarAt (S.flow.metric σ) y) *
          Real.sqrt ((S.flow.metric σ).inner y w w))
    (hpos : ∃ᶠ t in 𝓝[<] σ, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) η₁ C1₁ C2₁ y,
      ∃ wh d sc, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive wh d sc) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric σ) ε C1 C2 y,
      W.capTubeHasNeckChart ε := by
  obtain ⟨δ, hδ, hδ1, hδθ, hδK, hδsec⟩ := exists_positiveDelta hC2₁ (half_pos hQ)
  have hlow : ∀ᶠ t in 𝓝[<] σ, metricScalarAt (S.flow.metric σ) y / 2 ≤
      metricScalarAt (S.flow.metric t) y :=
    (S.tendsto_scalar y).eventually (eventually_ge_nhds (half_lt_self hQ))
  obtain ⟨t, ⟨W, hW⟩, ⟨C⟩, hlo⟩ :=
    (hpos.and_eventually ((S.closedSlab_eventually_comparison 2 hδ).and hlow)).exists
  obtain ⟨W', hW', -, -⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_positive_wholeComponent_transport hC1₁ hC2₁
    (half_pos hQ) hδ.le hδ1 hδθ hδK hδsec (S.flow.metric t) y W hW hlo
    (S.flow.metric σ)
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier)
    le_rfl (fun _ _ => mem_univ _)
    (C.mono (subset_univ _) le_rfl le_rfl) hε0 hε1 h1 h2 hgrad
  exact ⟨W', hW'⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.witness_of_frequently_round (S : P.ClosedSlab a σ) {y : P.Carrier}
    {ε η₁ C1₁ C2₁ C1 C2 : ℝ} (hη0 : 0 < η₁) (hηlt : η₁ < ε) (hεhalf : ε ≤ 1 / 2)
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (h1 : 2 * C1₁ ≤ C1) (h2 : 1000 * C2₁ ≤ C2)
    (hQ : 0 < metricScalarAt (S.flow.metric σ) y)
    (hgrad : ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y,
      |(show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt (S.flow.metric σ)) y w)| ≤
        C2 * metricScalarAt (S.flow.metric σ) y *
          Real.sqrt (metricScalarAt (S.flow.metric σ) y) *
          Real.sqrt ((S.flow.metric σ).inner y w w))
    (hround : ∃ᶠ t in 𝓝[<] σ, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) η₁ C1₁ C2₁ y,
      ∃ wh R, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round wh R) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric σ) ε C1 C2 y,
      W.capTubeHasNeckChart ε := by
  set order := ⌈ε⁻¹⌉₊ with horderdef
  set K := Geometry.Metric.backgroundJetConstant DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order * ((order : ℝ) + 1) with hKdef
  have hK : 0 < K := mul_pos (Geometry.Metric.backgroundJetConstant_pos DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace order) (by positivity)
  set epsc := (ε - η₁) / K with hepscdef
  have hepsc : 0 < epsc := div_pos (by linarith) hK
  have hge : K * epsc ≤ ε - η₁ := by
    rw [hepscdef, mul_div_cancel₀ _ hK.ne']
  obtain ⟨δ, hδ, hδ1, hδθ, hδK, hδc⟩ :=
    exists_roundDelta (max 2 order) hC2₁ (half_pos hQ) hepsc
  have hlow : ∀ᶠ t in 𝓝[<] σ, metricScalarAt (S.flow.metric σ) y / 2 ≤
      metricScalarAt (S.flow.metric t) y :=
    (S.tendsto_scalar y).eventually (eventually_ge_nhds (half_lt_self hQ))
  obtain ⟨t, ⟨W, hW⟩, ⟨C⟩, hlo⟩ := (hround.and_eventually
    ((S.closedSlab_eventually_comparison (max 2 order) hδ).and hlow)).exists
  have horderR : order ≤ ⌈η₁⁻¹⌉₊ := Nat.ceil_mono (inv_anti₀ hη0 hηlt.le)
  obtain ⟨W', hW', -, -⟩ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.exists_round_wholeComponent_transport hC1₁ hC2₁ (half_pos hQ)
    hδ.le hδ1 hδθ hδK hδc (S.flow.metric t) y W hW hlo (S.flow.metric σ)
    (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) P.Carrier) (le_max_left _ _)
    (fun _ _ => mem_univ _)
    (C.mono (subset_univ _) le_rfl le_rfl) order horderR
    hη0 hsmall (le_max_right _ _) hge le_rfl hεhalf h1 h2 hgrad
  exact ⟨W', hW'⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.closedSlab_frequently_bad (S : P.ClosedSlab a σ) {y : P.Carrier}
    {ε η₁ C1₁ C2₁ C1 C2 : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 11)
    (hη : 13000 * η₁ ≤ neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊)
    (h1 : 2 * (max C1₁ 9 + Real.sqrt C2₁) ≤ C1) (h2 : 1200000 * C2₁ ≤ C2)
    (hQ : 0 < metricScalarAt (S.flow.metric σ) y)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric σ) ε C1 C2 y,
      W.capTubeHasNeckChart ε) :
    ∃ᶠ t in 𝓝[<] σ, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) η₁ C1₁ C2₁ y,
      W.capTubeHasNeckChart η₁ := by
  intro hev
  have hgood : ∀ᶠ t in 𝓝[<] σ, ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) η₁ C1₁ C2₁ y,
      W.capTubeHasNeckChart η₁ := hev.mono fun _ hn => not_not.mp hn
  obtain ⟨t₀, W₀, -⟩ := hgood.exists
  have hη0 : 0 < η₁ := W₀.eps_pos
  have hC1₁ : 1 ≤ C1₁ := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.one_le_radiusConstant W₀
  have hC2₁ : 1 ≤ C2₁ := W₀.one_le_comparison_constant
  have hNle : neckModelTolerance (ε / 2) ≤ ε / 2 := neckModelTolerance_le _
  have hηlt : η₁ < ε := by linarith
  have hsq : 0 ≤ Real.sqrt C2₁ := Real.sqrt_nonneg _
  have h1' : 2 * C1₁ ≤ C1 := by linarith [le_max_left C1₁ 9]
  have h2' : 1000 * C2₁ ≤ C2 := by linarith
  have hgrad := S.gradient_bound_of_eventually y (by linarith : C2₁ ≤ C2) hQ.le fun u' => by
    filter_upwards [hgood] with t ht
    obtain ⟨W, -⟩ := ht
    exact W.gradient u'
  by_cases hMG : ∀ᶠ t in 𝓝[<] σ, ∃ W' : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t)
      (neckModelTolerance (ε / 2)) (max C1₁ 9 + Real.sqrt C2₁) (1200 * C2₁) y,
      W'.capTubeHasNeckChart (neckModelTolerance (ε / 2)) ∧
        W'.HasMargins (min (1 / 20) (1 / (10 * C1₁ * Real.sqrt C2₁)))
  · have hden : 0 < 10 * C1₁ * Real.sqrt C2₁ :=
      mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
    exact hnot (S.spatialWitness_of_closedSlab le_rfl hε
      (by linarith [le_max_right C1₁ 9]) (by linarith)
      (lt_min (by norm_num) (one_div_pos.mpr hden)) ((min_le_left _ _).trans (by norm_num))
      hQ hMG h1 (by linarith))
  · rw [not_eventually] at hMG
    have hwhole : ∃ᶠ t in 𝓝[<] σ,
        (∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) η₁ C1₁ C2₁ y,
          ∃ wh d sc, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.positive wh d sc) ∨
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) η₁ C1₁ C2₁ y,
          ∃ wh R, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.round wh R := by
      have hN : neckModelTolerance (ε / 2) < 1 / 11 := hNle.trans_lt (by linarith)
      refine (hMG.and_eventually hgood).mono fun t ht => ?_
      obtain ⟨hbad, W, hW⟩ := ht
      rcases DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.alt_posOrRound_of_not_fineMarginGood hη hN le_rfl le_rfl (min_le_left _ _)
        (min_le_right _ _) hbad W hW with hp | hr
      · exact Or.inl ⟨W, hp⟩
      · exact Or.inr ⟨W, hr⟩
    rcases frequently_or_distrib.mp hwhole with hp | hr
    · exact hnot (S.witness_of_frequently_positive hε0 (by linarith) hC1₁ hC2₁ h1' h2' hQ
        hgrad hp)
    · exact hnot (S.witness_of_frequently_round hη0 hηlt (by linarith) hsmall hC1₁ hC2₁ h1'
        h2' hQ hgrad hr)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.closedSlab_localizedBad_noMargin (S : P.ClosedSlab a σ) {y o : P.Carrier}
    {ε η₁ C1₁ C2₁ C1 C2 : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 11)
    (hη : 13000 * η₁ ≤ neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊)
    (h1 : 2 * (max C1₁ 9 + Real.sqrt C2₁) ≤ C1) (h2 : 1200000 * C2₁ ≤ C2)
    (hQ : 0 < metricScalarAt (S.flow.metric σ) y)
    (hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric σ) ε C1 C2 y,
      W.capTubeHasNeckChart ε) (L : ℝ) (hL : 0 < L) :
    LeftLocalizedBadAt (X := fun _ : ℝ => P.Carrier) (fun t : ℝ => t)
      (fun t z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (S.flow.metric t) η₁ C1₁ C2₁ z,
        W.capTubeHasNeckChart η₁)
      (fun t z => metricScalarAt (S.flow.metric t) z)
      (fun t z => riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric t) o z)
      σ (metricScalarAt (S.flow.metric σ) y) L
      (riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (S.flow.metric σ) o y) := by
  intro δ hδ ε' hε'
  have hbad := S.closedSlab_frequently_bad hε0 hε hη hsmall h1 h2 hQ hnot
  have hwin : ∀ᶠ t in 𝓝[<] σ, t ∈ Ioo (σ - δ) σ := Ioo_mem_nhdsLT (by linarith)
  have hratio : ∀ᶠ t in 𝓝[<] σ,
      |metricScalarAt (S.flow.metric t) y / metricScalarAt (S.flow.metric σ) y - 1| <
        ε' := by
    have h := (S.tendsto_scalar y).div_const (metricScalarAt (S.flow.metric σ) y)
    rw [div_self hQ.ne'] at h
    exact (_root_.Metric.tendsto_nhds.mp h ε' hε').mono fun t ht => by
      rw [Real.dist_eq] at ht
      exact ht
  have hdist := S.closedSlab_eventually_edist_le o y
    (by positivity : 0 < L / (4 * Real.sqrt (metricScalarAt (S.flow.metric σ) y)))
  obtain ⟨t, hb, ⟨hw, hr⟩, hdi⟩ := (hbad.and_eventually ((hwin.and hratio).and hdist)).exists
  exact ⟨t, y, hw.1, hw.2, hb, hr, hdi⟩

end OrientedThreeStage.ClosedSlab

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_spatialCanonicalWitness_finalSlab_iff (h : H.time (Fin.last H.eventCount) < H.horizon)
    {k : Fin (H.eventCount + 1)} (e : k = Fin.last H.eventCount) {τ : ℝ}
    {z : (H.stage k).Carrier} {z₀ : (H.stage (Fin.last H.eventCount)).Carrier} (hz : HEq z z₀)
    {η C1 C2 : ℝ} :
    (∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric k τ) η C1 C2 z, W.capTubeHasNeckChart η) ↔
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.finalSlab h).flow.metric τ) η C1 C2 z₀,
        W.capTubeHasNeckChart η := by
  subst e
  obtain rfl := eq_of_heq hz
  rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := h)]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.scalar_eq (h : H.time (Fin.last H.eventCount) < H.horizon)
    {k : Fin (H.eventCount + 1)} (e : k = Fin.last H.eventCount) (τ : ℝ)
    {z : (H.stage k).Carrier} {z₀ : (H.stage (Fin.last H.eventCount)).Carrier}
    (hz : HEq z z₀) :
    metricScalarAt (H.stageMetric k τ) z =
      metricScalarAt ((H.finalSlab h).flow.metric τ) z₀ := by
  subst e
  obtain rfl := eq_of_heq hz
  rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := h)]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.edist_eq (h : H.time (Fin.last H.eventCount) < H.horizon)
    {k : Fin (H.eventCount + 1)} (e : k = Fin.last H.eventCount) (τ : ℝ)
    {o z : (H.stage k).Carrier} {o₀ z₀ : (H.stage (Fin.last H.eventCount)).Carrier}
    (ho : HEq o o₀) (hz : HEq z z₀) :
    riemannianEDistOf (H.stageMetric k τ) o z =
      riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) ((H.finalSlab h).flow.metric τ) o₀ z₀ := by
  subst e
  obtain rfl := eq_of_heq ho
  obtain rfl := eq_of_heq hz
  rw [EventData.ObservedHistory.stageMetric_last_of_lt (h := h)]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.hlocH_history (H : EventData.ObservedHistory.{u}) {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {η₁ C1₁ C2₁ : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 11)
    (hη : 13000 * η₁ ≤ neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊)
    (h1 : 2 * (max C1₁ 9 + Real.sqrt C2₁) ≤ C1) (h2 : 1200000 * C2₁ ≤ C2) :
      ∀ (Tn aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ Tn) (pT : (H.stageAt Tn).Carrier)
        (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
          (H.activeStage_mono haT) pT)
        (σ : Icc (0 : ℝ) H.horizon) (hsT : σ ≤ Tn) (has : aSeed ≤ σ)
        (y : (H.stageAt σ).Carrier),
        H.time (Fin.last H.eventCount) < H.horizon → (σ : ℝ) = H.horizon → aSeed < σ →
        0 < metricScalarAt (H.stageMetric (H.activeStage σ) σ) y →
        ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y →
        ∀ L : ℝ, 0 < L →
        LeftLocalizedBadAt (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
          (fun t z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t)
            η₁ C1₁ C2₁ z, W.capTubeHasNeckChart η₁)
          (fun t z => metricScalarAt (H.stageMetric (H.activeStage t) t) z)
          (fun t z => if h : aSeed ≤ t ∧ t ≤ Tn then
            riemannianEDistOf (H.stageMetric (H.activeStage t) t)
              (seedTrace.point (H.activeStage t) (H.activeStage_mono h.1)
                (H.activeStage_mono h.2)) z
            else 0)
          σ (metricScalarAt (H.stageMetric (H.activeStage σ) σ) y) L
          (riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
            (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
              (H.activeStage_mono hsT)) y) := by
  intro Tn aSeed haT pT seedTrace σ hsT has y hlast hσ haσ hR hbad L hL
  have hσle : H.time (Fin.last H.eventCount) ≤ (σ : ℝ) := by
    rw [hσ]
    exact H.time_le_horizon
  have hσj : H.activeStage σ = Fin.last H.eventCount := DifferentialGeometry.RicciFlow.EventData.ObservedHistory.activeStage_eq_last_of_time_last_le H σ hσle
  obtain ⟨y₀, hy⟩ : ∃ y₀ : (H.stage (Fin.last H.eventCount)).Carrier, HEq y y₀ :=
    ⟨_, (cast_heq (congrArg (fun k => (H.stage k).Carrier) hσj) y).symm⟩
  obtain ⟨o₀, ho⟩ : ∃ o₀ : (H.stage (Fin.last H.eventCount)).Carrier,
      HEq (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
        (H.activeStage_mono hsT)) o₀ :=
    ⟨_, (cast_heq (congrArg (fun k => (H.stage k).Carrier) hσj) _).symm⟩
  have hReq := EventData.ObservedHistory.scalar_eq hlast hσj (σ : ℝ) hy
  have hDeq := EventData.ObservedHistory.edist_eq hlast hσj (σ : ℝ) ho hy
  have hQ : 0 < metricScalarAt ((H.finalSlab hlast).flow.metric σ) y₀ := by
    rw [← hReq]
    exact hR
  have hnot : ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.finalSlab hlast).flow.metric σ) ε C1 C2 y₀,
      W.capTubeHasNeckChart ε := by
    intro hW
    refine hbad ⟨(EventData.ObservedHistory.exists_spatialCanonicalWitness_finalSlab_iff (τ := (σ : ℝ)) hlast hσj hy).mpr hW, fun _ hlt => ?_⟩
    rw [hσ] at hlt
    exact absurd hlt (lt_irrefl _)
  have eR : metricScalarAt ((H.finalSlab hlast).flow.metric (σ : ℝ)) y₀ =
      metricScalarAt ((H.finalSlab hlast).flow.metric H.horizon) y₀ := by
    rw [hσ]
  have eD : riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) ((H.finalSlab hlast).flow.metric (σ : ℝ))
      o₀ y₀ = riemannianEDistOf (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
        ((H.finalSlab hlast).flow.metric H.horizon) o₀ y₀ := by
    rw [hσ]
  have eW : (∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.finalSlab hlast).flow.metric (σ : ℝ))
      ε C1 C2 y₀, W.capTubeHasNeckChart ε) ↔
      ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.finalSlab hlast).flow.metric H.horizon)
        ε C1 C2 y₀, W.capTubeHasNeckChart ε := by
    rw [hσ]
  have hQ' : 0 < metricScalarAt ((H.finalSlab hlast).flow.metric H.horizon) y₀ := by
    rw [← eR]
    exact hQ
  have hK := (H.finalSlab hlast).closedSlab_localizedBad_noMargin (o := o₀) hε0 hε hη
    hsmall h1 h2 hQ' (fun hW => hnot (eW.mpr hW)) L hL
  intro δ hδ ε' hε'
  have haσ' : (aSeed : ℝ) < σ := haσ
  have hmσ : max (H.time (Fin.last H.eventCount)) (aSeed : ℝ) < σ :=
    max_lt (hlast.trans_eq hσ.symm) haσ'
  obtain ⟨t, z, ht1, ht2, hb, hr, hd⟩ :=
    hK (min δ (σ - max (H.time (Fin.last H.eventCount)) (aSeed : ℝ)))
      (lt_min hδ (sub_pos.mpr hmσ)) ε' hε'
  beta_reduce at ht1 ht2 hr hd
  rw [← eR] at hr hd
  rw [← eD] at hd
  have ht1' : (σ : ℝ) - min δ ((σ : ℝ) - max (H.time (Fin.last H.eventCount)) (aSeed : ℝ)) < t :=
    by simpa only [hσ] using ht1
  have ht2' : t < σ := by simpa only [hσ] using ht2
  have htm : max (H.time (Fin.last H.eventCount)) (aSeed : ℝ) < t := by
    exact (le_sub_comm.mp (min_le_right δ
      ((σ : ℝ) - max (H.time (Fin.last H.eventCount)) (aSeed : ℝ)))).trans_lt ht1'
  have htl : H.time (Fin.last H.eventCount) < t := (le_max_left _ _).trans_lt htm
  have hta : (aSeed : ℝ) < t := (le_max_right _ _).trans_lt htm
  have ht0 : 0 ≤ t := (H.time_nonneg _).trans htl.le
  have hth : t ≤ H.horizon := (ht2'.trans_eq hσ).le
  obtain ⟨tt, htt⟩ : ∃ tt : Icc (0 : ℝ) H.horizon, (tt : ℝ) = t := ⟨⟨t, ht0, hth⟩, rfl⟩
  subst htt
  have httj : H.activeStage tt = Fin.last H.eventCount := DifferentialGeometry.RicciFlow.EventData.ObservedHistory.activeStage_eq_last_of_time_last_le H tt htl.le
  obtain ⟨z', hz⟩ : ∃ z' : (H.stageAt tt).Carrier, HEq z' z :=
    ⟨_, cast_heq (congrArg (fun k => (H.stage k).Carrier) httj.symm) z⟩
  have hcond : aSeed ≤ tt ∧ tt ≤ Tn := ⟨hta.le, (show tt ≤ σ from ht2'.le).trans hsT⟩
  have hpt : HEq (seedTrace.point (H.activeStage tt) (H.activeStage_mono hcond.1)
      (H.activeStage_mono hcond.2)) o₀ :=
    (Surgery.Topology.BackwardPointTrace.point_heq seedTrace (httj.trans hσj.symm) _ _ _ _).trans ho
  have hWiff := EventData.ObservedHistory.exists_spatialCanonicalWitness_finalSlab_iff (η := η₁) (C1 := C1₁) (C2 := C2₁) (τ := (tt : ℝ)) hlast
    httj hz
  have hRt := EventData.ObservedHistory.scalar_eq hlast httj (tt : ℝ) hz
  have hDt := EventData.ObservedHistory.edist_eq hlast httj (tt : ℝ) hpt hz
  refine ⟨tt, z', ?_, ht2', fun hW => hb (hWiff.mp hW), ?_, ?_⟩
  · exact (sub_le_sub_left (min_le_left δ
      ((σ : ℝ) - max (H.time (Fin.last H.eventCount)) (aSeed : ℝ))) _).trans_lt ht1'
  · beta_reduce
    rw [hRt, hReq]
    exact hr
  · beta_reduce
    rw [dite_eq_left hcond, hDt, hDeq, hReq]
    exact hd

end ObservedHistory

theorem hlocH_of_transfers {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {η₁ C1₁ C2₁ : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 11)
    (hη : 13000 * η₁ ≤ neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊)
    (h1 : 2 * (max C1₁ 9 + Real.sqrt C2₁) ≤ C1) (h2 : 1200000 * C2₁ ≤ C2) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (Tn aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ Tn) (pT : (H.stageAt Tn).Carrier)
        (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
          (H.activeStage_mono haT) pT)
        (σ : Icc (0 : ℝ) H.horizon) (hsT : σ ≤ Tn) (has : aSeed ≤ σ)
        (y : (H.stageAt σ).Carrier),
        H.time (Fin.last H.eventCount) < H.horizon → (σ : ℝ) = H.horizon → aSeed < σ →
        0 < metricScalarAt (H.stageMetric (H.activeStage σ) σ) y →
        ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y →
        ∀ L : ℝ, 0 < L →
        LeftLocalizedBadAt (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
          (fun t z => ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t)
            η₁ C1₁ C2₁ z, W.capTubeHasNeckChart η₁)
          (fun t z => metricScalarAt (H.stageMetric (H.activeStage t) t) z)
          (fun t z => if h : aSeed ≤ t ∧ t ≤ Tn then
            riemannianEDistOf (H.stageMetric (H.activeStage t) t)
              (seedTrace.point (H.activeStage t) (H.activeStage_mono h.1)
                (H.activeStage_mono h.2)) z
            else 0)
          σ (metricScalarAt (H.stageMetric (H.activeStage σ) σ) y) L
          (riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
            (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
              (H.activeStage_mono hsT)) y) := by
  intro nn cc hcc
  exact EventData.ObservedHistory.hlocH_history _ hε0 hε hη hsmall h1 h2

theorem hbd_hor_late_of_transfers {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
    {η₁ C1₁ C2₁ : ℝ} {Ctime₁ : ℝ≥0} (hε0 : 0 < ε) (hε : ε < 1 / 11)
    (hη : 13000 * η₁ ≤ neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊)
    (h1 : 2 * (max C1₁ 9 + Real.sqrt C2₁) ≤ C1) (h2 : 1200000 * C2₁ ≤ C2)
    (hrerunF8 :
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl η₁ C1₁ C2₁ Ctime₁ (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              8 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (σ k : ℝ) ∧
          (σ k : ℝ) < (Kh k).horizon) → False) :
      ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
        let Kh : ℕ → EventData.ObservedHistory.{u} := fun k =>
          ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
        ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
          (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
        ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
          (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ 2) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
          (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
        ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
            ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
          (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
          (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
          (∀ k, R k =
            metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
          (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
          Tendsto L atTop atTop →
          (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
          (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
            (σ k : ℝ) - L k ^ 2 / R k ≤ (v : ℝ) →
            ∀ z : ((Kh k).stageAt v).Carrier,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                  ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                    ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                    ((seedTrace k).point ((Kh k).activeStage (σ k))
                      ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                  ENNReal.ofReal (L k / Real.sqrt (R k)) →
              4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
              (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
          (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ 2 / 2 ≤ (σ k : ℝ) - T / R k) →
          Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ 2 / 2))) atTop atTop →
          Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
        (∀ k, (Kh k).time (Fin.last (Kh k).eventCount) < (Kh k).horizon ∧
          (σ k : ℝ) = (Kh k).horizon) → False :=
  EventData.ObservedHistory.hbd_hor_late (Ctime₁ := Ctime₁)
    (hlocH_of_transfers F hε0 hε hη hsmall h1 h2) hrerunF8

end DifferentialGeometry.RicciFlow.LongTime
