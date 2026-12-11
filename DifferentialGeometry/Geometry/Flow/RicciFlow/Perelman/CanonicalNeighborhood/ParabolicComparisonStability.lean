module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ComparisonTimeRegularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BackgroundJetTransfer
public import DifferentialGeometry.Geometry.Metric.Convergence.ComparisonComposition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessComparisonConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessLocalTimeRegularity
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Pointwise
public import DifferentialGeometry.Geometry.Metric.RadialCurvature

public section
public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem eventually_rescaledMetric_comparison_on_compact
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)) (hS : IsSolutionOn S D)
    {a t depth Q : ℝ} (hdepth : 0 < depth) (hQ : 0 < Q)
    (hbuffer : a < t - depth / Q)
    (hslab : Icc a t ⊆ D.carrier) (hreg : Ioo a t ⊆ D.regular)
    {K : Set M} (hK : IsCompact K) (order : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ c in 𝓝 Q, ∃ hc : 0 < c, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
      (rescaledMetric S t Q hQ) (rescaledMetric S t c hc)
      (id : M → M) K (Icc (-depth) 0) order eps) := by
  classical
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M
  let start := (a + (t - depth / Q)) / 2
  have has : a < start := by dsimp only [start]; linarith
  have hstart : start < t - depth / Q := by dsimp only [start]; linarith
  have hst : start < t := lt_trans hstart (sub_lt_self _ (div_pos hdepth hQ))
  have htime (c : ℝ) (hc : 0 < c) (hsc : start < t - depth / c) :
      MapsTo (parabolicTime t c) (Icc (-depth) 0) (Icc start t) := by
    intro s hs
    change start ≤ t + s / c ∧ t + s / c ≤ t
    have hlow := (div_le_div_iff_of_pos_right hc).mpr hs.1
    have hupp := div_nonpos_of_nonpos_of_nonneg hs.2 hc.le
    rw [neg_div] at hlow
    constructor <;> linarith
  have hmapQ := htime Q hQ hstart
  obtain ⟨B, hB₀, hB⟩ := exists_closedWindow_metric_time_fields S hS has hst hslab hreg
  let U : TopologicalSpace.Opens M := ⊤
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel U.isOpen)
  let F := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) M
  have hzero (s : ℝ) (y : M) (_hy : y ∈ U) (v : Fin 2 → TangentSpace DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel y) :
      B 0 s y v = (S.metric s).inner (F y)
        (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y (v 0)) (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel F y (v 1)) := by
    change B 0 s y v = (S.metric s).inner y
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (id : M → M) y (v 0))
      (mfderiv DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel (id : M → M) y (v 1))
    simp only [hB₀, metricTensorField_apply, mfderiv_id, ContinuousLinearMap.id_apply]
  have hBreg := partial_pullback_time_tower_contDiffOn_closed S hS has hst hslab hreg
    F U (Set.subset_univ _) B hzero (fun q s hs y _hy => (hB q s hs y).2)
  have hvalid : ∀ᶠ c in 𝓝 Q, 0 < c ∧ start < t - depth / c := by
    have hcont : ContinuousAt (fun c : ℝ => t - depth / c) Q :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id hQ.ne')
    filter_upwards [eventually_gt_nhds hQ, hcont.eventually (eventually_gt_nhds hstart)] with c hc hs
    exact ⟨hc, hs⟩
  let Good (c : ℝ) := ∃ hc : 0 < c, Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn
    (rescaledMetric S t Q hQ) (rescaledMetric S t c hc)
    (id : M → M) K (Icc (-depth) 0) order eps)
  change ∀ᶠ c in 𝓝 Q, Good c
  by_contra hnot
  have hfreq : ∃ᶠ c in 𝓝 Q, ¬ Good c := by
    simpa only [Filter.Frequently, not_not] using hnot
  obtain ⟨c, hclim, hbad⟩ := Filter.exists_seq_forall_of_frequently (hfreq.and_eventually hvalid)
  have hc (n : ℕ) : 0 < c n := (hbad n).2.1
  have hmap (n : ℕ) := htime (c n) (hc n) (hbad n).2.2
  have hpair (i j : ℕ) : ∀ᶠ n in atTop, ∀ s ∈ Icc (-depth) 0, ∀ y ∈ K,
      tensor02CovDerivNormWith i
        (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B t (c n) j s - DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B t Q j s)
        (rescaledMetric S t Q hQ s) (rescaledMetric S t Q hQ s) y < eps := by
    let f (n : ℕ) (s : ℝ) (y : M) := tensor02CovDerivNormWith i
      (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B t (c n) j s - DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B t Q j s)
      (rescaledMetric S t Q hQ s) (rescaledMetric S t Q hQ s) y
    change ∀ᶠ n in atTop, ∀ s ∈ Icc (-depth) 0, ∀ y ∈ K, f n s y < eps
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, ¬ (∀ s ∈ Icc (-depth) 0, ∀ y ∈ K, f n s y < eps) := by
      simpa only [Filter.Frequently, not_not] using hnot
    obtain ⟨ns, hns, hbad'⟩ := Filter.exists_seq_forall_of_frequently hfreq
    have hbad'' (n : ℕ) : ∃ s ∈ Icc (-depth) 0, ∃ y ∈ K, eps ≤ f (ns n) s y := by
      have hh := hbad' n
      push Not at hh
      exact hh
    choose s hs y hy hbadnorm using hbad''
    obtain ⟨w, hw, phi, hphi, hwlim⟩ := (isCompact_Icc.prod hK).tendsto_subseq
      (x := fun n => (s n, y n)) (fun n => ⟨hs n, hy n⟩)
    let pick := ns ∘ phi
    have hpick : Tendsto pick atTop atTop := hns.comp hphi.tendsto_atTop
    have hslim : Tendsto (fun n => s (phi n)) atTop (𝓝 w.1) :=
      (continuous_fst.tendsto w).comp hwlim
    have hylim : Tendsto (fun n => y (phi n)) atTop (𝓝 w.2) :=
      (continuous_snd.tendsto w).comp hwlim
    have htlim : Tendsto (fun n => t + s (phi n) / c (pick n)) atTop (𝓝 (t + w.1 / Q)) :=
      tendsto_const_nhds.add (hslim.div (hclim.comp hpick) hQ.ne')
    have hulim : Tendsto (fun n => t + s (phi n) / Q) atTop (𝓝 (t + w.1 / Q)) :=
      tendsto_const_nhds.add (hslim.div_const Q)
    have halim : Tendsto (fun n => c (pick n) * (c (pick n))⁻¹ ^ j) atTop
        (𝓝 (Q * Q⁻¹ ^ j)) :=
      (hclim.comp hpick).mul (((hclim.comp hpick).inv₀ hQ.ne').pow j)
    obtain ⟨V₁, hV₁, hp₁, ht₁, hBc⟩ := hBreg (⟨w.2, mem_univ _⟩ : U)
    obtain ⟨V₂, hV₂, hp₂, _ht₂, hgc⟩ :=
      solution_chartGram_contDiffOn_closed S hS has hst hslab hreg w.2
    have hnorm := Geometry.Metric.Convergence.weighted_error_covariant_norm_tendsto_at_point
      S.metric (B j) (B j) w.2 (hV₁.inter hV₂) ⟨hp₁, hp₂⟩
      (fun z hz => ht₁ hz.1)
      (fun r s => (hgc r s).mono (Set.prod_mono Subset.rfl (fun z hz => hz.2)))
      (fun slots => (hBc j slots).mono (Set.prod_mono Subset.rfl (fun z hz => hz.1)))
      (fun slots => (hBc j slots).mono (Set.prod_mono Subset.rfl (fun z hz => hz.1)))
      (fun n => t + s (phi n) / c (pick n)) (fun n => t + s (phi n) / Q)
      (fun n => hmap (pick n) (hs (phi n))) (fun n => hmapQ (hs (phi n)))
      (hmapQ hw.1) (hmapQ hw.1) htlim hulim
      (fun _ => Q) (fun n => c (pick n) * (c (pick n))⁻¹ ^ j) (fun _ => Q * Q⁻¹ ^ j)
      (fun _ => hQ) hQ tendsto_const_nhds halim tendsto_const_nhds
      (fun n => y (phi n)) hylim i
    have hzeroNorm (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M) (p : M) :
        tensor02CovDerivNormWith i 0 g g p = 0 := by
      have hh := DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul g g 0 (B j t) i p
      simpa only [zero_smul, abs_zero, zero_mul] using hh
    simp only [sub_self, hzeroNorm] at hnorm
    have hge : eps ≤ 0 := ge_of_tendsto hnorm
      (Filter.Eventually.of_forall (fun n => hbadnorm (phi n)))
    exact (not_le_of_gt heps) hge
  have hfinite : {ij : ℕ × ℕ | ij.1 + 2 * ij.2 ≤ order}.Finite := by
    apply ((Finset.range (order + 1)).product (Finset.range (order + 1))).finite_toSet.subset
    intro ij hij
    change ij.1 + 2 * ij.2 ≤ order at hij
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hall := (Filter.eventually_all_finite hfinite).mpr (fun ij _hij => hpair ij.1 ij.2)
  obtain ⟨n, hn⟩ := hall.exists
  apply (hbad n).1
  refine ⟨hc n, ⟨DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.metricComparisonOnOfGenuineTimeTowers
    (rescaledMetric S t Q hQ) (rescaledMetric S t (c n) (hc n))
    (id : M → M) K (Icc (-depth) 0) (uniqueDiffOn_Icc (by linarith)) order eps
    (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B t (c n)) (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower B t Q) ?_ ?_ ?_ ?_ ?_⟩⟩
  · intro s y _hy v
    simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower, pow_zero, mul_one, hB₀,
      ContMDiffSection.coe_smul, Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul,
      metricTensorField_apply, rescaledMetric, scaleMetric_inner, mfderiv_id,
      ContinuousLinearMap.id_apply, id_eq]
  · intro s y v
    simp only [DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.rescaledTensorTimeTower, pow_zero, mul_one, hB₀,
      ContMDiffSection.coe_smul, Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul,
      metricTensorField_apply, rescaledMetric, scaleMetric_inner]
  · intro q s hs y _hy
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivWithinAt_rescaledTensorTimeTower B t (c n) (hmap n)
      (fun q s hs y => (hB q s hs y).2) q s hs y
  · intro q s hs y _hy
    exact DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.hasDerivWithinAt_rescaledTensorTimeTower B t Q hmapQ
      (fun q s hs y => (hB q s hs y).2) q s hs y
  · intro i j hij s hs y hy
    exact (hn (i, j) hij s hs y hy).le

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
end

open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel

universe u

variable {P : Type u} [TopologicalSpace P] [ChartedSpace ThreeSpace P]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ P] [T2Space P] [SigmaCompactSpace P]

theorem exists_rescaledMetric_comparison_tolerance_on_compact
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := P)) (hS : IsSolutionOn S D)
    {a t depth Q : ℝ} (hdepth : 0 < depth) (hQ : 0 < Q)
    (hbuffer : a < t - depth / Q)
    (hslab : Icc a t ⊆ D.carrier) (hreg : Ioo a t ⊆ D.regular)
    (U : TopologicalSpace.Opens P) (hUcompact : IsCompact (closure (U : Set P)))
    {K : Set P} (hK : IsCompact K) (hKU : K ⊆ U)
    (order : ℕ) {eps : ℝ} (heps : 0 < eps) :
    ∃ eta beta : ℝ, 0 < eta ∧ 0 < beta ∧
      ∀ c : ℝ, ∀ hc : 0 < c, |c - Q| < eta →
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
        [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M],
      ∀ {D' : Analysis.TimeInterval.RealTimeInterval} (T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)), IsSolutionOn T D' →
      ∀ {b : ℝ}, b < -depth → Icc b 0 ⊆ D'.carrier → Ioo b 0 ⊆ D'.regular →
      ∀ F : PartialDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel P M ∞, (U : Set P) ⊆ F.source →
      DifferentialGeometry.Geometry.Neck.MetricComparisonOn (rescaledMetric S t c hc) T.metric F U
        (Icc (-depth) 0) order beta →
      Nonempty (DifferentialGeometry.Geometry.Neck.MetricComparisonOn (rescaledMetric S t Q hQ) T.metric F K
        (Icc (-depth) 0) order eps) := by
  let alpha := min (eps / 2) (Geometry.Metric.backgroundJetSmallness ThreeSpace order)
  have halpha : 0 < alpha := lt_min (by positivity) (Geometry.Metric.backgroundJetSmallness_pos _ _)
  have halphaeps : alpha ≤ eps / 2 := min_le_left _ _
  have halphasmall : alpha ≤ Geometry.Metric.backgroundJetSmallness ThreeSpace order := min_le_right _ _
  let B := Geometry.Metric.backgroundJetConstant ThreeSpace order * ((order : ℝ) + 1)
  have hBpos : 0 < B := mul_pos (Geometry.Metric.backgroundJetConstant_pos _ _) (by positivity)
  let beta := (eps / 2) / B
  have hbeta : 0 < beta := div_pos (by positivity) hBpos
  have herror : alpha + B * beta ≤ eps := by
    have hh : B * beta = eps / 2 := by
      dsimp only [beta]
      field_simp
    linarith
  have hleft : (a - t) * Q < -depth := by
    have hh := mul_lt_mul_of_pos_right hbuffer hQ
    simp only [sub_mul, div_mul_cancel₀ _ hQ.ne'] at hh
    nlinarith
  let start := ((a - t) * Q - depth) / 2
  have hstart : start < -depth := by dsimp only [start]; linarith
  have hstartQ : a < parabolicTime t Q start := by
    have hh : (a - t) * Q < start := by dsimp only [start]; linarith
    have hh' := (lt_div_iff₀ hQ).mpr hh
    change a < t + start / Q
    linarith
  have hat : a < t := hbuffer.trans (sub_lt_self _ (div_pos hdepth hQ))
  have ht : t ∈ D.carrier := hslab ⟨hat.le, le_rfl⟩
  have hvalid : ∀ᶠ c in 𝓝 Q, 0 < c ∧ a < parabolicTime t c start := by
    have hcont : ContinuousAt (fun c : ℝ => parabolicTime t c start) Q :=
      continuousAt_const.add (continuousAt_const.div continuousAt_id hQ.ne')
    filter_upwards [eventually_gt_nhds hQ, hcont.eventually (eventually_gt_nhds hstartQ)] with c hc hs
    exact ⟨hc, hs⟩
  have hnear := (eventually_rescaledMetric_comparison_on_compact S hS hdepth hQ hbuffer
    hslab hreg hUcompact order halpha).and hvalid
  obtain ⟨eta, heta, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨eta, beta, heta, hbeta, ?_⟩
  intro c hc hclose M _ _ _ _ _ D' T hT b hb hTdomain hTregular F hF C'
  obtain ⟨⟨_hc, ⟨C₀⟩⟩, _hc', hstartc⟩ := hball (by
    simpa only [Metric.mem_ball, Real.dist_eq] using hclose)
  let Phi := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.refl (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) P
  let C : DifferentialGeometry.Geometry.Neck.MetricComparisonOn (rescaledMetric S t Q hQ) (rescaledMetric S t c hc)
      Phi U (Icc (-depth) 0) order alpha :=
    C₀.mono subset_closure le_rfl le_rfl
  have hscaledDomain (R : ℝ) (hR : 0 < R) (hstartR : a < parabolicTime t R start) :
      Icc start 0 ⊆ (parabolicInterval D t R ht).carrier := by
    intro s hs
    apply hslab
    change a ≤ t + s / R ∧ t + s / R ≤ t
    have hlo := (div_le_div_iff_of_pos_right hR).mpr hs.1
    have hhi := div_nonpos_of_nonpos_of_nonneg hs.2 hR.le
    change a < t + start / R at hstartR
    constructor <;> linarith
  have hscaledRegular (R : ℝ) (hR : 0 < R) (hstartR : a < parabolicTime t R start) :
      Ioo start 0 ⊆ (parabolicInterval D t R ht).regular := by
    intro s hs
    apply hreg
    change a < t + s / R ∧ t + s / R < t
    have hlo := (div_lt_div_iff_of_pos_right hR).mpr hs.1
    have hhi := div_neg_of_neg_of_pos hs.2 hR
    change a < t + start / R at hstartR
    constructor <;> linarith
  let Sq := parabolicSolution S t Q hQ
  let Sc := parabolicSolution S t c hc
  have hSq : IsSolutionOn Sq (DifferentialGeometry.RicciFlow.parabolicInterval D t Q ht) := parabolicSolution_isSolutionOn S hS t Q hQ ht
  have hSc : IsSolutionOn Sc (DifferentialGeometry.RicciFlow.parabolicInterval D t c ht) := parabolicSolution_isSolutionOn S hS t c hc ht
  have hqDomain := hscaledDomain Q hQ hstartQ
  have hcDomain := hscaledDomain c hc hstartc
  have hqRegular := hscaledRegular Q hQ hstartQ
  have hcRegular := hscaledRegular c hc hstartc
  obtain ⟨Cfinal⟩ := DifferentialGeometry.Geometry.Neck.MetricComparisonOn.exists_trans_on_compact Phi F U
    (subset_univ _) hF (fun _ hy => hy) C C' le_rfl hbeta.le halpha halphasmall (by
      intro q s hs _hu y hy v
      exact (C.jet_contDiffOn_of_solutions Sq hSq Sc hSc hstart hstart
        (neg_lt_zero.mpr hdepth) hqDomain hqRegular hcDomain hcRegular q y hy v s hs).differentiableWithinAt (by simp)) (by
      intro q s hs z hz v
      obtain ⟨y, hy, rfl⟩ := hz
      exact (C'.jet_contDiffOn_of_solutions Sc hSc T hT hstart hb
        (neg_lt_zero.mpr hdepth) hcDomain hcRegular hTdomain hTregular q y hy v s hs).differentiableWithinAt (by simp)) hK hKU
  exact ⟨Cfinal.mono subset_rfl le_rfl herror⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
