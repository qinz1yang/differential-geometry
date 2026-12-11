module

public import Mathlib.Topology.Compactness.LocallyCompact
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Continuity
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction
public import DifferentialGeometry.Geometry.Metric.Convergence.Time.Lipschitz
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorphRange
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Locality

public section

section

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Geometry.Metric.Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] [T2Space M] in
private theorem sigmaCompactSpace_open_subset_chart
    (I : ModelWithCorners ℝ E H) (U : TopologicalSpace.Opens M) (x : M)
    (hU : (U : Set M) ⊆ (chartAt H x).source) :
    SigmaCompactSpace U := by
  let _ : LocallyCompactSpace H := ModelWithCorners.locallyCompactSpace I
  let _ : SecondCountableTopology H := ModelWithCorners.secondCountableTopology I
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let e : U ≃ₜ ((chartAt H x) '' (U : Set M)) :=
    (chartAt H x).homeomorphOfImageSubsetSource (fun _ hy => hU hy) rfl
  let _ : SecondCountableTopology U := e.secondCountableTopology
  exact inferInstance

theorem metricCInfConvergenceOnCompacts_of_restrict_open_cover
    {ι : Type*} (U : ι → TopologicalSpace.Opens M)
    [∀ i, SigmaCompactSpace (U i)]
    (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (gSeq : ℕ → SmoothRiemannianMetric I M) (gInf gRef : SmoothRiemannianMetric I M)
    (hconv : ∀ i, MetricCInfConvergenceOnCompacts (I := I)
      (fun k => (gSeq k).restrictOpen (U i))
      (gInf.restrictOpen (U i)) (gRef.restrictOpen (U i))) :
    MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  choose i hi using hcover
  have hex : ∀ x : M, ∃ K : Set M, IsCompact K ∧ x ∈ interior K ∧
      K ⊆ (U (i x) : Set M) := fun x =>
    exists_compact_subset (U (i x)).isOpen (hi x)
  choose K hK hxK hKU using hex
  intro C hC p ε hε
  obtain ⟨s, hs⟩ := hC.elim_nhds_subcover' (fun x _ => interior (K x))
    (fun x _ => isOpen_interior.mem_nhds (hxK x))
  have hevent : ∀ᶠ k in atTop, ∀ x ∈ s, ∀ a ≤ p, ∀ y ∈ K x,
      metricDerivNorm (I := I) a (gSeq k) gInf gRef y < ε / 2 := by
    refine s.finite_toSet.eventually_all.mpr ?_
    intro x hx
    have hpre : IsCompact ((Subtype.val : U (i x) → M) ⁻¹' K x) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' (hK x)
        (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hKU x)
    obtain ⟨N, hN⟩ := hconv (i x) _ hpre p (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with k hk
    intro a ha y hy
    have hle := Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hpre ha
      ((gSeq k).restrictOpen (U (i x))) (gInf.restrictOpen (U (i x)))
      (gRef.restrictOpen (U (i x))) (x := (⟨y, hKU x hy⟩ : U (i x))) hy
    rw [DerivativeNorm.Restriction.metricDerivNorm_restrictOpen] at hle
    exact hle.trans_lt (hN k hk)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨N, fun k hk => ?_⟩
  apply lt_of_le_of_lt
    (Convergence.Time.metricDerivNormSupOn_le_of_forall C p (gSeq k) gInf gRef (ε / 2) (by positivity) ?_)
    (by linarith)
  intro a ha y hy
  obtain ⟨x, hx, hys⟩ := mem_iUnion₂.mp (hs hy)
  exact (hN k hk x hx a ha y (interior_subset hys)).le

theorem MetricCInfConvergenceOnCompacts.congr_of_eventuallyEqOn
    {G G' : ℕ → SmoothRiemannianMetric I M} {g r : SmoothRiemannianMetric I M}
    (h : MetricCInfConvergenceOnCompacts (I := I) G g r)
    (hseq : ∀ K : Set M, IsCompact K → ∀ᶠ k in atTop,
      ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧
        ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G k).inner x v w = (G' k).inner x v w) :
    MetricCInfConvergenceOnCompacts (I := I) G' g r := by
  intro K hK p ε hε
  obtain ⟨N, hN⟩ := h K hK p (ε / 2) (by positivity)
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (hseq K hK)
  refine ⟨max N N', fun k hk => ?_⟩
  obtain ⟨U, hU, hKU, hUeq⟩ := hN' k ((le_max_right N N').trans hk)
  have hnorm : ∀ a : ℕ, a ≤ p → ∀ x ∈ K,
      metricDerivNorm (I := I) a (G' k) g r x =
        metricDerivNorm (I := I) a (G k) g r x := by
    intro a _ x hx
    exact DerivativeNorm.metricDerivNorm_eq_of_metric_eventuallyEq a (G' k) (G k) g r x (by
      filter_upwards [hU.mem_nhds (hKU hx)] with y hy v w
      exact (hUeq y hy v w).symm)
  have hle : metricDerivNormSupOn (I := I) K p (G' k) g r ≤ ε / 2 := by
    apply Convergence.Time.metricDerivNormSupOn_le_of_forall (I := I) K p (G' k) g r (ε / 2) (by positivity)
    intro a ha x hx
    rw [hnorm a ha x hx]
    exact (Convergence.CovariantDerivative.derivNorm_le_sup (I := I) hK ha (G k) g r (x := x) hx).trans
      (hN k ((le_max_left N N').trans hk)).le
  exact hle.trans_lt (by linarith)

theorem metricCInfConvergenceOnCompacts_of_local_norm_convergence
    (gSeq : ℕ → SmoothRiemannianMetric I M) (gInf gRef : SmoothRiemannianMetric I M)
    (hloc : ∀ x : M, ∃ U : Set M, U ∈ 𝓝 x ∧
      ∀ p : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ a ≤ p, ∀ y ∈ U, metricDerivNorm (I := I) a (gSeq k) gInf gRef y < ε) :
    MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef := by
  classical
  choose U hU hconv using hloc
  choose V hVsub hVopen hxV using fun x => mem_nhds_iff.mp (hU x)
  let W : M → TopologicalSpace.Opens M := fun x =>
    ⟨V x ∩ (chartAt H x).source, (hVopen x).inter (chartAt H x).open_source⟩
  have hWcover : ∀ x : M, x ∈ W x := fun x => ⟨hxV x, mem_chart_source H x⟩
  have hWsub : ∀ x : M, (W x : Set M) ⊆ U x := fun x y hy => hVsub x hy.1
  have hWsigma : ∀ x : M, SigmaCompactSpace (W x) := fun x =>
    sigmaCompactSpace_open_subset_chart I (W x) x (fun y hy => hy.2)
  let _ : ∀ x : M, SigmaCompactSpace (W x) := hWsigma
  apply metricCInfConvergenceOnCompacts_of_restrict_open_cover W
    (fun x => ⟨x, hWcover x⟩) gSeq gInf gRef
  intro x C hC p ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv x p (ε / 2) (by positivity))
  refine ⟨N, fun k hk => ?_⟩
  have hle : metricDerivNormSupOn (I := I) C p
      ((gSeq k).restrictOpen (W x)) (gInf.restrictOpen (W x))
      (gRef.restrictOpen (W x)) ≤ ε / 2 := by
    apply Convergence.Time.metricDerivNormSupOn_le_of_forall (I := I) C p _ _ _ (ε / 2) (by positivity)
    intro a ha y hy
    have hlt := hN k hk a ha (y : M) (hWsub x y.2)
    rw [DerivativeNorm.Restriction.metricDerivNorm_restrictOpen (I := I) (gk := gSeq k) (gInf := gInf)
      (gRef := gRef) (U := W x) (a := a) (x := y)]
    exact hlt.le
  exact hle.trans_lt (by linarith)

end DifferentialGeometry.Geometry.Metric.Convergence

end

end

section

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Geometry.Metric.Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem metricCInfConvergenceOnCompacts_of_diffeomorph_open_cover
    {ι : Type*} (U : ι → TopologicalSpace.Opens M)
    [∀ i, SigmaCompactSpace (U i)]
    (hcover : ∀ x : M, ∃ i, x ∈ U i)
    {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)]
    (e : ∀ i, N i ≃ₘ⟮I, I⟯ U i)
    (gSeq : ℕ → SmoothRiemannianMetric I M) (gInf gRef : SmoothRiemannianMetric I M)
    (hconv : ∀ i, MetricCInfConvergenceOnCompacts (I := I)
      (fun k => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ((gSeq k).restrictOpen (U i)) (e i))
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (gInf.restrictOpen (U i)) (e i))
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (gRef.restrictOpen (U i)) (e i))) :
    MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef := by
  apply metricCInfConvergenceOnCompacts_of_restrict_open_cover U hcover gSeq gInf gRef
  intro i
  have h := Convergence.CovariantDerivative.metricCInf_pullback
    (fun k => DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric ((gSeq k).restrictOpen (U i)) (e i))
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (gInf.restrictOpen (U i)) (e i))
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (gRef.restrictOpen (U i)) (e i))
    (e i).symm (hconv i)
  simpa only [DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_trans, Diffeomorph.symm_trans_self,
    DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_refl] using h

end DifferentialGeometry.Geometry.Metric.Convergence

end

end

section

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem localPullMetric_eq_pullbackMetric_range
    {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I M) (f : N → M)
    (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Function.Injective f) :
    localPullMetric g f hf = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (g.restrictOpen hf.image)
      (Topology.diffeomorphRangeOfInjective hf hinj) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [localPullMetric_inner, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  have hd := DifferentialGeometry.mfderiv_subtypeVal_comp (I := I) (J := I)
    (Topology.diffeomorphRangeOfInjective hf hinj) x
  exact congrArg₂ (fun a b => g.inner (f x) a b)
    (DFunLike.congr_fun hd v) (DFunLike.congr_fun hd w)

namespace Geometry.Metric.Convergence

variable [CompleteSpace E]

theorem metricCInfConvergenceOnCompacts_of_injective_localDiffeomorph_cover
    {ι : Type*} {N : ι → Type*}
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)]
    [∀ i, IsManifold I ∞ (N i)] [∀ i, T2Space (N i)] [∀ i, SigmaCompactSpace (N i)]
    (f : ∀ i, N i → M) (hf : ∀ i, IsLocalDiffeomorph I I ∞ (f i))
    (hinj : ∀ i, Function.Injective (f i))
    (hcover : ∀ x : M, ∃ i y, f i y = x)
    (gSeq : ℕ → SmoothRiemannianMetric I M) (gInf gRef : SmoothRiemannianMetric I M)
    (hconv : ∀ i, MetricCInfConvergenceOnCompacts (I := I)
      (fun k => localPullMetric (gSeq k) (f i) (hf i))
      (localPullMetric gInf (f i) (hf i)) (localPullMetric gRef (f i) (hf i))) :
    MetricCInfConvergenceOnCompacts (I := I) gSeq gInf gRef := by
  let U : ι → TopologicalSpace.Opens M := fun i => (hf i).image
  let e := fun i => Topology.diffeomorphRangeOfInjective (hf i) (hinj i)
  let _ : ∀ i, SigmaCompactSpace (U i) := fun i =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_range (hf i).contMDiff.continuous)
  apply metricCInfConvergenceOnCompacts_of_diffeomorph_open_cover U
    (fun x => by obtain ⟨i, y, hy⟩ := hcover x; exact ⟨i, y, hy⟩)
    e gSeq gInf gRef
  intro i
  simpa only [localPullMetric_eq_pullbackMetric_range _ _ (hf i) (hinj i)] using hconv i

end Geometry.Metric.Convergence
end DifferentialGeometry

end

end

section

set_option autoImplicit false
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]

theorem tpw_of_window_compact {D : Type*} [TopologicalSpace D]
    (gX : SmoothRiemannianMetric 𝓘(ℝ, E) X) (gY : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
    {ι : D → X} (hι : _root_.Topology.IsOpenEmbedding ι) {φ : X → Y}
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (range ι)) {W₀ : Set X} {W₁ : Set Y}
    (hW : MapsTo φ (W₀ ∩ range ι) W₁) {KD : Set D} {c : ℝ}
    (hmet : ∀ p ∈ ι '' KD, ∀ w : TangentSpace 𝓘(ℝ, E) p,
      gY.inner (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) ≤
        c * gX.inner p w w) :
    IsOpen (ι '' interior KD) ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (ι '' interior KD) ∧
      MapsTo φ (ι '' interior KD ∩ W₀) W₁ ∧
      ∀ p ∈ ι '' interior KD, ∀ w : TangentSpace 𝓘(ℝ, E) p,
        gY.inner (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ p w) ≤
          c * gX.inner p w w :=
  ⟨hι.isOpenMap _ isOpen_interior, hφ.mono (image_subset_range _ _),
    fun _ hp => hW ⟨hp.2, image_subset_range _ _ hp.1⟩,
    fun p hp => hmet p (image_mono interior_subset hp)⟩

end DifferentialGeometry.Geometry

end

end
