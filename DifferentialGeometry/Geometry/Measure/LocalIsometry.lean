import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import DifferentialGeometry.Geometry.Metric.Distance.LocalPullCompactness
import DifferentialGeometry.Geometry.Metric.OpenEmbeddingPullback
import DifferentialGeometry.Topology.SigmaCompactOpen

noncomputable section

open Set Function TopologicalSpace Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Measure

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance (U : Opens N) : MeasurableSpace U := borel U
private local instance (U : Opens N) : BorelSpace U := ⟨rfl⟩

private noncomputable def partialDiffeomorphOfInjectiveLocalDiffeomorph
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    (hM : Nonempty M) : PartialDiffeomorph I J M N 1 :=
  let inv : N → M := @Function.invFun M N hM f
  { toPartialEquiv :=
      { toFun := f
        invFun := inv
        source := univ
        target := range f
        map_source' := by
          intro x _
          exact mem_range_self x
        map_target' := by
          intro y _
          exact mem_univ y
        left_inv' := by
          intro x _
          exact @Function.leftInverse_invFun M N hM f hinj x
        right_inv' := by
          intro y hy
          exact @Function.invFun_eq M N hM f y hy }
    open_source := isOpen_univ
    open_target := hf.isOpen_range
    contMDiffOn_toFun x _ := (hf.contMDiff x).of_le (by norm_num)
    contMDiffOn_invFun y hy := by
      classical
      let e : M ≃ₘ⟮I, J⟯ hf.image := diffeomorphOntoImage f hf hinj
      let base : N → N := fun z => if z ∈ (hf.image : Set N) then z else y
      have hbase : ∀ z, base z ∈ (hf.image : Set N) := by
        intro z
        by_cases hz : z ∈ (hf.image : Set N)
        · change (if z ∈ (hf.image : Set N) then z else y) ∈ (hf.image : Set N)
          rw [ite_eq_left hz]
          exact hz
        · change (if z ∈ (hf.image : Set N) then z else y) ∈ (hf.image : Set N)
          rw [ite_eq_right hz]
          exact hy
      let g : N → hf.image := fun z => ⟨base z, hbase z⟩
      have hg : ContMDiffAt J J ∞ g y := by
        refine DifferentialGeometry.codRestr_contMDiffAt (V := hf.image) hbase ?_
        refine contMDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [hf.image.isOpen.mem_nhds (show y ∈ (hf.image : Set N) from hy)]
          with z hz
        change (if z ∈ (hf.image : Set N) then z else y) = z
        rw [ite_eq_left hz]
      have hgy : g y = ⟨y, hy⟩ := by
        apply Subtype.ext
        change (if y ∈ (hf.image : Set N) then y else y) = y
        rw [ite_eq_left (show y ∈ (hf.image : Set N) from hy)]
      have hcomp : ContMDiffAt J I ∞ (fun z => e.symm (g z)) y :=
        (e.symm.contMDiff ⟨y, hy⟩).comp_of_eq hg hgy
      have hcomp1 : ContMDiffAt J I 1 (fun z => e.symm (g z)) y :=
        hcomp.of_le (by simp)
      refine (hcomp1.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hf.image.isOpen.mem_nhds (show y ∈ (hf.image : Set N) from hy)]
        with z hz
      have hgz : g z = ⟨z, hz⟩ := by
        apply Subtype.ext
        change (if z ∈ (hf.image : Set N) then z else y) = z
        rw [ite_eq_left hz]
      rw [hgz]
      exact hinj (by
        rw [@Function.invFun_eq M N hM f z hz]
        exact (diffeomorphOntoImage_symm_apply f hf hinj ⟨z, hz⟩).symm) }

theorem riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    {S : Set M} (hS : MeasurableSet S) :
    riemannianVolumeMeasure I M g S = riemannianVolumeMeasure J N h (f '' S) := by
  have hJ : J.Boundaryless := ‹J.Boundaryless›
  rcases isEmpty_or_nonempty M with hM | hM
  · have hSempty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ => hM.false x
    simp [hSempty]
  let Φ := partialDiffeomorphOfInjectiveLocalDiffeomorph (I := I) (J := J) f hf hinj hM
  have hmetricΦ : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      g.inner x v w =
        h.inner (Φ x) (mfderiv I J (Φ : M → N) x v) (mfderiv I J (Φ : M → N) x w) := by
    intro x _ v w
    exact hmetric x v w
  simpa [Φ, partialDiffeomorphOfInjectiveLocalDiffeomorph] using
    riemannianVolumeMeasure_image_of_partialIsometry g h Φ hmetricΦ hS
      (by intro x _; exact mem_univ x)

theorem riemannianVolumeMeasure_map_of_injective_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w)) :
    Measure.map f (riemannianVolumeMeasure I M g) =
      (riemannianVolumeMeasure J N h).restrict (range f) := by
  have hfmeas := hf.contMDiff.continuous.measurable
  ext S hS
  rw [Measure.map_apply hfmeas hS, Measure.restrict_apply hS,
    riemannianVolumeMeasure_image_eq_of_injective_local_isometry
      g h f hf hinj hmetric (hfmeas hS), image_preimage_eq_inter_range]

theorem riemannianVolumeMeasure_map_restrict_of_injective_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (S : Set M) :
    Measure.map f ((riemannianVolumeMeasure I M g).restrict S) =
      (riemannianVolumeMeasure J N h).restrict (f '' S) := by
  have hopen : _root_.Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  have hemb := hopen.measurableEmbedding
  conv_lhs => rw [← hinj.preimage_image S]
  rw [← hemb.restrict_map,
    riemannianVolumeMeasure_map_of_injective_local_isometry g h f hf hinj hmetric,
    Measure.restrict_restrict_of_subset (image_subset_range _ _)]

theorem setLIntegral_image_of_injective_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (S : Set M) (u : N → ℝ≥0∞) :
    ∫⁻ y in f '' S, u y ∂riemannianVolumeMeasure J N h =
      ∫⁻ x in S, u (f x) ∂riemannianVolumeMeasure I M g := by
  have hopen : _root_.Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj hf.isOpenMap
  rw [← riemannianVolumeMeasure_map_restrict_of_injective_local_isometry
    g h f hf hinj hmetric S]
  exact hopen.measurableEmbedding.lintegral_map u

theorem riemannianVolumeMeasure_ball_le_of_injective_local_isometry
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (f : M → N) (hf : IsLocalDiffeomorph I J ∞ f) (hinj : Injective f)
    (hmetric : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (x : M) (r : ℝ) :
    riemannianVolumeMeasure I M g (riemannianBallOf g x r) ≤
      riemannianVolumeMeasure J N h (riemannianBallOf h (f x) r) := by
  have hopen : IsOpen (riemannianBallOf g x r) :=
    isOpen_lt (Riemannian.continuous_riemannianEDist g x) continuous_const
  rw [riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    g h f hf hinj hmetric hopen.measurableSet]
  apply measure_mono
  rintro _ ⟨y, hy, rfl⟩
  have hd := edistOf_le_of_quad_of_localDiffeomorph g h f hf zero_lt_one
    (fun z v => by rw [one_mul, hmetric z v v]) x y
  simp only [Real.sqrt_one, ENNReal.ofReal_one, one_mul] at hd
  exact hd.trans_lt hy

end DifferentialGeometry.Geometry.Measure

end

noncomputable section
open Set Manifold MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Measure

universe u
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

theorem riemannianVolumeMeasure_ball_eq_of_localPullMetric
    (g : SmoothRiemannianMetric I N) (f : M → N)
    (hf : IsLocalDiffeomorph I I ∞ f) (hinj : Function.Injective f)
    (p : M) {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    (hcpt : IsCompact (riemannianClosedBallOf (localPullMetric g f hf) p R)) :
    riemannianVolumeMeasure I M (localPullMetric g f hf)
        (riemannianBallOf (localPullMetric g f hf) p r) =
      riemannianVolumeMeasure I N g (riemannianBallOf g (f p) r) := by
  have hmeas : MeasurableSet (riemannianBallOf (localPullMetric g f hf) p r) :=
    (isOpen_lt (Riemannian.continuous_riemannianEDist _ p) continuous_const).measurableSet
  rw [riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (localPullMetric g f hf) g f hf hinj (localPullMetric_inner g f hf) hmeas]
  rw [Metric.image_riemannianBallOf_localPullMetric g f hf hinj p hr hrR hcpt]

end DifferentialGeometry.Geometry.Measure
