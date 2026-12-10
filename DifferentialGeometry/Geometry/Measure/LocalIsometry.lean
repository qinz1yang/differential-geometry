module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
public import DifferentialGeometry.Geometry.Metric.Distance.LocalPullCompactness
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

@[expose] public section

noncomputable section

open Set Function TopologicalSpace Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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
local instance LocalIsometry.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace N := borel N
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
        exact (Equiv.apply_ofInjective_symm hinj ⟨z, hz⟩).symm) }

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
    Analysis.Integration.Measure.riemannianVolumeMeasure_image_of_partialIsometry g h Φ hmetricΦ hS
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
    isOpen_lt (Comparison.Distance.continuous_riemannianEDist g x) continuous_const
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
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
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
    (isOpen_lt (Comparison.Distance.continuous_riemannianEDist _ p) continuous_const).measurableSet
  rw [riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (localPullMetric g f hf) g f hf hinj (localPullMetric_inner g f hf) hmeas]
  rw [Metric.image_riemannianBallOf_localPullMetric g f hf hinj p hr hrR hcpt]

end DifferentialGeometry.Geometry.Measure

namespace DifferentialGeometry.Geometry.Measure.LocalIsometry

open _root_.Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Manifold.Background

variable {N M : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric ThreeModel M} {h : SmoothRiemannianMetric ThreeModel N}

private def isoSource (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞) : TopologicalSpace.Opens N :=
  ⟨e.source, e.open_source⟩

omit [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold ThreeModel ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem isLocalDiffeomorph_isoSource (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞) :
    IsLocalDiffeomorph ThreeModel ThreeModel ∞ (fun p : isoSource e => e p) := fun p =>
  IsLocalDiffeomorphAt.comp (K := ThreeModel) (P := M) (isLocalDiffeomorph_subtype_val (isoSource e) p)
    (e.isLocalDiffeomorphAt ThreeModel ThreeModel ∞ p.2)

omit [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold ThreeModel ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem mfderiv_isoSource (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞) (p : isoSource e)
    (v : TangentSpace ThreeModel p) :
    mfderiv ThreeModel ThreeModel (fun q : isoSource e => e q) p v = mfderiv ThreeModel ThreeModel e p v := by
  have he : MDifferentiableAt ThreeModel ThreeModel e (p : N) := e.mdifferentiableAt (by decide) p.2
  have hv : MDifferentiableAt ThreeModel ThreeModel (Subtype.val : isoSource e → N) p :=
    (isLocalDiffeomorph_subtype_val (isoSource e)).mdifferentiable (by decide) p
  have hc : mfderiv ThreeModel ThreeModel (fun q : isoSource e => e q) p =
      (mfderiv ThreeModel ThreeModel e p).comp (mfderiv ThreeModel ThreeModel (Subtype.val : isoSource e → N) p) :=
    mfderiv_comp p he hv
  rw [hc, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]

omit [T2Space M] [SigmaCompactSpace M] [SigmaCompactSpace N] in
private theorem localPull_isoSource_eq (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeModel z,
      g.inner (e z) (mfderiv ThreeModel ThreeModel e z v) (mfderiv ThreeModel ThreeModel e z w) = h.inner z v w) :
    localPullMetric h (Subtype.val : isoSource e → N) (isLocalDiffeomorph_subtype_val _) =
      localPullMetric g (fun q : isoSource e => e q) (isLocalDiffeomorph_isoSource e) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [localPullMetric_inner, localPullMetric_inner, mfderiv_isoSource, mfderiv_isoSource,
    mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
  exact (hiso p p.2 v w).symm

omit [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M] [IsManifold ThreeModel ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
private theorem injective_isoSource (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞) :
    Function.Injective (fun q : isoSource e => e q) := fun p q hpq =>
  Subtype.ext (by
    have h := congrArg e.invFun hpq
    rwa [e.left_inv' p.2, e.left_inv' q.2] at h)

theorem riemannianVolumeMeasure_image_eq_of_isometryOn (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeModel z,
      g.inner (e z) (mfderiv ThreeModel ThreeModel e z v) (mfderiv ThreeModel ThreeModel e z w) = h.inner z v w)
    {A : Set N} (hA : A ⊆ e.source) (hAc : IsClosed A) :
    riemannianVolumeMeasure ThreeModel M g (e '' A) = riemannianVolumeMeasure ThreeModel N h A := by
  let S := isoSource e
  have : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen ThreeModel S.isOpen)
  let _ : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  let B : Set S := Subtype.val ⁻¹' A
  have hB : MeasurableSet B := (hAc.preimage continuous_subtype_val).measurableSet
  have h1 := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (localPullMetric h (Subtype.val : S → N) (isLocalDiffeomorph_subtype_val S)) h
    (Subtype.val : S → N) (isLocalDiffeomorph_subtype_val S) Subtype.val_injective
    (fun p v w => localPullMetric_inner h _ _ p v w) hB
  have h2 := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
    (localPullMetric g (fun q : S => e q) (isLocalDiffeomorph_isoSource e)) g
    (fun q : S => e q) (isLocalDiffeomorph_isoSource e) (injective_isoSource e)
    (fun p v w => localPullMetric_inner g _ _ p v w) hB
  rw [localPull_isoSource_eq e hiso] at h1
  have hvalB : Subtype.val '' B = A := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hy
      exact ⟨⟨y, hA hy⟩, hy, rfl⟩
  have heB : (fun q : S => e q) '' B = e '' A := by
    rw [← hvalB, image_image]
  rw [← heB, ← h2, h1, hvalB]

end DifferentialGeometry.Geometry.Measure.LocalIsometry
