module

public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.Local
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound
public import DifferentialGeometry.Geometry.Metric.Pullback.Local.Defs
public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

noncomputable section

open Bundle DifferentialGeometry
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space M] [T2Space N]

theorem metricRm04StdAt_of_pullback_on_opens
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (U : Opens M) (V : Opens N)
    (Φ : U ≃ₘ⟮I, I⟯ V)
    (heq : ∀ (y : U) (v w : TangentSpace I y),
      g.inner (y : M) v w = h.inner (Φ y : N)
        (mfderiv I I (Φ : U → V) y v) (mfderiv I I (Φ : U → V) y w))
    (x : U) (v w z u : TangentSpace I x) :
    metricRm04StandardAt g (x : M) v w z u =
      metricRm04StandardAt h (Φ x : N)
        (mfderiv I I (Φ : U → V) x v) (mfderiv I I (Φ : U → V) x w)
        (mfderiv I I (Φ : U → V) x z) (mfderiv I I (Φ : U → V) x u) := by
  have hm : g.restrictOpen U = DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (h.restrictOpen V) Φ := by
    apply SmoothRiemannianMetric.ext_inner
    intro y v w
    rw [SmoothRiemannianMetric.restrictOpen_inner, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    exact heq y v w
  have hr := metricRm04StandardAt_restrictOpen g U x v w z u
  rw [hm] at hr
  have hp := metricRm04StandardAt_pullback_localDiffeo h V U Φ x v w z u
  simpa only [mfderiv_subtype_val_apply] using hr.symm.trans hp


end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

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

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem metricScalarAt_eq_of_isometryOn_lift (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeModel z,
      g.inner (e z) (mfderiv ThreeModel ThreeModel e z v) (mfderiv ThreeModel ThreeModel e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) : metricScalarAt g (e z) = metricScalarAt h z := by
  have h1 := metricScalarAt_localPull h (Subtype.val : isoSource e → N)
    (isLocalDiffeomorph_subtype_val _) ⟨z, hz⟩
  have h2 := metricScalarAt_localPull g (fun q : isoSource e => e q)
    (isLocalDiffeomorph_isoSource e) ⟨z, hz⟩
  rw [localPull_isoSource_eq e hiso] at h1
  exact h2.symm.trans h1

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature.LocalIsometry

open _root_.Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Manifold.Background
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {N M : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
  [IsManifold ThreeModel ∞ N] [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric ThreeModel M} {h : SmoothRiemannianMetric ThreeModel N}

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem rmNormSq_eq_of_isometryOn (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeModel z,
      g.inner (e z) (mfderiv ThreeModel ThreeModel e z v) (mfderiv ThreeModel ThreeModel e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) :
    normSq0S g (e z) 4 (metricRm04At g (e z)) = normSq0S h z 4 (metricRm04At h z) := by
  have h1 := normSq0S_metricRm04At_localPullMetric h (Subtype.val : isoSource e → N)
    (isLocalDiffeomorph_subtype_val _) ⟨z, hz⟩
  have h2 := normSq0S_metricRm04At_localPullMetric g (fun q : isoSource e => e q)
    (isLocalDiffeomorph_isoSource e) ⟨z, hz⟩
  rw [localPull_isoSource_eq e hiso] at h1
  exact h2.symm.trans h1

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem metricRm04At_eq_of_isometryOn (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeModel z,
      g.inner (e z) (mfderiv ThreeModel ThreeModel e z v) (mfderiv ThreeModel ThreeModel e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) (u : Fin 4 → TangentSpace ThreeModel z) :
    metricRm04At g (e z) (fun i => mfderiv ThreeModel ThreeModel e z (u i)) = metricRm04At h z u := by
  have h1 := DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.metricRm04At_localPullMetric h
    (Subtype.val : isoSource e → N) (isLocalDiffeomorph_subtype_val _) ⟨z, hz⟩ u
  have h2 := DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.metricRm04At_localPullMetric g
    (fun q : isoSource e => e q) (isLocalDiffeomorph_isoSource e) ⟨z, hz⟩ u
  rw [localPull_isoSource_eq e hiso] at h1
  calc metricRm04At g (e z) (fun i => mfderiv ThreeModel ThreeModel e z (u i))
      = metricRm04At g (e z) (fun i => mfderiv ThreeModel ThreeModel (fun q : isoSource e => e q)
          (⟨z, hz⟩ : isoSource e) (u i)) := by
        congr 1
        funext i
        exact (mfderiv_isoSource e ⟨z, hz⟩ (u i)).symm
    _ = metricRm04At h z (fun i => mfderiv ThreeModel ThreeModel (Subtype.val : isoSource e → N)
          (⟨z, hz⟩ : isoSource e) (u i)) := h2.symm.trans h1
    _ = metricRm04At h z u := by
        congr 1
        funext i
        exact mfderiv_subtype_val_apply (isoSource e) ⟨z, hz⟩ (u i)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem mfderiv_metricScalarAt_eq_of_isometryOn (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeModel z,
      g.inner (e z) (mfderiv ThreeModel ThreeModel e z v) (mfderiv ThreeModel ThreeModel e z w) = h.inner z v w)
    {z : N} (hz : z ∈ e.source) (v : TangentSpace ThreeModel z) :
    (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) (e z) (mfderiv ThreeModel ThreeModel e z v)) =
      mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt h) z v := by
  let p : isoSource e := ⟨z, hz⟩
  have hfun : (fun q : isoSource e => metricScalarAt h q) =
      fun q : isoSource e => metricScalarAt g (e q) :=
    funext fun q => (metricScalarAt_eq_of_isometryOn_lift e hiso q.2).symm
  have hh : MDifferentiableAt ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt h) z :=
    (metricScalar_smooth h).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) (e z) :=
    (metricScalar_smooth g).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt ThreeModel ThreeModel (Subtype.val : isoSource e → N) p :=
    (isLocalDiffeomorph_subtype_val (isoSource e)).mdifferentiable (by decide) p
  have hphi : MDifferentiableAt ThreeModel ThreeModel (fun q : isoSource e => e q) p :=
    (isLocalDiffeomorph_isoSource e).mdifferentiable (by decide) p
  have h4 : mfderiv ThreeModel ThreeModel (Subtype.val : isoSource e → N) p v = v :=
    mfderiv_subtype_val_apply (I := ThreeModel) (isoSource e) p v
  have h5 : mfderiv ThreeModel ThreeModel (fun q : isoSource e => e q) p v = mfderiv ThreeModel ThreeModel e z v :=
    mfderiv_isoSource e p v
  have h0 : (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (fun q : isoSource e => metricScalarAt h q) p v) =
      (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (fun q : isoSource e => metricScalarAt g (e q)) p v) :=
    congrArg (fun f : isoSource e → ℝ => (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) f p v)) hfun
  have hA : (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (fun q : isoSource e => metricScalarAt h q) p v) =
      (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt h) z v) := by
    have hc := mfderiv_comp_apply p hh hval v
    rw [h4] at hc
    exact hc
  have hB : (show ℝ from
        mfderiv ThreeModel 𝓘(ℝ, ℝ) (fun q : isoSource e => metricScalarAt g (e q)) p v) =
      (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (metricScalarAt g) (e z) (mfderiv ThreeModel ThreeModel e z v)) := by
    have hc := mfderiv_comp_apply p hg hphi v
    rw [h5] at hc
    exact hc
  exact hB.symm.trans (h0.symm.trans hA)

omit [SigmaCompactSpace M] [SigmaCompactSpace N] in
theorem secLower_image_of_isometryOn (e : PartialDiffeomorph ThreeModel ThreeModel N M ∞)
    (hiso : ∀ z ∈ e.source, ∀ v w : TangentSpace ThreeModel z,
      g.inner (e z) (mfderiv ThreeModel ThreeModel e z v) (mfderiv ThreeModel ThreeModel e z w) = h.inner z v w)
    {K : ℝ} {V : Set N} (hV : V ⊆ e.source) (hsec : SecLower h K V) :
    SecLower g K (e '' V) := by
  rintro _ ⟨y, hy, rfl⟩ v' w'
  let L := (e.isLocalDiffeomorphAt ThreeModel ThreeModel ∞ (hV hy)).mfderivToContinuousLinearEquiv (by simp)
  have hL : ∀ u, L u = mfderiv ThreeModel ThreeModel e y u := fun u => rfl
  obtain ⟨v, rfl⟩ := L.surjective v'
  obtain ⟨w, rfl⟩ := L.surjective w'
  rw [hL, hL, hiso y (hV hy), hiso y (hV hy), hiso y (hV hy)]
  have hrm := metricRm04At_eq_of_isometryOn e hiso (hV hy) (fun i : Fin 4 => ![v, w, w, v] i)
  have hvec : (fun i : Fin 4 => mfderiv ThreeModel ThreeModel e y (![v, w, w, v] i)) =
      fun i : Fin 4 => ![mfderiv ThreeModel ThreeModel e y v, mfderiv ThreeModel ThreeModel e y w, mfderiv ThreeModel ThreeModel e y w,
        mfderiv ThreeModel ThreeModel e y v] i := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at hrm
  rw [hrm]
  exact hsec y hy v w

end DifferentialGeometry.Geometry.Curvature.LocalIsometry
