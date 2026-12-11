module

public import DifferentialGeometry.Analysis.Integration.Measure.NullImage
public import DifferentialGeometry.Geometry.Measure.LocalIsometry
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function MeasureTheory Manifold
open DifferentialGeometry DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Boundary.Model
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

variable {E H H' H'' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E H')
  (L : ModelWithCorners ℝ E H'')
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  [TopologicalSpace P] [ChartedSpace H'' P] [IsManifold L ∞ P]
  [T2Space P] [SigmaCompactSpace P]
  [HasSmoothBoundary E H I] [J.Boundaryless] [L.Boundaryless]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : MeasurableSpace P := borel P
private local instance : BorelSpace P := ⟨rfl⟩

omit [T2Space M] in
private theorem volume_image_boundary_eq_zero_of_contMDiff
    (h : SmoothRiemannianMetric J N) (phi : M → N) (hphi : ContMDiff I J ∞ phi) :
    riemannianVolumeMeasure J N h (phi '' (I.boundary M)) = 0 :=
  Analysis.Integration.Measure.riemannianVolumeMeasure_image_boundary_eq_zero_of_modelHaar_frontier_eq_zero h
    (hphi.mdifferentiable (by simp)) Analysis.Integration.Measure.modelHaar_frontier_range_eq_zero

theorem volume_range_eq_of_isometric_embeddings
    (h : SmoothRiemannianMetric J N) (k : SmoothRiemannianMetric L P)
    (phi : M → N) (psi : M → P)
    (hphi : ContMDiff I J ∞ phi) (hpsi : ContMDiff I L ∞ psi)
    (hphi_inj : Function.Injective phi) (hpsi_inj : Function.Injective psi)
    (hphi_mfderiv : ∀ x : M, I.IsInteriorPoint x →
      Function.Injective (mfderiv I J phi x))
    (hpsi_mfderiv : ∀ x : M, I.IsInteriorPoint x →
      Function.Injective (mfderiv I L psi x))
    (hiso : ∀ x : M, I.IsInteriorPoint x → ∀ v w : TangentSpace I x,
      h.inner (phi x) (mfderiv I J phi x v) (mfderiv I J phi x w) =
        k.inner (psi x) (mfderiv I L psi x v) (mfderiv I L psi x w)) :
    riemannianVolumeMeasure J N h (Set.range phi) =
      riemannianVolumeMeasure L P k (Set.range psi) := by
  classical
  let U : TopologicalSpace.Opens M := Manifold.intrinsicInterior I ∞ (by simp)
  have : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  have : BoundarylessManifold I U := Manifold.boundarylessManifold_intrinsicInterior I ∞ (by simp)
  let : ChartedSpace E U := Manifold.interiorChartedSpace I ∞ (M := U)
  let : IsManifold 𝓘(ℝ, E) ∞ U := Manifold.interiorIsManifold I ∞ (M := U)
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let f : U → N := fun x => phi x
  let g : U → P := fun x => psi x
  have hf : ContMDiff 𝓘(ℝ, E) J ∞ f :=
    hphi.comp (Manifold.contMDiff_intrinsicInterior_val I ∞ (by simp))
  have hg : ContMDiff 𝓘(ℝ, E) L ∞ g :=
    hpsi.comp (Manifold.contMDiff_intrinsicInterior_val I ∞ (by simp))
  have hf_inj : Function.Injective f := fun x y hxy => Subtype.ext (hphi_inj hxy)
  have hg_inj : Function.Injective g := fun x y hxy => Subtype.ext (hpsi_inj hxy)
  have hval_loc : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (Subtype.val : U → M) := by
    have h1 : IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) :=
      isLocalDiffeomorph_subtype_val (I := I) U
    have he : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞
        (Manifold.interiorAtlasDiffeomorph I ∞ (M := U)).symm :=
      (Manifold.interiorAtlasDiffeomorph I ∞ (M := U)).symm.isLocalDiffeomorph
    have hcomp := isLocalDiffeomorph_comp (f := (Manifold.interiorAtlasDiffeomorph I ∞
      (M := U)).symm) (g := (Subtype.val : U → M)) h1 he
    convert hcomp using 1
    funext x
    exact congrArg (fun y : U => (y : M))
      (Manifold.interiorAtlasDiffeomorph_symm_apply I ∞ x).symm
  have hf_mfderiv : ∀ x : U, Function.Injective (mfderiv 𝓘(ℝ, E) J f x) := by
    intro x
    have hx : I.IsInteriorPoint (x : M) := x.property
    have hcomp : mfderiv 𝓘(ℝ, E) J f x =
        (mfderiv I J phi (x : M)).comp (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x) := by
      exact mfderiv_comp x (hphi.mdifferentiableAt (by simp))
        ((hval_loc x).mdifferentiableAt (by simp))
    rw [hcomp]
    exact (hphi_mfderiv (x : M) hx).comp
      ((hval_loc x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hg_mfderiv : ∀ x : U, Function.Injective (mfderiv 𝓘(ℝ, E) L g x) := by
    intro x
    have hx : I.IsInteriorPoint (x : M) := x.property
    have hcomp : mfderiv 𝓘(ℝ, E) L g x =
        (mfderiv I L psi (x : M)).comp (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x) := by
      exact mfderiv_comp x (hpsi.mdifferentiableAt (by simp))
        ((hval_loc x).mdifferentiableAt (by simp))
    rw [hcomp]
    exact (hpsi_mfderiv (x : M) hx).comp
      ((hval_loc x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hf_loc : IsLocalDiffeomorph 𝓘(ℝ, E) J ∞ f :=
    isLocalDiffeomorph_of_injective_mfderiv f hf hf_mfderiv rfl
  have hg_loc : IsLocalDiffeomorph 𝓘(ℝ, E) L ∞ g :=
    isLocalDiffeomorph_of_injective_mfderiv g hg hg_mfderiv rfl
  let hU : SmoothRiemannianMetric 𝓘(ℝ, E) U :=
    h.pullbackOfImmersion (I := 𝓘(ℝ, E)) f hf hf_mfderiv
  let kU : SmoothRiemannianMetric 𝓘(ℝ, E) U :=
    k.pullbackOfImmersion (I := 𝓘(ℝ, E)) g hg hg_mfderiv
  have hU_eq : hU = kU := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have hcompf : mfderiv 𝓘(ℝ, E) J f x =
        (mfderiv I J phi (x : M)).comp (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x) := by
      exact mfderiv_comp x (hphi.mdifferentiableAt (by simp))
        ((hval_loc x).mdifferentiableAt (by simp))
    have hcompg : mfderiv 𝓘(ℝ, E) L g x =
        (mfderiv I L psi (x : M)).comp (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) x) := by
      exact mfderiv_comp x (hpsi.mdifferentiableAt (by simp))
        ((hval_loc x).mdifferentiableAt (by simp))
    rw [show hU.inner x v w = h.inner (f x) (mfderiv 𝓘(ℝ, E) J f x v)
        (mfderiv 𝓘(ℝ, E) J f x w) from
      SmoothRiemannianMetric.pullbackOfImmersion_inner h f hf hf_mfderiv x v w,
      show kU.inner x v w = k.inner (g x) (mfderiv 𝓘(ℝ, E) L g x v)
        (mfderiv 𝓘(ℝ, E) L g x w) from
      SmoothRiemannianMetric.pullbackOfImmersion_inner k g hg hg_mfderiv x v w,
      hcompf, hcompg]
    exact hiso (x : M) x.property _ _
  have hU_vol : riemannianVolumeMeasure 𝓘(ℝ, E) U hU Set.univ =
      riemannianVolumeMeasure J N h (f '' Set.univ) :=
    riemannianVolumeMeasure_image_eq_of_injective_local_isometry hU h f hf_loc hf_inj
      (fun x v w => SmoothRiemannianMetric.pullbackOfImmersion_inner
        h f hf hf_mfderiv x v w) MeasurableSet.univ
  have hV_vol : riemannianVolumeMeasure 𝓘(ℝ, E) U kU Set.univ =
      riemannianVolumeMeasure L P k (g '' Set.univ) :=
    riemannianVolumeMeasure_image_eq_of_injective_local_isometry kU k g hg_loc hg_inj
      (fun x v w => SmoothRiemannianMetric.pullbackOfImmersion_inner
        k g hg hg_mfderiv x v w) MeasurableSet.univ
  have hcoverN (q : M → N) : Set.range q =
      q '' (I.interior M) ∪ q '' (I.boundary M) := by
    rw [← image_union, ModelWithCorners.interior_union_boundary_eq_univ, image_univ]
  have hcoverP (q : M → P) : Set.range q =
      q '' (I.interior M) ∪ q '' (I.boundary M) := by
    rw [← image_union, ModelWithCorners.interior_union_boundary_eq_univ, image_univ]
  have hnullN : riemannianVolumeMeasure J N h (phi '' (I.boundary M)) = 0 :=
    volume_image_boundary_eq_zero_of_contMDiff (I := I) (J := J) (M := M) (N := N) h phi hphi
  have hnullP : riemannianVolumeMeasure L P k (psi '' (I.boundary M)) = 0 :=
    volume_image_boundary_eq_zero_of_contMDiff (I := I) (J := L) (M := M) (N := P) k psi hpsi
  have hrangeN : riemannianVolumeMeasure J N h (Set.range phi) =
      riemannianVolumeMeasure J N h (phi '' (U : Set M)) := by
    apply le_antisymm
    · calc
        riemannianVolumeMeasure J N h (Set.range phi) =
            riemannianVolumeMeasure J N h (phi '' (I.interior M) ∪ phi '' (I.boundary M)) := by
          rw [hcoverN]
        _ ≤ riemannianVolumeMeasure J N h (phi '' (I.interior M)) +
            riemannianVolumeMeasure J N h (phi '' (I.boundary M)) := measure_union_le _ _
        _ = riemannianVolumeMeasure J N h (phi '' (I.interior M)) := by rw [hnullN, add_zero]
    · exact measure_mono (image_subset_range _ _)
  have hrangeP : riemannianVolumeMeasure L P k (Set.range psi) =
      riemannianVolumeMeasure L P k (psi '' (U : Set M)) := by
    apply le_antisymm
    · calc
        riemannianVolumeMeasure L P k (Set.range psi) =
            riemannianVolumeMeasure L P k (psi '' (I.interior M) ∪ psi '' (I.boundary M)) := by
          rw [hcoverP]
        _ ≤ riemannianVolumeMeasure L P k (psi '' (I.interior M)) +
            riemannianVolumeMeasure L P k (psi '' (I.boundary M)) := measure_union_le _ _
        _ = riemannianVolumeMeasure L P k (psi '' (I.interior M)) := by rw [hnullP, add_zero]
    · exact measure_mono (image_subset_range _ _)
  have himageN : f '' Set.univ = phi '' (U : Set M) := by
    rw [image_univ]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have himageP : g '' Set.univ = psi '' (U : Set M) := by
    rw [image_univ]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  calc
    riemannianVolumeMeasure J N h (Set.range phi) =
        riemannianVolumeMeasure J N h (phi '' (U : Set M)) := hrangeN
    _ = riemannianVolumeMeasure J N h (f '' Set.univ) := by rw [himageN]
    _ = riemannianVolumeMeasure 𝓘(ℝ, E) U hU Set.univ := hU_vol.symm
    _ = riemannianVolumeMeasure 𝓘(ℝ, E) U kU Set.univ := by rw [hU_eq]
    _ = riemannianVolumeMeasure L P k (g '' Set.univ) := hV_vol
    _ = riemannianVolumeMeasure L P k (psi '' (U : Set M)) := by rw [himageP]
    _ = riemannianVolumeMeasure L P k (Set.range psi) := hrangeP.symm

end DifferentialGeometry
