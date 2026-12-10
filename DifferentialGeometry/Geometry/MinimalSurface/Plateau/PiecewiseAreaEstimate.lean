/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Convex.Measure
public import DifferentialGeometry.Geometry.Measure.Area.PiecewiseAffine
public import DifferentialGeometry.Analysis.Calculus.Lipschitz.PiecewiseLipschitz
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.FlatLensCollapse
public import DifferentialGeometry.Analysis.Calculus.Inverse.LocalBiLipschitz
public import DifferentialGeometry.Analysis.Integration.Measure.ConvexNullFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.NullSkeleton

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric MeasureTheory Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology ContDiff NNReal ENNReal Manifold

namespace DifferentialGeometry.Geometry

section Analysis

theorem exists_nhds_lower_bound_of_hasStrictFDerivAt {α : ℂ → ℂ} {f' : ℂ →L[ℝ] ℂ} {x : ℂ}
    (hα : HasStrictFDerivAt α f' x) (hinj : Function.Injective f') :
    ∃ W ∈ 𝓝 x, ∃ L : ℝ≥0, ∀ y ∈ W, ∀ z ∈ W,
      edist y z ≤ (L : ℝ≥0∞) * edist (α y) (α z) :=
  DifferentialGeometry.Analysis.HasStrictFDerivAt.exists_antilipschitzOnWith hα hinj

end Analysis

section Prepared

universe u

def openFace (s : Finset ℂ) : Set ℂ := interior (convexHull ℝ (s : Set ℂ)) \ (s : Set ℂ)

def preparedOpenFaces (T : _root_.Geometry.SimplicialComplex ℝ ℂ) : Set ℂ :=
  ⋃ s ∈ {s : Finset ℂ | s ∈ T.faces ∧ s.card = 3}, openFace s

theorem preparedOpenFaces_eq_openFaces (T : _root_.Geometry.SimplicialComplex ℝ ℂ) :
    preparedOpenFaces T = _root_.Geometry.SimplicialComplex.openFaces T 2 := by
  rw [_root_.Geometry.SimplicialComplex.openFaces_eq_iUnion_openFace T
    (by rw [Complex.finrank_real_complex]) (by norm_num)]
  rfl

theorem openFace_subset_preparedOpenFaces {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    {s : Finset ℂ} (hs : s ∈ T.faces) (hc : s.card = 3) :
    openFace s ⊆ preparedOpenFaces T := by
  rw [preparedOpenFaces_eq_openFaces]
  exact _root_.Geometry.SimplicialComplex.openFace_subset_openFaces hs hc
    (by rw [Complex.finrank_real_complex]) (by norm_num)

theorem isOpen_openFace (s : Finset ℂ) : IsOpen (openFace s) :=
  _root_.Geometry.SimplicialComplex.isOpen_openFace s

theorem isOpen_preparedOpenFaces (T : _root_.Geometry.SimplicialComplex ℝ ℂ) :
    IsOpen (preparedOpenFaces T) := by
  rw [preparedOpenFaces_eq_openFaces]
  exact _root_.Geometry.SimplicialComplex.isOpen_openFaces T
    (by rw [Complex.finrank_real_complex]) (by norm_num)

theorem openFace_subset_space {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {s : Finset ℂ}
    (hs : s ∈ T.faces) : openFace s ⊆ T.space :=
  _root_.Geometry.SimplicialComplex.openFace_subset_space hs

theorem preparedOpenFaces_subset_space (T : _root_.Geometry.SimplicialComplex ℝ ℂ) :
    preparedOpenFaces T ⊆ T.space := by
  rw [preparedOpenFaces_eq_openFaces]
  exact _root_.Geometry.SimplicialComplex.openFaces_subset_space T 2

theorem isBounded_space {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    (hfin : T.faces.Finite) : Bornology.IsBounded T.space :=
  (Bornology.isBounded_biUnion hfin).2 fun s _ =>
    (s.finite_toSet.isCompact_convexHull ℝ).isBounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem prepared_localBiLip {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    {x : ℂ} (hx : x ∈ preparedOpenFaces T) :
    ∃ W ∈ 𝓝 x, ∃ L : ℝ≥0, ∀ y ∈ W, ∀ z ∈ W,
      edist y z ≤ (L : ℝ≥0∞) * edist (α y) (α z) := by
  obtain ⟨s, ⟨hs, hc⟩, hxs⟩ := mem_iUnion₂.mp hx
  have hopen : openFace s ∈ 𝓝 x := (isOpen_openFace s).mem_nhds hxs
  have hnhd : convexHull ℝ (s : Set ℂ) \ (s : Set ℂ) ∈ 𝓝 x :=
    Filter.mem_of_superset hopen fun y hy => ⟨interior_subset hy.1, hy.2⟩
  have hhull : convexHull ℝ (s : Set ℂ) ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hxs.1
  have hcd : ContDiffAt ℝ ∞ α x := (hprep.alpha_smooth s hs hc).contDiffAt hnhd
  have hrank := hprep.alpha_rank s hs hc x ⟨interior_subset hxs.1, hxs.2⟩
  rw [fderivWithin_of_mem_nhds hhull] at hrank
  exact DifferentialGeometry.Analysis.HasStrictFDerivAt.exists_antilipschitzOnWith
    (hcd.hasStrictFDerivAt_fderiv (by simp)) hrank

variable [T3Space M]

theorem prepared_area_precomp_of_subset (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    {U : Set ℂ} (hU : IsOpen U) (hUF : U ⊆ preparedOpenFaces T) :
    riemannianArea g (u ∘ α) U = riemannianArea g u (α '' U) := by
  obtain ⟨K, hK⟩ := hprep.alpha_lip
  have hUS : U ⊆ T.space := hUF.trans (preparedOpenFaces_subset_space T)
  exact area_precomp_of_local_bilipschitz_exhaustion g hu hU
    ((isBounded_space hprep.faces_finite).subset hUS) (hK.mono hUS)
    (hprep.alpha_bij.injOn.mono hUS) fun x hx => prepared_localBiLip hprep (hUF hx)

theorem prepared_area_precomp (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    riemannianArea g (u ∘ α) (preparedOpenFaces T) =
      riemannianArea g u (α '' preparedOpenFaces T) :=
  prepared_area_precomp_of_subset g hprep hu (isOpen_preparedOpenFaces T) subset_rfl

theorem volume_space_diff_openFaces {T : _root_.Geometry.SimplicialComplex ℝ ℂ}
    (hfin : T.faces.Finite) (hpure : ∀ s ∈ T.faces, ∃ s' ∈ T.faces, s'.card = 3 ∧ s ⊆ s') :
    volume (T.space \ preparedOpenFaces T) = 0 := by
  rw [preparedOpenFaces_eq_openFaces]
  exact _root_.Geometry.SimplicialComplex.volume_space_sdiff_iUnion_openFace_eq_zero volume T 2
    hfin hpure

theorem prepared_area_precomp_space (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    (hpure : ∀ s ∈ T.faces, ∃ s' ∈ T.faces, s'.card = 3 ∧ s ⊆ s')
    {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    riemannianArea g (u ∘ α) T.space = riemannianArea g u (closedBall 0 1) := by
  obtain ⟨K, hK⟩ := hprep.alpha_lip
  have := area_precomp_of_local_bilipschitz_null g hu (isOpen_preparedOpenFaces T)
    (preparedOpenFaces_subset_space T)
    (volume_space_diff_openFaces hprep.faces_finite hpure)
    (isBounded_space hprep.faces_finite) hK
    (hprep.alpha_bij.injOn.mono (preparedOpenFaces_subset_space T))
    fun x hx => prepared_localBiLip hprep hx
  rwa [hprep.alpha_bij.image_eq] at this

end Prepared

section Caps

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem iUnion_interior_ae_eq_of_convex {ι : Type*} [Finite ι] (q : ι → Set ℂ)
    (hqc : ∀ i, Convex ℝ (q i)) : (⋃ i, interior (q i)) =ᵐ[volume] ⋃ i, q i :=
  iUnion_interior_ae_eq_iUnion_of_convex volume hqc

open scoped Classical in
theorem cap_area_multiplicity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    {α' : ℂ → ℂ} {K' : ℝ≥0} (hα' : LipschitzWith K' α') (hαα' : EqOn α α' T.space)
    {ι : Type*} [Fintype ι] {P : Set ℂ} (hP : volume P ≠ ⊤) (s : ι → Set ℂ)
    (hs : ∀ i, IsOpen (s i)) (hsP : ∀ i, s i ⊆ P)
    (hsdisj : Pairwise (fun i j => AEDisjoint volume (s i) (s j)))
    (hcover : (⋃ i, s i) =ᵐ[volume] P) {Λ : ℂ → ℂ}
    (Aff : ι → ℂ →L[ℝ] ℂ) (b : ι → ℂ) (hΛ : ∀ i, EqOn Λ (fun z => Aff i z + b i) (s i))
    {κ : Type*} [Fintype κ] (face : κ → Finset ℂ)
    (hface : ∀ k, face k ∈ T.faces ∧ (face k).card = 3) (σ : ι → κ)
    (hmatch : ∀ i, Function.Injective (Aff i) →
      Λ '' s i =ᵐ[volume] openFace (face (σ i))) :
    riemannianArea g (u ∘ α' ∘ Λ) P =
      ∑ k, ((Finset.univ.filter fun i => Function.Injective (Aff i) ∧ σ i = k).card : ℝ) *
        riemannianArea g u (α '' openFace (face k)) := by
  classical
  have hV : ∀ x y, riemannianEDistOf g ((u ∘ α') x) ((u ∘ α') y) ≤
      ((C * K' : ℝ≥0) : ℝ≥0∞) * edist x y := by
    intro x y
    calc
      _ ≤ (C : ℝ≥0∞) * edist (α' x) (α' y) := hu _ _
      _ ≤ (C : ℝ≥0∞) * ((K' : ℝ≥0∞) * edist x y) := by
        gcongr
        exact hα' x y
      _ = _ := by rw [ENNReal.coe_mul, mul_assoc]
  have hmain := riemannianArea_piecewise_affine_cells_multiplicity g hV hP s hs hsP hsdisj hcover
    Aff b hΛ (fun k => openFace (face k)) σ hmatch
  rw [show u ∘ α' ∘ Λ = (u ∘ α') ∘ Λ from rfl, hmain]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  have hk : openFace (face k) ⊆ preparedOpenFaces T :=
    openFace_subset_preparedOpenFaces (hface k).1 (hface k).2
  rw [← prepared_area_precomp_of_subset g hprep hu (isOpen_openFace _) hk]
  exact riemannianArea_congr_on_open g (isOpen_openFace _) fun z hz => by
    simp only [Function.comp_apply]
    rw [hαα' (openFace_subset_space (hface k).1 hz)]

theorem cap_area_pair (Xp Xm : ℝ) {κ : Type*} [Fintype κ] (mp mm a : κ → ℝ)
    (hp : Xp = ∑ k, mp k * a k) (hm : Xm = ∑ k, mm k * a k) :
    Xp + Xm = ∑ k, (mp k + mm k) * a k := by
  rw [hp, hm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => (add_mul _ _ _).symm

open scoped Classical in
theorem cap_diskArea_multiplicity (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {f : C(closedDisk, M)} {F : ℂ → M}
    {T : _root_.Geometry.SimplicialComplex ℝ ℂ} {α : ℂ → ℂ} {N : ℕ}
    {A : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))}
    {φ : ℂ → EuclideanSpace ℝ (Fin N)} {h : EuclideanSpace ℝ (Fin N) → M}
    (hprep : IsPreparedSheetComplex (E := E) f F T α N A φ h)
    {u : ℂ → M} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y)
    {α' : ℂ → ℂ} {K' : ℝ≥0} (hα' : LipschitzWith K' α') (hαα' : EqOn α α' T.space)
    {ι : Type*} [Fintype ι] (s : ι → Set ℂ)
    (hs : ∀ i, IsOpen (s i)) (hsP : ∀ i, s i ⊆ closedBall (0 : ℂ) 1)
    (hsdisj : Pairwise (fun i j => AEDisjoint volume (s i) (s j)))
    (hcover : (⋃ i, s i) =ᵐ[volume] closedBall (0 : ℂ) 1) {Λ : ℂ → ℂ}
    (Aff : ι → ℂ →L[ℝ] ℂ) (b : ι → ℂ) (hΛ : ∀ i, EqOn Λ (fun z => Aff i z + b i) (s i))
    {κ : Type*} [Fintype κ] (face : κ → Finset ℂ)
    (hface : ∀ k, face k ∈ T.faces ∧ (face k).card = 3) (σ : ι → κ)
    (hmatch : ∀ i, Function.Injective (Aff i) →
      Λ '' s i =ᵐ[volume] openFace (face (σ i)))
    {a : closedDisk → M} (ha : ∀ z : closedDisk, a z = u (α' (Λ z))) :
    riemannianDiskArea g a =
      ∑ k, ((Finset.univ.filter fun i => Function.Injective (Aff i) ∧ σ i = k).card : ℝ) *
        riemannianArea g u (α '' openFace (face k)) := by
  rw [riemannianDiskArea_eq_of_extension g a (u ∘ α' ∘ Λ) fun z => (ha z).symm]
  exact cap_area_multiplicity g hprep hu hα' hαα'
    (isCompact_closedBall (0 : ℂ) 1).measure_lt_top.ne s hs hsP hsdisj hcover Aff b hΛ face hface
    σ hmatch

end Caps

section Flat

theorem triComplex_pure :
    ∀ s ∈ triComplex.faces, ∃ s' ∈ triComplex.faces, s'.card = 3 ∧ s ⊆ s' := by
  classical
  have aux : ∀ σ : Finset ℂ, σ ⊆ triVerts → σ.card ≤ 2 →
      ∃ s' ∈ triComplex.faces, s'.card = 3 ∧ insert 0 σ ⊆ s' := by
    intro σ hσ hc
    obtain ⟨u, hσu, huT, hu2⟩ :=
      Finset.exists_subsuperset_card_eq hσ hc (by rw [triVerts_card]; omega)
    have hu : u ∈ triBoundary.faces := by
      refine ⟨huT, Finset.card_pos.mp (by omega), ?_⟩
      rintro rfl
      rw [triVerts_card] at hu2
      omega
    refine ⟨insert 0 u, (mem_coneComplex_faces_iff isConeBase_tri).mpr
      (Or.inr (Or.inr ⟨u, hu, rfl⟩)), ?_, Finset.insert_subset_insert _ hσu⟩
    rw [Finset.card_insert_of_notMem (fun h0 => zero_notMem_triVerts (huT h0)), hu2]
  have hcard : ∀ σ ∈ triBoundary.faces, σ.card ≤ 2 := by
    intro σ hσ
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hσ.1, hσ.2.2⟩)
    rw [triVerts_card] at this
    omega
  intro s hs
  rcases (mem_coneComplex_faces_iff isConeBase_tri).mp hs with h | h | ⟨σ, hσ, rfl⟩
  · obtain ⟨s', hs', hc', hss'⟩ := aux s h.1 (hcard s h)
    exact ⟨s', hs', hc', (Finset.subset_insert _ _).trans hss'⟩
  · obtain ⟨s', hs', hc', hss'⟩ := aux ∅ (Finset.empty_subset _) (by simp)
    exact ⟨s', hs', hc', by rw [h]; simpa using hss'⟩
  · exact aux σ hσ.1 (hcard σ hσ)

theorem flatDisk_area_precomp (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean3) Euclidean3)
    {u : ℂ → Euclidean3} {C : ℝ≥0}
    (hu : ∀ x y, riemannianEDistOf g (u x) (u y) ≤ (C : ℝ≥0∞) * edist x y) :
    riemannianArea g (u ∘ radialGrid) triComplex.space =
      riemannianArea g u (closedBall 0 1) :=
  prepared_area_precomp_space g flatDisk_prepared triComplex_pure hu

theorem flatDisk_euclidean_area_precomp :
    riemannianArea (standardEuclideanMetric Euclidean3) (⇑flatCLM ∘ radialGrid)
        triComplex.space =
      riemannianArea (standardEuclideanMetric Euclidean3) (⇑flatCLM) (closedBall 0 1) :=
  flatDisk_area_precomp (standardEuclideanMetric Euclidean3) (C := ‖flatCLM‖₊) fun x y => by
    rw [riemannianEDistOf_standardEuclideanMetric]
    exact flatCLM.lipschitzWith x y

end Flat

section CapsDisk

universe w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem cap_lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {V : ℂ → M} {C : ℝ≥0}
    (hV : ∀ x y, riemannianEDistOf g (V x) (V y) ≤ (C : ℝ≥0∞) * edist x y)
    {ι : Type*} [Finite ι] (q : ι → Set ℂ) (hq : ∀ i, IsClosed (q i))
    (hqc : ∀ i, Convex ℝ (q i)) (hqD : ∀ i, q i ⊆ closedBall (0 : ℂ) 1)
    (hcover : closedBall (0 : ℂ) 1 ⊆ ⋃ i, q i)
    (Aff : ι → ℂ →L[ℝ] ℂ) (b : ι → ℂ) {a : closedDisk → M}
    (ha : ∀ i, ∀ z : closedDisk, (z : ℂ) ∈ q i → a z = V (Aff i z + b i)) {K : ℝ≥0}
    (hK : ∀ i, C * ‖Aff i‖₊ ≤ K) :
    ∀ z w : closedDisk, riemannianEDistOf g (a z) (a w) ≤ (K : ℝ≥0∞) * edist z w := by
  let cg := g.toContinuousRiemannianMetric
  let : Bundle.RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨cg.toRiemannianMetric⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hc (i : ι) (z : ℂ) (hz : z ∈ q i) : diskExtension a z = V (Aff i z + b i) := by
    have hzD : z ∈ closedBall (0 : ℂ) 1 := hqD i hz
    have := diskExtension_coe a ⟨z, hzD⟩
    rw [← ha i ⟨z, hzD⟩ hz]
    exact this
  have hpiece (i : ι) : LipschitzOnWith K (diskExtension a) (q i) := by
    intro x hx y hy
    rw [hc i x hx, hc i y hy]
    calc edist (V (Aff i x + b i)) (V (Aff i y + b i))
        ≤ (C : ℝ≥0∞) * edist (Aff i x + b i) (Aff i y + b i) := hV _ _
      _ ≤ (C : ℝ≥0∞) * ((‖Aff i‖₊ : ℝ≥0∞) * edist x y) := by
        gcongr
        exact lipschitzWith_affine (Aff i) (b i) x y
      _ = ((C * ‖Aff i‖₊ : ℝ≥0) : ℝ≥0∞) * edist x y := by rw [ENNReal.coe_mul, mul_assoc]
      _ ≤ (K : ℝ≥0∞) * edist x y := by gcongr; exact_mod_cast hK i
  have hglob := Analysis.Calculus.Lipschitz.lipschitz_of_piecewise_lipschitz (convex_closedBall (0 : ℂ) 1) hq hqc hcover
    hpiece
  intro z w
  have h := hglob z.2 w.2
  rw [diskExtension_coe a z, diskExtension_coe a w] at h
  exact h

end CapsDisk

end DifferentialGeometry.Geometry
