module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import DifferentialGeometry.Analysis.Convex.FiniteGeneralPosition
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.LocallyFinite
public import DifferentialGeometry.Topology.PiecewiseLinear.PolyhedralRealizationTopology
public import DifferentialGeometry.Geometry.Affine.AffineSpan

public section

section

namespace DifferentialGeometry.Topology.PiecewiseLinear.Approximation

open Set Metric _root_.Topology
open Module

variable {n : ℕ} {ι : Type*} [DecidableEq ι]
    {w : ι → EuclideanSpace ℝ (Fin n)} {u s t : Finset ι}

theorem convexHull_inter_of_affineIndependent_union
    (hw : AffineIndependent ℝ (fun i : (s ∪ t : Finset ι) => w i)) :
    convexHull ℝ (w '' (s : Set ι)) ∩ convexHull ℝ (w '' (t : Set ι)) =
      convexHull ℝ (w '' ((s ∩ t : Finset ι) : Set ι)) := by
  classical
  have hinj : Set.InjOn w ((s ∪ t : Finset ι) : Set ι) := by
    intro x hx y hy hxy
    exact congrArg Subtype.val (hw.injective (show w (⟨x, hx⟩ : (s ∪ t : Finset ι)) =
      w (⟨y, hy⟩ : (s ∪ t : Finset ι)) from hxy))
  have himage : AffineIndependent ℝ
      ((↑) : ((s ∪ t).image w : Finset (EuclideanSpace ℝ (Fin n))) →
        EuclideanSpace ℝ (Fin n)) := by
    have h := hw.range
    have heq : range (fun i : (s ∪ t : Finset ι) => w i) =
        ((s ∪ t).image w : Set (EuclideanSpace ℝ (Fin n))) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.mem_image.mpr ⟨i, i.2, rfl⟩
      · intro hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [heq] at h
    exact h
  have hconv := himage.convexHull_inter
    (Finset.image_subset_image Finset.subset_union_left)
    (Finset.image_subset_image Finset.subset_union_right)
  have heq : w '' ((s : Set ι) ∩ (t : Set ι)) = w '' (s : Set ι) ∩ w '' (t : Set ι) :=
    Set.image_inter_on (fun x hx y hy => hinj (Finset.mem_union.mpr (Or.inr hx))
      (Finset.mem_union.mpr (Or.inl hy)))
  simpa only [Finset.coe_image, Finset.coe_inter, ← heq] using hconv.symm

theorem _root_.DifferentialGeometry.Analysis.Convex.inGeneralPositionOn.convexHull_inter (hw : Analysis.Convex.inGeneralPositionOn u w)
    (hs : s ⊆ u) (ht : t ⊆ u) (hcard : (s ∪ t).card ≤ n + 1) :
    convexHull ℝ (w '' (s : Set ι)) ∩ convexHull ℝ (w '' (t : Set ι)) =
      convexHull ℝ (w '' ((s ∩ t : Finset ι) : Set ι)) :=
  convexHull_inter_of_affineIndependent_union (hw (s ∪ t) (Finset.union_subset hs ht) hcard)

omit [DecidableEq ι] in
theorem _root_.DifferentialGeometry.Analysis.Convex.inGeneralPositionOn.affineSpan_eq_top (hw : Analysis.Convex.inGeneralPositionOn u w)
    (hs : s ⊆ u) (hcard : n + 1 ≤ s.card) : affineSpan ℝ (w '' (s : Set ι)) = ⊤ := by
  obtain ⟨r, hrs, hrcard⟩ := Finset.exists_subset_card_eq hcard
  have hr := hw r (hrs.trans hs) hrcard.le
  have hrspan : affineSpan ℝ (w '' (r : Set ι)) = ⊤ := by
    rw [Set.image_eq_range]
    apply hr.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    simpa using hrcard
  apply top_unique
  rw [← hrspan]
  exact affineSpan_mono ℝ (image_mono hrs)

omit [DecidableEq ι] in
theorem finrank_direction_affineSpan_add_one
    (hw : AffineIndependent ℝ (fun i : s => w i)) (hs : s.Nonempty) :
    finrank ℝ (affineSpan ℝ (w '' (s : Set ι))).direction + 1 = s.card := by
  have : Nonempty s := hs.to_subtype
  rw [direction_affineSpan, Set.image_eq_range]
  simpa using hw.finrank_vectorSpan_add_one

theorem _root_.DifferentialGeometry.Analysis.Convex.inGeneralPositionOn.finrank_affineSpan_inf_add_eq
    (hw : Analysis.Convex.inGeneralPositionOn u w) (hs : s ⊆ u) (ht : t ⊆ u)
    (hscard : s.card ≤ n + 1) (htcard : t.card ≤ n + 1)
    (hlarge : n + 1 ≤ (s ∪ t).card)
    (hmeet : ((affineSpan ℝ (w '' (s : Set ι)) : Set (EuclideanSpace ℝ (Fin n))) ∩
      (affineSpan ℝ (w '' (t : Set ι)) : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    finrank ℝ ((affineSpan ℝ (w '' (s : Set ι))) ⊓
      (affineSpan ℝ (w '' (t : Set ι)))).direction + n + 2 = s.card + t.card := by
  obtain ⟨p, hps, hpt⟩ := hmeet
  have hsne : s.Nonempty := by
    have h := (affineSpan_nonempty (k := ℝ)).mp ⟨p, hps⟩
    obtain ⟨_, ⟨i, hi, rfl⟩⟩ := h
    exact ⟨i, hi⟩
  have htne : t.Nonempty := by
    have h := (affineSpan_nonempty (k := ℝ)).mp ⟨p, hpt⟩
    obtain ⟨_, ⟨i, hi, rfl⟩⟩ := h
    exact ⟨i, hi⟩
  have hsdim := finrank_direction_affineSpan_add_one (hw s hs hscard) hsne
  have htdim := finrank_direction_affineSpan_add_one (hw t ht htcard) htne
  have hsup : affineSpan ℝ (w '' (s : Set ι)) ⊔ affineSpan ℝ (w '' (t : Set ι)) = ⊤ := by
    rw [← AffineSubspace.span_union, ← image_union, ← Finset.coe_union]
    exact hw.affineSpan_eq_top (Finset.union_subset hs ht) hlarge
  have hdir : (affineSpan ℝ (w '' (s : Set ι))).direction ⊔
      (affineSpan ℝ (w '' (t : Set ι))).direction = ⊤ := by
    rw [← AffineSubspace.direction_sup_eq_sup_direction hps hpt, hsup,
      AffineSubspace.direction_top]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (affineSpan ℝ (w '' (s : Set ι))).direction
    (affineSpan ℝ (w '' (t : Set ι))).direction
  rw [hdir, finrank_top, finrank_euclideanSpace_fin] at hdim
  rw [AffineSubspace.direction_inf_of_mem hps hpt]
  omega

theorem _root_.DifferentialGeometry.Analysis.Convex.inGeneralPositionOn.exists_affineSubspace_convexHull_inter
    (hw : Analysis.Convex.inGeneralPositionOn u w) (hs : s ⊆ u) (ht : t ⊆ u)
    (hscard : s.card ≤ n + 1) (htcard : t.card ≤ n + 1)
    (hlarge : n + 1 ≤ (s ∪ t).card)
    (hmeet : (convexHull ℝ (w '' (s : Set ι)) ∩
      convexHull ℝ (w '' (t : Set ι))).Nonempty) :
    ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
      convexHull ℝ (w '' (s : Set ι)) ∩ convexHull ℝ (w '' (t : Set ι)) ⊆ P ∧
        finrank ℝ P.direction + n + 2 = s.card + t.card := by
  have hsub : convexHull ℝ (w '' (s : Set ι)) ∩ convexHull ℝ (w '' (t : Set ι)) ⊆
      (affineSpan ℝ (w '' (s : Set ι)) : Set (EuclideanSpace ℝ (Fin n))) ∩
      (affineSpan ℝ (w '' (t : Set ι)) : Set (EuclideanSpace ℝ (Fin n))) :=
    fun _ hx => ⟨convexHull_subset_affineSpan _ hx.1, convexHull_subset_affineSpan _ hx.2⟩
  exact ⟨affineSpan ℝ (w '' (s : Set ι)) ⊓ affineSpan ℝ (w '' (t : Set ι)), hsub,
    hw.finrank_affineSpan_inf_add_eq hs ht hscard htcard hlarge (hmeet.mono hsub)⟩

end DifferentialGeometry.Topology.PiecewiseLinear.Approximation

end

namespace DifferentialGeometry.Topology.PiecewiseLinear.Approximation

open Set _root_.Topology _root_.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem affineMap_injOn_affineSpan_of_independent {s : Finset E} (hs : s.Nonempty)
    (A : E →ᵃ[ℝ] F) (hA : AffineIndependent ℝ (fun v : s => A v)) :
    Set.InjOn A (affineSpan ℝ (s : Set E)) :=
  DifferentialGeometry.Geometry.Affine.affineMap_injOn_affineSpan_of_independent hs A hA

variable [FiniteDimensional ℝ E]

theorem interpolateVertices_image_face (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → F) (s : K.faces) :
    interpolateVertices K hK w '' (Subtype.val ⁻¹' convexHull ℝ (s.1 : Set E)) =
      convexHull ℝ (w '' (s.1 : Set E)) := by
  obtain ⟨A, hA, hf⟩ := interpolateVertices_affineOn K hK w s
  have himage : A '' (s.1 : Set E) = w '' (s.1 : Set E) := image_congr hA
  apply Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact interpolateVertices_mem_convexHull K hK w s x hx
  · intro y hy
    rw [← himage, ← A.image_convexHull] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨⟨x, K.convexHull_subset_space s.2 hx⟩, hx, ?_⟩
    exact (hf _ hx).trans hxy

theorem interpolateVertices_injOn_face (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (w : E → F) (s : K.faces) (hw : AffineIndependent ℝ (fun v : s.1 => w v)) :
    Set.InjOn (interpolateVertices K hK w)
      (Subtype.val ⁻¹' convexHull ℝ (s.1 : Set E)) := by
  obtain ⟨A, hA, hf⟩ := interpolateVertices_affineOn K hK w s
  have hAi : AffineIndependent ℝ (fun v : s.1 => A v) := by
    convert hw using 1
    funext v
    exact hA v v.2
  have hinj := affineMap_injOn_affineSpan_of_independent
    (K.nonempty_of_mem_faces s.2) A hAi
  intro x hx y hy hxy
  apply Subtype.ext
  apply hinj (convexHull_subset_affineSpan _ hx) (convexHull_subset_affineSpan _ hy)
  rwa [hf x hx, hf y hy] at hxy

omit [FiniteDimensional ℝ E] in
theorem face_vertices_subset (K : SimplicialComplex ℝ E) (s : K.faces) :
    (s.1 : Set E) ⊆ K.vertices := by
  intro v hv
  exact K.down_closed s.2 (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

theorem exists_generalPosition_interpolant {n : ℕ} (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (g : C(K.space, EuclideanSpace ℝ (Fin n))) {ε δ : ℝ}
    (hε : 0 < ε)
    (hg : ∀ (s : K.faces) (x y : K.space),
      x.1 ∈ convexHull ℝ (s.1 : Set E) → y.1 ∈ convexHull ℝ (s.1 : Set E) →
        ‖g x - g y‖ < δ) :
    ∃ w : E → EuclideanSpace ℝ (Fin n),
      (∀ s : Finset E, (s : Set E) ⊆ K.vertices → s.card ≤ n + 1 →
        AffineIndependent ℝ (fun v : s => w v)) ∧
      ∀ x : K.space, ‖interpolateVertices K hK w x - g x‖ < ε + δ := by
  classical
  have hV : K.vertices.Finite := by
    rw [K.vertices_eq]
    exact hK.biUnion (fun s _ => s.finite_toSet)
  let v : E → EuclideanSpace ℝ (Fin n) :=
    fun x => if hx : x ∈ K.space then g ⟨x, hx⟩ else 0
  have hv (x : K.space) : v x.1 = g x := dite_eq_left x.2
  obtain ⟨w, hw, -, hgp⟩ := Analysis.Convex.exists_generalPositionOn hV.toFinset v (fun _ => ε)
    (fun _ _ => hε)
  refine ⟨w, ?_, ?_⟩
  · intro s hs hcard
    exact hgp s (fun i hi => hV.mem_toFinset.mpr (hs hi)) hcard
  · apply interpolateVertices_norm_sub_lt K hK w g _ hg
    intro x hx
    have hnear := hw x (hV.mem_toFinset.mpr hx)
    rwa [hv ⟨x, K.vertices_subset_space hx⟩] at hnear

theorem interpolateVertices_optimal_intersection {n : ℕ} (K : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (w : E → EuclideanSpace ℝ (Fin n))
    (hgp : ∀ r : Finset E, (r : Set E) ⊆ K.vertices → r.card ≤ n + 1 →
      AffineIndependent ℝ (fun v : r => w v))
    (s t : K.faces) (hs : s.1.card ≤ n + 1) (ht : t.1.card ≤ n + 1) :
    let S := interpolateVertices K hK w '' (Subtype.val ⁻¹' convexHull ℝ (s.1 : Set E))
    let T := interpolateVertices K hK w '' (Subtype.val ⁻¹' convexHull ℝ (t.1 : Set E))
    S ∩ T = convexHull ℝ (w '' ((s.1 : Set E) ∩ (t.1 : Set E))) ∨
      ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)),
        S ∩ T ⊆ P ∧ Module.finrank ℝ P.direction + n + 2 ≤ s.1.card + t.1.card := by
  classical
  dsimp only
  rw [interpolateVertices_image_face, interpolateVertices_image_face]
  have hu : Analysis.Convex.inGeneralPositionOn (s.1 ∪ t.1) w := by
    intro r hr hc
    apply hgp r _ hc
    intro v hv
    rcases Finset.mem_union.mp (hr hv) with hvs | hvt
    · exact face_vertices_subset K s hvs
    · exact face_vertices_subset K t hvt
  by_cases hsmall : (s.1 ∪ t.1).card ≤ n + 1
  · left
    simpa only [Finset.coe_inter] using hu.convexHull_inter
      Finset.subset_union_left Finset.subset_union_right hsmall
  right
  have hlarge : n + 1 ≤ (s.1 ∪ t.1).card := by omega
  by_cases hmeet : (convexHull ℝ (w '' (s.1 : Set E)) ∩
      convexHull ℝ (w '' (t.1 : Set E))).Nonempty
  · obtain ⟨P, hP, hdim⟩ := hu.exists_affineSubspace_convexHull_inter
      Finset.subset_union_left Finset.subset_union_right hs ht hlarge hmeet
    exact ⟨P, hP, hdim.le⟩
  · refine ⟨⊥, ?_, ?_⟩
    · exact fun _ hx => False.elim (hmeet ⟨_, hx⟩)
    · have hcard := Finset.card_union_le s.1 t.1
      have hz : Module.finrank ℝ
          (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))).direction = 0 := by simp
      rw [hz]
      omega

end DifferentialGeometry.Topology.PiecewiseLinear.Approximation
