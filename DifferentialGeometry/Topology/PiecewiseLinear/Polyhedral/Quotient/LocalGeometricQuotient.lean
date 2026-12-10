module

public import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.Perturbation.VertexPerturbation
public import Mathlib.Topology.UniformSpace.HeineCantor
public import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.OptimalMap
public import DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.FineSubdivision
public import DifferentialGeometry.Topology.PiecewiseLinear.Approximation.PLApproximationTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Geometry.FinitePolyhedra
public import DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Maps.PolyhedralMap
public import DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.BarycentricSubcomplex
public import DifferentialGeometry.Topology.SimplicialComplex.Realization.BarycentricRealization
public import DifferentialGeometry.Topology.SimplicialComplex.Realization.GeometricRealization
public import DifferentialGeometry.Topology.SimplicialComplex.Weights.DualSkeleton

@[expose] public section

namespace DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Quotient

open Set _root_.Geometry _root_.Topology

noncomputable section

section

open Set _root_.Geometry _root_.Topology
open scoped BigOperators

noncomputable section

variable {ι κ F : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def extraCoordinateVertex (A : Set ι) (p : ι → F) (label : ι → κ) (i : ι) : F × (κ → ℝ) := by
  classical
  exact (p i, if i ∈ A then 0 else Pi.single (label i) 1)

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem affineIndependent_extraCoordinateVertex [Finite ι] [Finite κ]
    (A : Set ι) (p : ι → F) (label : ι → κ) (hlabel : Function.Injective label)
    (hp : AffineIndependent ℝ (fun i : A => p i.val)) :
    AffineIndependent ℝ (extraCoordinateVertex A p label) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  apply (affineIndependent_iff_of_fintype ℝ _).mpr
  intro w hsum hw i
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hw
  have hout : ∀ j ∉ A, w j = 0 := by
    intro j hj
    have he := congrArg (fun z : F × (κ → ℝ) => z.2 (label j)) hw
    have hterm : ∀ k : ι,
        (w k • extraCoordinateVertex A p label k).2 (label j) =
          if k = j then w j else 0 := by
      intro k
      by_cases hkj : k = j
      · subst k
        simp [extraCoordinateVertex, hj]
      · have hl : label k ≠ label j := fun h => hkj (hlabel h)
        by_cases hk : k ∈ A <;> simp [extraCoordinateVertex, hk, hkj, Ne.symm hl]
    simpa only [Prod.snd_sum, Finset.sum_apply, hterm, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Prod.snd_zero, Pi.zero_apply] using he
  have hsumA : ∑ j : A, w j.val = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ A) w] at hsum
    have hz : ∑ j : {j // j ∉ A}, w j.val = 0 :=
      Finset.sum_eq_zero (fun j _ => hout j.val j.property)
    rwa [hz, add_zero] at hsum
  have hvecA : ∑ j : A, w j.val • p j.val = 0 := by
    have he := congrArg Prod.fst hw
    change (∑ j : ι, w j • extraCoordinateVertex A p label j).1 = 0 at he
    simp only [Prod.fst_sum, Prod.smul_fst, extraCoordinateVertex] at he
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ A) (fun j => w j • p j)] at he
    have hz : ∑ j : {j // j ∉ A}, w j.val • p j.val = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hout j.val j.property, zero_smul]
    rwa [hz, add_zero] at he
  by_cases hi : i ∈ A
  · exact hp.eq_zero_of_sum_eq_zero hsumA hvecA ⟨i, hi⟩ (Finset.mem_univ _)
  · exact hout i hi

variable {E : Type*} [DecidableEq E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [DecidableEq E] in
theorem exists_nondegenerate_extension_of_vertexRestriction
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (A : Set E) (f : E → F)
    (hf : ∀ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction K A).faces,
      ∃ B : E →ᵃ[ℝ] F, EqOn f B (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction K A).faces, InjOn f (convexHull ℝ (s : Set E))) :
    ∃ n : ℕ, ∃ g : E → F × (Fin n → ℝ),
      (∀ x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction K A).space, g x = (f x, 0)) ∧
      (∀ s ∈ K.faces, ∃ B : E →ᵃ[ℝ] (F × (Fin n → ℝ)), EqOn g B (convexHull ℝ (s : Set E))) ∧
      (∀ s ∈ K.faces, InjOn g (convexHull ℝ (s : Set E))) := by
  classical
  let : Fintype K.vertices := (DifferentialGeometry.Topology.SimplicialComplex.Realization.finite_vertices_of_finite_faces K hK).fintype
  let n := Fintype.card (Option K.vertices)
  let label : E → Fin n := fun x => Fintype.equivFin (Option K.vertices)
    (if hx : x ∈ K.vertices then some ⟨x, hx⟩ else none)
  have hlabel : InjOn label K.vertices := by
    intro x hx y hy he
    have he' := (Fintype.equivFin (Option K.vertices)).injective he
    simp only [dite_eq_left hx, dite_eq_left hy, Option.some.injEq] at he'
    exact congrArg Subtype.val he'
  let w : E → F × (Fin n → ℝ) :=
    fun x => (f x, if x ∈ A then 0 else Pi.single (label x) 1)
  have hwind : ∀ s ∈ K.faces, AffineIndependent ℝ (fun x : s => w x.val) := by
    intro s hs
    let t := s.filter (fun x => x ∈ A)
    let AS : Set s := {x | x.val ∈ A}
    have hp : AffineIndependent ℝ (fun x : AS => f x.val.val) := by
      by_cases ht : t.Nonempty
      · have htD : t ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction K A).faces :=
          ⟨K.down_closed hs (Finset.filter_subset _ _) ht,
            fun x hx => (Finset.mem_filter.mp hx).2⟩
        obtain ⟨B, hB⟩ := hf t htD
        have hBi : InjOn B (convexHull ℝ (t : Set E)) := by
          intro x hx y hy he
          exact hinj t htD hx hy ((hB hx).trans (he.trans (hB hy).symm))
        have hind : AffineIndependent ℝ (fun x : t => f x.val) := by
          convert Maps.affineIndependent_of_injOn_convexHull (K.indep htD.1) B hBi using 1
          funext x
          exact hB (subset_convexHull ℝ _ x.property)
        let j : AS ↪ t :=
          ⟨fun x => ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩,
            fun x y he => Subtype.ext (Subtype.ext (congrArg (fun z : t => z.val) he))⟩
        exact hind.comp_embedding j
      · let : IsEmpty AS := ⟨fun x => ht ⟨x.val.val,
          Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩⟩
        exact affineIndependent_of_subsingleton ℝ _
    have hls : Function.Injective (fun x : s => label x.val) := by
      intro x y he
      apply Subtype.ext
      apply hlabel (K.down_closed hs (Finset.singleton_subset_iff.mpr x.property)
        (Finset.singleton_nonempty _))
        (K.down_closed hs (Finset.singleton_subset_iff.mpr y.property) (Finset.singleton_nonempty _)) he
    exact affineIndependent_extraCoordinateVertex AS (fun x : s => f x.val)
      (fun x : s => label x.val) hls hp
  let g : E → F × (Fin n → ℝ) := fun x =>
    if hx : x ∈ K.space then interpolateVertices K hK w ⟨x, hx⟩ else 0
  have hg : ∀ x : K.space, g x.val = interpolateVertices K hK w x := by
    intro x
    simp [g, x.property]
  have hgaff : ∀ s ∈ K.faces, ∃ B : E →ᵃ[ℝ] (F × (Fin n → ℝ)),
      EqOn g B (convexHull ℝ (s : Set E)) ∧ InjOn B (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨B, hBv, hB⟩ := interpolateVertices_affineOn K hK w ⟨s, hs⟩
    have hBi : AffineIndependent ℝ (fun x : s => B x.val) := by
      convert hwind s hs using 1
      funext x
      exact hBv x.val x.property
    obtain ⟨C, hCB, _⟩ := Maps.exists_affine_inverse_on_affineSpan (K.nonempty_of_mem_faces hs) B hBi
    refine ⟨B, ?_, ?_⟩
    · intro x hx
      exact (hg ⟨x, K.convexHull_subset_space hs hx⟩).trans
        (hB ⟨x, K.convexHull_subset_space hs hx⟩ hx)
    · intro x hx y hy he
      rw [← hCB x (convexHull_subset_affineSpan _ hx),
        ← hCB y (convexHull_subset_affineSpan _ hy), he]
  refine ⟨n, g, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨B, hB⟩ := hf s hs
    let C := B.prod (AffineMap.const ℝ E (0 : Fin n → ℝ))
    have hCv : ∀ v ∈ s, C v = w v := by
      intro v hv
      have hvA := hs.2 hv
      change (B v, (0 : Fin n → ℝ)) = (f v, if v ∈ A then 0 else Pi.single (label v) 1)
      rw [ite_eq_left hvA, hB (subset_convexHull ℝ _ hv)]
    have hxK : x ∈ K.space := K.convexHull_subset_space hs.1 hxs
    rw [hg ⟨x, hxK⟩, Approximation.Perturbation.interpolateVertices_eq_affineMap K hK w ⟨s, hs.1⟩ C hCv ⟨x, hxK⟩ hxs]
    change (B x, 0) = (f x, 0)
    rw [hB hxs]
  · intro s hs
    obtain ⟨B, hB, _⟩ := hgaff s hs
    exact ⟨B, hB⟩
  · intro s hs
    obtain ⟨B, hB, hBi⟩ := hgaff s hs
    intro x hx y hy he
    exact hBi hx hy ((hB hx).symm.trans (he.trans (hB hy)))

def subcomplexFaceCentroids (D : SimplicialComplex ℝ E) : Set E :=
  {x | ∃ s ∈ D.faces, s.centroid ℝ id = x}

omit [FiniteDimensional ℝ E] in
theorem vertexRestriction_barycentric_subcomplex
    (K D : SimplicialComplex ℝ E) (hDK : D.faces ⊆ K.faces) :
    DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision K) (subcomplexFaceCentroids D) =
      DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision D := by
  classical
  apply SimplicialComplex.ext
  ext s
  constructor
  · rintro ⟨⟨C, hCne, hC, hCK, rfl⟩, hA⟩
    refine ⟨C, hCne, hC, ?_, rfl⟩
    intro t ht
    obtain ⟨u, hu, heq⟩ := hA (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.mem_chainCentroids.mpr ⟨t, ht, rfl⟩)
    exact DifferentialGeometry.Topology.SimplicialComplex.Weights.centroid_injective_on_faces K (hDK hu) (hCK t ht) heq ▸ hu
  · rintro ⟨C, hCne, hC, hCD, rfl⟩
    refine ⟨⟨C, hCne, hC, fun t ht => hDK (hCD t ht), rfl⟩, ?_⟩
    intro x hx
    obtain ⟨t, ht, rfl⟩ := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.mem_chainCentroids.mp hx
    exact ⟨t, hCD t ht, rfl⟩

theorem exists_nondegenerate_PL_extension
    (K D : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hDK : D.faces ⊆ K.faces)
    (f : E → F)
    (hf : ∀ s ∈ D.faces, ∃ B : E →ᵃ[ℝ] F, EqOn f B (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ D.faces, InjOn f (convexHull ℝ (s : Set E))) :
    ∃ n : ℕ, ∃ g : E → F × (Fin n → ℝ),
      (∀ x ∈ D.space, g x = (f x, 0)) ∧
      (∀ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision K).faces,
        ∃ B : E →ᵃ[ℝ] (F × (Fin n → ℝ)), EqOn g B (convexHull ℝ (s : Set E))) ∧
      (∀ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision K).faces, InjOn g (convexHull ℝ (s : Set E))) := by
  have hfull := vertexRestriction_barycentric_subcomplex K D hDK
  have hfa : ∀ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision K) (subcomplexFaceCentroids D)).faces,
      ∃ B : E →ᵃ[ℝ] F, EqOn f B (convexHull ℝ (s : Set E)) := by
    rw [hfull]
    intro s hs
    obtain ⟨t, ht, hst⟩ := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_refines D s hs
    obtain ⟨B, hB⟩ := hf t ht
    exact ⟨B, hB.mono hst⟩
  have hfi : ∀ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision K) (subcomplexFaceCentroids D)).faces,
      InjOn f (convexHull ℝ (s : Set E)) := by
    rw [hfull]
    intro s hs
    obtain ⟨t, ht, hst⟩ := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_refines D s hs
    exact (hinj t ht).mono hst
  obtain ⟨n, g, hg, hgaff, hginj⟩ := exists_nondegenerate_extension_of_vertexRestriction
    (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision K) (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_finite_faces K hK)
    (subcomplexFaceCentroids D) f hfa hfi
  rw [hfull, DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_space] at hg
  exact ⟨n, g, hg, hgaff, hginj⟩

omit [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem extension_fiber_iff {n : ℕ} {f : E → F} {g : E → F × (Fin n → ℝ)}
    {D : Set E} (hg : ∀ x ∈ D, g x = (f x, 0)) {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    g x = g y ↔ f x = f y := by
  classical
  rw [hg x hx, hg y hy, Prod.mk.injEq]
  simp

end

end

section

open Set _root_.Geometry _root_.Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem standardFaceCentroid_mem_face {s : Finset ι} (hs : s.Nonempty) :
    DifferentialGeometry.Topology.SimplicialComplex.Realization.standardFaceCentroid s ∈ convexHull ℝ
      (s.image (fun i => Pi.single i (1 : ℝ)) : Set (ι → ℝ)) := by
  rw [DifferentialGeometry.Topology.SimplicialComplex.Realization.standardFaceCentroid_eq_centroid hs, Finset.centroid_eq_centerMass _ hs]
  apply s.centerMass_mem_convexHull
  · intro i hi
    simp only [Finset.centroidWeights_apply, inv_nonneg, Nat.cast_nonneg]
  · rw [s.sum_centroidWeights_eq_one_of_nonempty ℝ hs]
    norm_num
  · intro i hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩

theorem barycentricEvaluation_face_parent
    (P : PreAbstractSimplicialComplex ι) {C : Finset (Finset ι)}
    (hC : C ∈ (abstractBarycentric P).faces) :
    ∃ s ∈ P.faces, DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation DifferentialGeometry.Topology.SimplicialComplex.Realization.standardFaceCentroid '' convexHull ℝ
      (C.image (fun i => Pi.single i (1 : ℝ)) : Set (Finset ι → ℝ)) ⊆
        convexHull ℝ (s.image (fun i => Pi.single i (1 : ℝ)) : Set (ι → ℝ)) := by
  obtain ⟨s, hs, hmax⟩ := hC.2.1.exists_largest hC.1
  refine ⟨s, hC.2.2 s hs, ?_⟩
  rw [DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_image_face]
  apply convexHull_min _ (convex_convexHull ℝ _)
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
  exact convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image (hmax t ht)))
    (standardFaceCentroid_mem_face (hC.2.1.1 t ht))

theorem doubleBarycentricEvaluation_face_parent
    (P : PreAbstractSimplicialComplex ι) {C : Finset (Finset (Finset ι))}
    (hC : C ∈ (abstractBarycentric (abstractBarycentric P)).faces) :
    ∃ s ∈ P.faces, DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricEvaluation '' convexHull ℝ
      (C.image (fun i => Pi.single i (1 : ℝ)) : Set (Finset (Finset ι) → ℝ)) ⊆
        convexHull ℝ (s.image (fun i => Pi.single i (1 : ℝ)) : Set (ι → ℝ)) := by
  obtain ⟨t, ht, hCt⟩ := barycentricEvaluation_face_parent (abstractBarycentric P) hC
  obtain ⟨s, hs, hts⟩ := barycentricEvaluation_face_parent P ht
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hts (mem_image_of_mem _ (hCt (mem_image_of_mem _ hx)))

omit [DecidableEq ι] [Fintype ι] [Fintype κ] in
theorem quotientLabel_injOn_doubleFace [Finite ι] [Finite κ]
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ)
    (hq : ∀ s ∈ D.faces, (s : Set ι).InjOn q)
    {C : Finset (Finset (Finset ι))}
    (hC : C ∈ (abstractBarycentric (abstractBarycentric P)).faces) :
    (C : Set (Finset (Finset ι))).InjOn
      (quotientFaceLabel D.faces (fun s : Finset ι => s.image q)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype κ := Fintype.ofFinite κ
  exact quotientFaceLabel_injOn_chain (abstractBarycentric P) D.faces _
    (faceImage_injOn_barycentric_subcomplex P D q hq) hC

variable {E F : Type*} [DecidableEq E] [DecidableEq F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def hasNondegeneratePLSubdivision (K : SimplicialComplex ℝ E) (q : K.space → F) : Prop :=
  ∃ R : SimplicialComplex ℝ E,
    R.faces.Finite ∧ R.space = K.space ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines R K ∧
    (∀ s ∈ R.faces, ∃ A : E →ᵃ[ℝ] F,
      (∀ x : K.space, x.val ∈ convexHull ℝ (s : Set E) → q x = A x.val) ∧
      InjOn A (convexHull ℝ (s : Set E)))

omit [DecidableEq E] [DecidableEq F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem hasNondegeneratePLSubdivision.exists_total_map
    {K : SimplicialComplex ℝ E} {q : K.space → F} (hq : hasNondegeneratePLSubdivision K q) :
    ∃ R : SimplicialComplex ℝ E, ∃ f : E → F,
      R.faces.Finite ∧ R.space = K.space ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines R K ∧
      (∀ x : K.space, f x.val = q x) ∧
      (∀ s ∈ R.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) ∧
      (∀ s ∈ R.faces, InjOn f (convexHull ℝ (s : Set E))) := by
  classical
  obtain ⟨R, hR, hspace, href, haff⟩ := hq
  let f : E → F := fun x => if hx : x ∈ K.space then q ⟨x, hx⟩ else 0
  have heq : ∀ x : K.space, f x.val = q x := by intro x; simp [f, x.property]
  have hface : ∀ s ∈ R.faces, ∃ A : E →ᵃ[ℝ] F,
      EqOn f A (convexHull ℝ (s : Set E)) ∧ InjOn A (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨A, hA, hi⟩ := haff s hs
    refine ⟨A, ?_, hi⟩
    intro x hx
    have hxK : x ∈ K.space := hspace.subset (R.convexHull_subset_space hs hx)
    exact (heq ⟨x, hxK⟩).trans (hA ⟨x, hxK⟩ hx)
  refine ⟨R, f, hR, hspace, href, heq, ?_, ?_⟩
  · intro s hs
    obtain ⟨A, hA, _⟩ := hface s hs
    exact ⟨A, hA⟩
  · intro s hs
    obtain ⟨A, hA, hi⟩ := hface s hs
    intro x hx y hy he
    exact hi hx hy ((hA hx).symm.trans (he.trans (hA hy)))

omit [DecidableEq F] [FiniteDimensional ℝ F] in
theorem exists_geometric_double_subdivision
    (P : PreAbstractSimplicialComplex ι) (v : ι → E) (hv : Function.Injective v)
    (K : SimplicialComplex ℝ E) (hfaces : K.faces = (P.map v).faces)
    (W : (Finset (Finset ι) → ℝ) →ₗ[ℝ] F)
    (hW : ∀ C ∈ (abstractBarycentric (abstractBarycentric P)).faces,
      InjOn W (convexHull ℝ
        (C.image (fun i => Pi.single i (1 : ℝ)) : Set (Finset (Finset ι) → ℝ))))
    (q : K.space → F)
    (hq : ∀ x : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric P))).space,
      q (DifferentialGeometry.Topology.SimplicialComplex.Realization.geometricRealizationHomeomorph P v hv K hfaces
        (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P x)) = W x.val) :
    ∃ R : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.space = K.space ∧ DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines R K ∧
      (∀ s ∈ R.faces, ∃ A : E →ᵃ[ℝ] F,
        (∀ x : K.space, x.val ∈ convexHull ℝ (s : Set E) → q x = A x.val) ∧
        InjOn A (convexHull ℝ (s : Set E))) := by
  classical
  let P₂ := abstractBarycentric (abstractBarycentric P)
  let S := DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P₂
  let V : (Finset (Finset ι) → ℝ) →ₗ[ℝ] E :=
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation v).comp DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricEvaluation
  let H : S.space ≃ₜ K.space := (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P).trans
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.geometricRealizationHomeomorph P v hv K hfaces)
  have hH : ∀ x : S.space, (H x).val = V x.val := fun _ => rfl
  have hV : InjOn V S.space := by
    intro x hx y hy he
    have he' : H ⟨x, hx⟩ = H ⟨y, hy⟩ := Subtype.ext he
    exact congrArg Subtype.val (H.injective he')
  let hVa : ∀ s ∈ S.faces, ∃ A : (Finset (Finset ι) → ℝ) →ᵃ[ℝ] E,
      EqOn V A (convexHull ℝ (s : Set (Finset (Finset ι) → ℝ))) :=
    fun _ _ => ⟨V.toAffineMap, fun _ _ => rfl⟩
  let R := Maps.injectiveImageComplex S V hVa hV
  have hRspace : R.space = K.space := by
    rw [Maps.injectiveImageComplex_space]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (H ⟨x, hx⟩).property
    · intro hy
      obtain ⟨x, hx⟩ := H.surjective ⟨y, hy⟩
      exact ⟨x.val, x.property, congrArg Subtype.val hx⟩
  have href : DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines R K := by
    rintro s ⟨t, ⟨C, hC, rfl⟩, rfl⟩
    obtain ⟨u, hu, hCu⟩ := doubleBarycentricEvaluation_face_parent P hC
    refine ⟨u.image v, hfaces.symm ▸ ⟨u, hu, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← V.image_convexHull]
    rintro _ ⟨x, hx, rfl⟩
    exact (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_image_face v u).subset
      (mem_image_of_mem _ (hCu (mem_image_of_mem _ hx)))
  let inv : E → (Finset (Finset ι) → ℝ) := fun y =>
    if hy : y ∈ K.space then (H.symm ⟨y, hy⟩).val else 0
  have hinv : ∀ x ∈ S.space, inv (V x) = x := by
    intro x hx
    have hmem : V x ∈ K.space := (H ⟨x, hx⟩).property
    simp only [inv, dite_eq_left hmem]
    have he : (⟨V x, hmem⟩ : K.space) = H ⟨x, hx⟩ := rfl
    rw [he, H.symm_apply_apply]
  refine ⟨R, Maps.injectiveImageComplex_finite_faces S (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_finite_faces P₂)
    V hVa hV, hRspace, href, ?_⟩
  intro s hs
  obtain ⟨A, hA⟩ := Maps.inverse_affine_on_injectiveImageComplex S V hVa hV inv hinv s hs
  refine ⟨W.toAffineMap.comp A, ?_, ?_⟩
  · intro x hx
    have hix : inv x.val = (H.symm x).val := by simp [inv, x.property]
    change q x = W (A x.val)
    rw [← hA hx, hix]
    have he := hq (H.symm x)
    change q (H (H.symm x)) = W (H.symm x).val at he
    simpa only [H.apply_symm_apply] using he
  · obtain ⟨t, ht, rfl⟩ := hs
    obtain ⟨C, hC, rfl⟩ := ht
    intro x hx y hy he
    rw [Finset.coe_image, ← V.image_convexHull] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    have hxS : x' ∈ S.space := S.convexHull_subset_space ⟨C, hC, rfl⟩ hx'
    have hyS : y' ∈ S.space := S.convexHull_subset_space ⟨C, hC, rfl⟩ hy'
    have hxR := mem_image_of_mem V hx'
    have hyR := mem_image_of_mem V hy'
    rw [V.image_convexHull, ← Finset.coe_image] at hxR hyR
    change W (A (V x')) = W (A (V y')) at he
    have hax : A (V x') = x' := (hA hxR).symm.trans (hinv x' hxS)
    have hay : A (V y') = y' := (hA hyR).symm.trans (hinv y' hyS)
    rw [hax, hay] at he
    exact congrArg V (hW C hC hx' hy' he)

end

end

section

open Set _root_.Geometry

noncomputable section

variable {E F : Type*} [DecidableEq E] [DecidableEq F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [DecidableEq E] in
theorem facewise_image_independent (K : SimplicialComplex ℝ E) (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {s : Finset E} (hs : s ∈ K.faces) :
    AffineIndependent ℝ (Subtype.val : s.image f → F) := by
  classical
  obtain ⟨A, hA⟩ := hf s hs
  have hAi : InjOn A (convexHull ℝ (s : Set E)) := by
    intro x hx y hy hxy
    exact hinj s hs hx hy ((hA hx).trans (hxy.trans (hA hy).symm))
  have hindex : AffineIndependent ℝ (fun x : s => f x) := by
    convert Maps.affineIndependent_of_injOn_convexHull (K.indep hs) A hAi using 1
    funext x
    exact hA (subset_convexHull ℝ _ x.property)
  have hr : Set.range (fun x : s => f x) = (s.image f : Set F) := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => Finset.mem_image.mpr ⟨x.val, x.property, hx⟩,
      fun hy => by obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy; exact ⟨⟨x, hx⟩, hxy⟩⟩
  have h := hindex.range
  rwa [hr] at h

omit [DecidableEq E] [DecidableEq F] in
theorem exists_compatible_image_triangulation [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ T : SimplicialComplex ℝ F, T.faces.Finite ∧ T.space = f '' K.space ∧
      (∀ t ∈ T.faces, t.card ≤ d + 1) ∧
      (∀ s ∈ K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s : Set E))).space =
        f '' convexHull ℝ (s : Set E)) ∧
      (∀ t ∈ T.faces, ∃ s ∈ K.faces,
        convexHull ℝ (t : Set F) ⊆ f '' convexHull ℝ (s : Set E)) := by
  classical
  let := hK.fintype
  let V : K.faces → Finset F := fun s => s.val.image f
  have hV (s : K.faces) : AffineIndependent ℝ (Subtype.val : V s → F) :=
    facewise_image_independent K f hf hinj s.property
  have himage (s : K.faces) : f '' convexHull ℝ (s.val : Set E) = convexHull ℝ (V s : Set F) := by
    obtain ⟨A, hA⟩ := hf s.val s.property
    simpa only [V, Finset.coe_image] using Maps.image_convexHull_eq_of_eqOn_affineMap f A hA
  obtain ⟨T₀, hT₀, hspace₀, hparent₀⟩ := Polyhedral.Geometry.exists_complex_finite_convexHulls V
  have hdim₀ : ∀ t ∈ T₀.faces, t.card ≤ d + 1 := by
    intro t ht
    obtain ⟨s, hts⟩ := hparent₀ t ht
    exact ((T₀.indep ht).card_le_card_of_subset_affineSpan
      (fun x hx => convexHull_subset_affineSpan _ (hts (subset_convexHull ℝ _ hx)))).trans
      (Finset.card_image_le.trans (hd s.val s.property))
  obtain ⟨T, hT, hspace, href, hdim, hrestr⟩ :=
    DifferentialGeometry.Topology.SimplicialComplex.Refinement.exists_subdivision_containing_simplices T₀ hT₀ V hV hdim₀
  have hT₀image : T₀.space = f '' K.space := by
    rw [hspace₀]
    ext y
    constructor
    · intro hy
      obtain ⟨s, hs⟩ := mem_iUnion.mp hy
      rw [← himage s] at hs
      exact image_mono (K.convexHull_subset_space s.property) hs
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
      exact mem_iUnion.mpr ⟨⟨s, hs⟩, (himage ⟨s, hs⟩).subset (mem_image_of_mem _ hxs)⟩
  refine ⟨T, hT, hspace.trans hT₀image, hdim, ?_, ?_⟩
  · intro s hs
    rw [himage ⟨s, hs⟩, hrestr ⟨s, hs⟩, inter_eq_right.mpr]
    rw [hspace₀]
    exact subset_iUnion (fun i => convexHull ℝ (V i : Set F)) ⟨s, hs⟩
  · intro t ht
    obtain ⟨u, hu, htu⟩ := href t ht
    obtain ⟨s, hus⟩ := hparent₀ u hu
    exact ⟨s.val, s.property, (htu.trans hus).trans (himage s).symm.subset⟩

structure FacewiseAffineInverse (K : SimplicialComplex ℝ E) (f : E → F) where
  inverse : K.faces → F →ᵃ[ℝ] E
  left_inverse : ∀ s : K.faces, ∀ x ∈ convexHull ℝ (s.val : Set E), inverse s (f x) = x

namespace FacewiseAffineInverse

variable {K : SimplicialComplex ℝ E} {f : E → F}

omit [DecidableEq E] [DecidableEq F] in
theorem map_mem (B : FacewiseAffineInverse K f) (s : K.faces)
    {y : F} (hy : y ∈ f '' convexHull ℝ (s.val : Set E)) :
    B.inverse s y ∈ convexHull ℝ (s.val : Set E) := by
  classical
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [B.left_inverse s x hx]

omit [DecidableEq E] [DecidableEq F] in
theorem right_inverse (B : FacewiseAffineInverse K f) (s : K.faces)
    {y : F} (hy : y ∈ f '' convexHull ℝ (s.val : Set E)) :
    f (B.inverse s y) = y := by
  classical
  obtain ⟨x, hx, rfl⟩ := hy
  rw [B.left_inverse s x hx]

omit [DecidableEq E] [DecidableEq F] in
theorem injOn (B : FacewiseAffineInverse K f) (s : K.faces) :
    InjOn (B.inverse s) (f '' convexHull ℝ (s.val : Set E)) := by
  classical
  intro x hx y hy hxy
  have he := congrArg f hxy
  rwa [B.right_inverse s hx, B.right_inverse s hy] at he

end FacewiseAffineInverse

omit [DecidableEq E] [DecidableEq F] in
theorem exists_facewiseAffineInverse (K : SimplicialComplex ℝ E) (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E))) :
    Nonempty (FacewiseAffineInverse K f) := by
  classical
  have hex (s : K.faces) : ∃ B : F →ᵃ[ℝ] E,
      ∀ x ∈ convexHull ℝ (s.val : Set E), B (f x) = x := by
    obtain ⟨A, hA⟩ := hf s.val s.property
    have hAi : InjOn A (convexHull ℝ (s.val : Set E)) := by
      intro x hx y hy hxy
      exact hinj s.val s.property hx hy ((hA hx).trans (hxy.trans (hA hy).symm))
    obtain ⟨B, hBA, _⟩ := Maps.exists_affine_inverse_on_affineSpan (K.nonempty_of_mem_faces s.property)
      A (Maps.affineIndependent_of_injOn_convexHull (K.indep s.property) A hAi)
    exact ⟨B, fun x hx => by rw [hA hx]; exact hBA x (convexHull_subset_affineSpan _ hx)⟩
  choose B hB using hex
  exact ⟨⟨B, hB⟩⟩

end

end

section

open Set _root_.Geometry

noncomputable section

variable {E F : Type*} [DecidableEq E] [DecidableEq F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [DecidableEq F] in
theorem convexHull_inter_subset_filter_of_vertexRestriction
    (T : SimplicialComplex ℝ F) (S : Set F) [DecidablePred (· ∈ S)]
    (hS : (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T S).space = S)
    {t : Finset F} (ht : t ∈ T.faces) :
    convexHull ℝ (t : Set F) ∩ S ⊆
      convexHull ℝ ((t.filter (fun y => y ∈ S) : Finset F) : Set F) := by
  classical
  intro x hx
  have hxS : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T S).space := hS.symm ▸ hx.2
  obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.mp hxS
  have h := T.inter_subset_convexHull ht hu.1 ⟨hx.1, hxu⟩
  exact convexHull_mono (fun y hy => by exact Finset.mem_filter.mpr ⟨hy.1, hu.2 hy.2⟩) h

namespace FacewiseAffineInverse

variable {K : SimplicialComplex ℝ E} {f : E → F}

def localPullback (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) (s : K.faces) : SimplicialComplex ℝ E :=
  Maps.injectiveImageComplex (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))) (B.inverse s)
    (fun _ _ => ⟨B.inverse s, fun _ _ => rfl⟩)
    (fun _ hx _ hy hxy => B.injOn s ((hT s).subset hx) ((hT s).subset hy) hxy)

omit [DecidableEq F] in
theorem localPullback_space (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) (s : K.faces) :
    (B.localPullback T hT s).space = convexHull ℝ (s.val : Set E) := by
  classical
  erw [localPullback, Maps.injectiveImageComplex_space, hT s]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact B.map_mem s hy
  · intro hx
    exact ⟨f x, mem_image_of_mem _ hx, B.left_inverse s x hx⟩

omit [DecidableEq F] in
theorem localPullback_image_face (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) (s : K.faces) {t : Finset F}
    (ht : t ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).faces) :
    f '' convexHull ℝ (t.image (B.inverse s) : Set E) = convexHull ℝ (t : Set F) := by
  classical
  rw [Finset.coe_image, ← (B.inverse s).image_convexHull, Set.image_image]
  have hr : EqOn (f ∘ B.inverse s) id (convexHull ℝ (t : Set F)) := by
    intro y hy
    exact B.right_inverse s ((hT s).subset
      ((DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T _).convexHull_subset_space ht hy))
  exact (Set.image_congr hr).trans (Set.image_id _)

theorem localPullback_face_image (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (s : K.faces) {t : Finset F}
    (ht : t ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).faces) :
    (t.image (B.inverse s)).image f = t := by
  rw [Finset.image_image]
  ext y
  simp only [Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [B.right_inverse s (ht.2 hz)]
  · intro hy
    exact ⟨y, hy, B.right_inverse s (ht.2 hy)⟩

omit [DecidableEq F] in
theorem localPullback_inter_subset_convexHull
    (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E))
    (a b : K.faces) {s t : Finset E}
    (hs : s ∈ (B.localPullback T hT a).faces)
    (ht : t ∈ (B.localPullback T hT b).faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  classical
  intro x hx
  have hxa : x ∈ convexHull ℝ (a.val : Set E) := (B.localPullback_space T hT a).subset
    ((B.localPullback T hT a).convexHull_subset_space hs hx.1)
  have hxb : x ∈ convexHull ℝ (b.val : Set E) := (B.localPullback_space T hT b).subset
    ((B.localPullback T hT b).convexHull_subset_space ht hx.2)
  let v := a.val ∩ b.val
  have hxv : x ∈ convexHull ℝ (v : Set E) := by
    simpa only [v, Finset.coe_inter] using K.inter_subset_convexHull a.property b.property ⟨hxa, hxb⟩
  have hvne : v.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hxv
    simp at hxv
  let c : K.faces := ⟨v, K.down_closed a.property Finset.inter_subset_left hvne⟩
  have hfxc : f x ∈ f '' convexHull ℝ (c.val : Set E) := mem_image_of_mem _ hxv
  obtain ⟨u, hu, rfl⟩ := hs
  obtain ⟨w, hw, rfl⟩ := ht
  have hfxu : f x ∈ convexHull ℝ (u : Set F) :=
    (B.localPullback_image_face T hT a hu).subset (mem_image_of_mem _ hx.1)
  have hfxw : f x ∈ convexHull ℝ (w : Set F) :=
    (B.localPullback_image_face T hT b hw).subset (mem_image_of_mem _ hx.2)
  let u' := u.filter (fun y => y ∈ f '' convexHull ℝ (c.val : Set E))
  have hfxu' : f x ∈ convexHull ℝ (u' : Set F) :=
    convexHull_inter_subset_filter_of_vertexRestriction T _ (hT c) hu.1 ⟨hfxu, hfxc⟩
  have hu'ne : u'.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hfxu'
    simp at hfxu'
  have hu'T : u' ∈ T.faces := T.down_closed hu.1 (Finset.filter_subset _ _) hu'ne
  have hfxr : f x ∈ convexHull ℝ ((u' ∩ w : Finset F) : Set F) := by
    simpa only [Finset.coe_inter] using T.inter_subset_convexHull hu'T hw.1 ⟨hfxu', hfxw⟩
  have hxr : x ∈ convexHull ℝ ((u' ∩ w).image (B.inverse a) : Set E) := by
    rw [Finset.coe_image, ← (B.inverse a).image_convexHull]
    exact ⟨f x, hfxr, B.left_inverse a x hxa⟩
  apply convexHull_mono (s := ((u' ∩ w).image (B.inverse a) : Set E)) ?_ hxr
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  have hyu := Finset.mem_filter.mp (Finset.mem_inter.mp hy).1
  have hyw := (Finset.mem_inter.mp hy).2
  obtain ⟨p, hp, hpy⟩ := hyu.2
  have hpa : p ∈ convexHull ℝ (a.val : Set E) := convexHull_mono Finset.inter_subset_left hp
  have hpb : p ∈ convexHull ℝ (b.val : Set E) := convexHull_mono Finset.inter_subset_right hp
  have hsame : B.inverse a y = B.inverse b y := by
    rw [← hpy, B.left_inverse a p hpa, B.left_inverse b p hpb]
  exact ⟨Finset.mem_image.mpr ⟨y, hyu.1, rfl⟩, Finset.mem_image.mpr ⟨y, hyw, hsame.symm⟩⟩

def pullbackComplex (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) : SimplicialComplex ℝ E where
  faces := ⋃ s : K.faces, (B.localPullback T hT s).faces
  isRelLowerSet_faces := by
    intro t ht
    obtain ⟨s, hs⟩ := mem_iUnion.mp ht
    exact ⟨(B.localPullback T hT s).nonempty_of_mem_faces hs, fun u hut hu =>
      mem_iUnion.mpr ⟨s, (B.localPullback T hT s).down_closed hs hut hu⟩⟩
  indep := by
    intro t ht
    obtain ⟨s, hs⟩ := mem_iUnion.mp ht
    exact (B.localPullback T hT s).indep hs
  inter_subset_convexHull := by
    intro s t hs ht
    obtain ⟨a, ha⟩ := mem_iUnion.mp hs
    obtain ⟨b, hb⟩ := mem_iUnion.mp ht
    exact B.localPullback_inter_subset_convexHull T hT a b ha hb

omit [DecidableEq F] in
theorem pullbackComplex_space (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) :
    (B.pullbackComplex T hT).space = K.space := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨s, hs⟩ := mem_iUnion.mp ht
    exact K.convexHull_subset_space s.property ((B.localPullback_space T hT s).subset
      ((B.localPullback T hT s).convexHull_subset_space hs hxt))
  · intro hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    have hxL := (B.localPullback_space T hT ⟨s, hs⟩).symm.subset hxs
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.mp hxL
    exact (B.pullbackComplex T hT).convexHull_subset_space (mem_iUnion.mpr ⟨⟨s, hs⟩, ht⟩) hxt

omit [DecidableEq F] in
theorem pullbackComplex_refines (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) :
    DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines (B.pullbackComplex T hT) K := by
  classical
  intro t ht
  obtain ⟨s, hs⟩ := mem_iUnion.mp ht
  exact ⟨s.val, s.property, fun x hx => (B.localPullback_space T hT s).subset
    ((B.localPullback T hT s).convexHull_subset_space hs hx)⟩

omit [DecidableEq F] in
theorem pullbackComplex_finite_faces (B : FacewiseAffineInverse K f) (hK : K.faces.Finite)
    (T : SimplicialComplex ℝ F) (hTf : T.faces.Finite)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) :
    (B.pullbackComplex T hT).faces.Finite := by
  classical
  let := hK.fintype
  apply finite_iUnion
  intro s
  exact Maps.injectiveImageComplex_finite_faces _ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction_finite_faces T _ hTf) _ _ _

theorem pullbackComplex_face_image_mem (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) {t : Finset E}
    (ht : t ∈ (B.pullbackComplex T hT).faces) : t.image f ∈ T.faces := by
  obtain ⟨s, hs⟩ := mem_iUnion.mp ht
  obtain ⟨u, hu, rfl⟩ := hs
  rw [B.localPullback_face_image T s hu]
  exact hu.1

theorem pullbackComplex_surjective_faces (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E))
    (hparent : ∀ t ∈ T.faces, ∃ s ∈ K.faces,
      convexHull ℝ (t : Set F) ⊆ f '' convexHull ℝ (s : Set E)) :
    ∀ t ∈ T.faces, ∃ u ∈ (B.pullbackComplex T hT).faces, u.image f = t := by
  intro t ht
  obtain ⟨s, hs, hts⟩ := hparent t ht
  let a : K.faces := ⟨s, hs⟩
  have htJ : t ∈ (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (a.val : Set E))).faces :=
    ⟨ht, fun y hy => hts (subset_convexHull ℝ _ hy)⟩
  refine ⟨t.image (B.inverse a), mem_iUnion.mpr ⟨a, ?_⟩, B.localPullback_face_image T a htJ⟩
  exact ⟨t, htJ, rfl⟩

omit [DecidableEq F] in
theorem pullbackComplex_face_card_le (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) {d : ℕ}
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∀ t ∈ (B.pullbackComplex T hT).faces, t.card ≤ d + 1 := by
  classical
  exact (B.pullbackComplex_refines T hT).face_card_le hd

omit [DecidableEq F] in
theorem pullbackComplex_parent_vertexRestriction_space
    (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E)) (a : K.faces) :
    (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction (B.pullbackComplex T hT) (convexHull ℝ (a.val : Set E))).space =
      convexHull ℝ (a.val : Set E) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact convexHull_min hs.2 (convex_convexHull ℝ _) hxs
  · intro hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp
      ((B.localPullback_space T hT a).symm.subset hx)
    apply SimplicialComplex.mem_space_iff.mpr
    refine ⟨s, ⟨mem_iUnion.mpr ⟨a, hs⟩, ?_⟩, hxs⟩
    intro y hy
    exact (B.localPullback_space T hT a).subset ((B.localPullback T hT a).subset_space hs hy)

omit [DecidableEq F] in
theorem pullbackComplex_subcomplex_space
    (B : FacewiseAffineInverse K f) (T : SimplicialComplex ℝ F)
    (hT : ∀ s : K.faces, (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction T (f '' convexHull ℝ (s.val : Set E))).space =
      f '' convexHull ℝ (s.val : Set E))
    (D : SimplicialComplex ℝ E) (hDK : D.faces ⊆ K.faces) :
    (DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction (B.pullbackComplex T hT) D).space = D.space := by
  classical
  have hsub : D.space ⊆ K.space := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
    exact K.convexHull_subset_space (hDK hs) hxs
  have hcompat : ∀ s ∈ D.faces,
      (DifferentialGeometry.Topology.SimplicialComplex.Stellar.vertexRestriction (B.pullbackComplex T hT) (convexHull ℝ (s : Set E))).space =
        (B.pullbackComplex T hT).space ∩ convexHull ℝ (s : Set E) := by
    intro s hs
    rw [B.pullbackComplex_parent_vertexRestriction_space T hT ⟨s, hDK hs⟩,
      B.pullbackComplex_space T hT, inter_eq_right.mpr (K.convexHull_subset_space (hDK hs))]
  rw [DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_space_of_compatible _ _ hcompat, B.pullbackComplex_space T hT,
    inter_eq_right.mpr hsub]

end FacewiseAffineInverse

omit [DecidableEq E] in
theorem exists_compatible_simplicial_refinement [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ L : SimplicialComplex ℝ E, ∃ T : SimplicialComplex ℝ F,
      L.faces.Finite ∧ T.faces.Finite ∧ L.space = K.space ∧ T.space = f '' K.space ∧
      DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines L K ∧ (∀ s ∈ L.faces, s.card ≤ d + 1) ∧
      (∀ t ∈ T.faces, t.card ≤ d + 1) ∧
      (∀ s ∈ L.faces, s.image f ∈ T.faces) ∧
      (∀ t ∈ T.faces, ∃ s ∈ L.faces, s.image f = t) ∧
      (∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) ∧
      (∀ s ∈ L.faces, InjOn f (convexHull ℝ (s : Set E))) := by
  classical
  obtain ⟨T, hTf, hTspace, hTdim, hTcompat, hTparent⟩ :=
    exists_compatible_image_triangulation K hK f hf hinj hd
  obtain ⟨B⟩ := exists_facewiseAffineInverse K f hf hinj
  let hT := fun s : K.faces => hTcompat s.val s.property
  let L := B.pullbackComplex T hT
  have href : DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines L K := B.pullbackComplex_refines T hT
  refine ⟨L, T, B.pullbackComplex_finite_faces hK T hTf hT, hTf,
    B.pullbackComplex_space T hT, hTspace, href, B.pullbackComplex_face_card_le T hT hd,
    hTdim, fun _ hs => B.pullbackComplex_face_image_mem T hT hs,
    B.pullbackComplex_surjective_faces T hT hTparent, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, ht, hst⟩ := href s hs
    obtain ⟨A, hA⟩ := hf t ht
    exact ⟨A, hA.mono hst⟩
  · intro s hs
    obtain ⟨t, ht, hst⟩ := href s hs
    exact (hinj t ht).mono hst

end

end

section

open Set _root_.Geometry

noncomputable section

variable {E F : Type*} [DecidableEq E] [DecidableEq F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def geometricSimplicialVertexMap (L : SimplicialComplex ℝ E) (T : SimplicialComplex ℝ F)
    (f : E → F) (hmap : ∀ s ∈ L.faces, s.image f ∈ T.faces) : L.vertices → T.vertices :=
  fun x => ⟨f x.val, by
    change {f x.val} ∈ T.faces
    simpa using hmap {x.val} x.property⟩

theorem geometricSimplicialVertexMap_face
    (L : SimplicialComplex ℝ E) (T : SimplicialComplex ℝ F)
    (f : E → F) (hmap : ∀ s ∈ L.faces, s.image f ∈ T.faces)
    {s : Finset L.vertices} (hs : s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L).faces) :
    s.image (geometricSimplicialVertexMap L T f hmap) ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex T).faces := by
  change (s.image (geometricSimplicialVertexMap L T f hmap)).image Subtype.val ∈ T.faces
  rw [Finset.image_comm (f := (Subtype.val : T.vertices → F))
    (g := geometricSimplicialVertexMap L T f hmap) (f' := (Subtype.val : L.vertices → E))
    (g' := f) (by intro a; rfl)]
  exact hmap (s.image Subtype.val) hs

theorem geometricSimplicialVertexMap_image_complex
    (L : SimplicialComplex ℝ E) (T : SimplicialComplex ℝ F)
    (f : E → F) (hmap : ∀ s ∈ L.faces, s.image f ∈ T.faces)
    (honto : ∀ t ∈ T.faces, ∃ s ∈ L.faces, s.image f = t) :
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L).map (geometricSimplicialVertexMap L T f hmap) =
      DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex T := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact geometricSimplicialVertexMap_face L T f hmap hs
  · intro ht
    obtain ⟨u, hu, hut⟩ := honto (t.image Subtype.val) ht
    have hu' : u ∈ ((DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L).map Subtype.val).faces :=
      (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex_map L).symm ▸ hu
    obtain ⟨s, hs, hsu⟩ := hu'
    refine ⟨s, hs, ?_⟩
    change s.image (geometricSimplicialVertexMap L T f hmap) = t
    apply Finset.image_injective Subtype.val_injective
    rw [Finset.image_comm (f := (Subtype.val : T.vertices → F))
      (g := geometricSimplicialVertexMap L T f hmap) (f' := (Subtype.val : L.vertices → E))
      (g' := f) (by intro a; rfl)]
    change s.image Subtype.val = u at hsu
    rw [hsu, hut]

theorem geometricSimplicialVertexMap_injOn_face
    (L : SimplicialComplex ℝ E) (T : SimplicialComplex ℝ F)
    (f : E → F) (hmap : ∀ s ∈ L.faces, s.image f ∈ T.faces)
    (hinj : ∀ s ∈ L.faces, InjOn f (convexHull ℝ (s : Set E))) :
    ∀ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L).faces,
      (s : Set L.vertices).InjOn (geometricSimplicialVertexMap L T f hmap) := by
  intro s hs x hx y hy hxy
  apply Subtype.ext
  apply hinj (s.image Subtype.val) hs
    (subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
    (subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))
  exact congrArg Subtype.val hxy

theorem geometricSimplicialVertexMap_evaluation
    (L : SimplicialComplex ℝ E) (T : SimplicialComplex ℝ F)
    [Fintype L.vertices] [Fintype T.vertices]
    (f : E → F) (hmap : ∀ s ∈ L.faces, s.image f ∈ T.faces)
    (hf : ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    {x : L.vertices → ℝ} (hx : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L)).space) :
    f (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val x) =
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (geometricSimplicialVertexMap L T f hmap) x) := by
  rw [DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_vertexPushforward]
  obtain ⟨s, hs, hxs⟩ := (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mem_space _ _).mp hx
  obtain ⟨A, hA⟩ := hf (s.image Subtype.val) hs
  have hxgeom : DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val x ∈ convexHull ℝ (s.image Subtype.val : Set E) :=
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_image_face Subtype.val s).subset (mem_image_of_mem _ hxs)
  rw [hA hxgeom]
  apply AffineMap.eqOn_affineSpan
    (f := A.comp (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation (Subtype.val : L.vertices → E)).toAffineMap)
    (g := (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation (Subtype.val ∘ geometricSimplicialVertexMap L T f hmap)).toAffineMap)
    (s := (s.image (fun i => Pi.single i (1 : ℝ)) : Set (L.vertices → ℝ)))
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    change A (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val (Pi.single i 1)) =
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation (Subtype.val ∘ geometricSimplicialVertexMap L T f hmap) (Pi.single i 1)
    rw [DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_single, DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_single]
    exact (hA (subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩))).symm
  · exact convexHull_subset_affineSpan _ hxs

theorem geometricSimplicialVertexMap_fiber_iff
    [FiniteDimensional ℝ F]
    (L : SimplicialComplex ℝ E) (T : SimplicialComplex ℝ F)
    [Fintype L.vertices] [Finite T.vertices]
    (f : E → F) (hmap : ∀ s ∈ L.faces, s.image f ∈ T.faces)
    (hf : ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    {x y : L.vertices → ℝ}
    (hx : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L)).space)
    (hy : y ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L)).space) :
    f (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val x) = f (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val y) ↔
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (geometricSimplicialVertexMap L T f hmap) x =
        DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (geometricSimplicialVertexMap L T f hmap) y := by
  classical
  let : Fintype ↑T.vertices := Fintype.ofFinite ↑T.vertices
  rw [geometricSimplicialVertexMap_evaluation L T f hmap hf hx,
    geometricSimplicialVertexMap_evaluation L T f hmap hf hy]
  have hm : (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L).map (geometricSimplicialVertexMap L T f hmap) ≤
      DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex T := by
    rintro s ⟨t, ht, rfl⟩
    exact geometricSimplicialVertexMap_face L T f hmap ht
  have hmem {z : L.vertices → ℝ} (hz : z ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L)).space) :
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (geometricSimplicialVertexMap L T f hmap) z ∈
        (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex T)).space :=
    DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mono hm ((DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_image_space _ _).subset (mem_image_of_mem _ hz))
  exact ⟨fun h => DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_injOn_space (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex T) Subtype.val
    Subtype.val_injective T (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex_map T).symm (hmem hx) (hmem hy) h,
    congrArg (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val)⟩

theorem exists_compatible_abstract_simplicial_refinement [FiniteDimensional ℝ F]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ L : SimplicialComplex ℝ E, ∃ T : SimplicialComplex ℝ F, ∃ q : L.vertices → T.vertices,
      L.faces.Finite ∧ T.faces.Finite ∧ L.space = K.space ∧ T.space = f '' K.space ∧
      DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines L K ∧ (∀ s ∈ L.faces, s.card ≤ d + 1) ∧
      (∀ t ∈ T.faces, t.card ≤ d + 1) ∧
      (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L).map q = DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex T ∧
      (∀ s ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L).faces, (s : Set L.vertices).InjOn q) ∧
      (∀ x : L.vertices, (q x).val = f x.val) ∧
      (∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E))) := by
  obtain ⟨L, T, hL, hT, hspaceL, hspaceT, href, hdimL, hdimT, hmap, honto, hAff, hinjL⟩ :=
    exists_compatible_simplicial_refinement K hK f hf hinj hd
  exact ⟨L, T, geometricSimplicialVertexMap L T f hmap,
    hL, hT, hspaceL, hspaceT, href, hdimL, hdimT,
    geometricSimplicialVertexMap_image_complex L T f hmap honto,
    geometricSimplicialVertexMap_injOn_face L T f hmap hinjL, fun _ => rfl, hAff⟩

end

end

section

open Set _root_.Geometry _root_.Topology

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def realizedPolyhedralQuotientMap
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space → (subcomplexQuotientComplex P D q).space :=
  subcomplexQuotientMap P D q ∘ (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P).symm

theorem continuous_realizedPolyhedralQuotientMap
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    Continuous (realizedPolyhedralQuotientMap P D q) :=
  (DifferentialGeometry.Topology.SimplicialComplex.Realization.continuous_standardVertexMap _ _).comp (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P).symm.continuous

theorem surjective_realizedPolyhedralQuotientMap
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    Function.Surjective (realizedPolyhedralQuotientMap P D q) :=
  (DifferentialGeometry.Topology.SimplicialComplex.Realization.surjective_standardVertexMap _ _).comp (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P).symm.surjective

theorem isQuotientMap_realizedPolyhedralQuotientMap
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    IsQuotientMap (realizedPolyhedralQuotientMap P D q) :=
  IsQuotientMap.of_surjective_continuous (surjective_realizedPolyhedralQuotientMap P D q)
    (continuous_realizedPolyhedralQuotientMap P D q)

@[simp] theorem realizedPolyhedralQuotientMap_subdivision
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ)
    (x : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric P))).space) :
    realizedPolyhedralQuotientMap P D q (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P x) =
      subcomplexQuotientMap P D q x := by
  simp [realizedPolyhedralQuotientMap]

theorem realizedPolyhedralQuotientMap_fiber_iff
    (P D : PreAbstractSimplicialComplex ι) (hDP : D ≤ P) (q : ι → κ)
    (hq : ∀ s ∈ D.faces, (s : Set ι).InjOn q)
    (x y : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space) :
    realizedPolyhedralQuotientMap P D q x = realizedPolyhedralQuotientMap P D q y ↔
      x = y ∨
        (x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization D).space ∧ y.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization D).space ∧
          DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward q x.val = DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward q y.val) := by
  let e := DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P
  have hxe : DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricEvaluation (e.symm x).val = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  have hye : DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricEvaluation (e.symm y).val = y.val :=
    congrArg Subtype.val (e.apply_symm_apply y)
  have hxD : x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization D).space ↔
      (e.symm x).val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric D))).space := by
    have h := DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph_mem_subcomplex_iff P D hDP (e.symm x)
    simpa only [show DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P = e from rfl,
      e.apply_symm_apply] using h
  have hyD : y.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization D).space ↔
      (e.symm y).val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric D))).space := by
    have h := DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph_mem_subcomplex_iff P D hDP (e.symm y)
    simpa only [show DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P = e from rfl,
      e.apply_symm_apply] using h
  change subcomplexQuotientMap P D q (e.symm x) = subcomplexQuotientMap P D q (e.symm y) ↔ _
  rw [subcomplexQuotientMap_fiber_iff P D hDP q hq]
  constructor
  · rintro (hxy | ⟨hxA, hyA, hxy⟩)
    · exact Or.inl (e.symm.injective hxy)
    · refine Or.inr ⟨hxD.mpr hxA, hyD.mpr hyA, ?_⟩
      have he := (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleFaceImage_eq_iff D q hq hxA hyA).mp hxy
      rwa [hxe, hye] at he
  · rintro (rfl | ⟨hxA, hyA, hxy⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hxD.mp hxA, hyD.mp hyA, ?_⟩
      apply (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleFaceImage_eq_iff D q hq (hxD.mp hxA) (hyD.mp hyA)).mpr
      rwa [hxe, hye]

def realizedPolyhedralQuotientHomeomorph
    (P D : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    Quotient (Setoid.ker (realizedPolyhedralQuotientMap P D q)) ≃ₜ
      (subcomplexQuotientComplex P D q).space :=
  (isQuotientMap_realizedPolyhedralQuotientMap P D q).homeomorph
    (f := ⟨realizedPolyhedralQuotientMap P D q, continuous_realizedPolyhedralQuotientMap P D q⟩)

def realizedQuotientImageComplex (D J : PreAbstractSimplicialComplex ι) (q : ι → κ) :
    SimplicialComplex ℝ ((Finset (Finset κ) ⊕ Finset (Finset ι)) → ℝ) :=
  DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization ((abstractBarycentric (abstractBarycentric J)).map
    (quotientFaceLabel D.faces (fun s : Finset ι => s.image q)))

theorem realizedQuotientImageComplex_faces_subset
    (P D J : PreAbstractSimplicialComplex ι) (hJP : J ≤ P) (q : ι → κ) :
    (realizedQuotientImageComplex D J q).faces ⊆ (subcomplexQuotientComplex P D q).faces := by
  rintro _ ⟨s, ⟨t, ht, rfl⟩, rfl⟩
  exact ⟨_, ⟨t, abstractBarycentric_mono (abstractBarycentric_mono hJP) ht, rfl⟩, rfl⟩

theorem realizedQuotientImageComplex_face_card_le
    (D J : PreAbstractSimplicialComplex ι) (q : ι → κ) {r : ℕ}
    (hr : ∀ s ∈ J.faces, s.card ≤ r) :
    ∀ s ∈ (realizedQuotientImageComplex D J q).faces, s.card ≤ r := by
  apply DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_face_card_le
  rintro _ ⟨s, hs, rfl⟩
  exact (Finset.card_image_le).trans
    (abstractBarycentric_face_card_le _ (abstractBarycentric_face_card_le J hr) s hs)

theorem realizedQuotientImageComplex_space
    (P D J : PreAbstractSimplicialComplex ι) (hJP : J ≤ P) (q : ι → κ) :
    (realizedQuotientImageComplex D J q).space =
      (fun x : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space => (realizedPolyhedralQuotientMap P D q x).val) ''
        {x | x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization J).space} := by
  rw [show (realizedQuotientImageComplex D J q).space =
    DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward (quotientFaceLabel D.faces (fun s : Finset ι => s.image q)) ''
      (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric J))).space from
        (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_image_space _ _).symm]
  let e := DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxP := DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mono
      (abstractBarycentric_mono (abstractBarycentric_mono hJP)) hx
    let x' : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric P))).space := ⟨x, hxP⟩
    refine ⟨e x', (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph_mem_subcomplex_iff P J hJP x').mpr hx, ?_⟩
    exact congrArg Subtype.val (realizedPolyhedralQuotientMap_subdivision P D q x')
  · rintro ⟨x, hx, rfl⟩
    change x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization J).space at hx
    refine ⟨(e.symm x).val, ?_, rfl⟩
    apply (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph_mem_subcomplex_iff P J hJP (e.symm x)).mp
    simpa only [show DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P = e from rfl,
      e.apply_symm_apply] using hx

theorem exists_descended_map_realizedPolyhedralQuotient
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (P D : PreAbstractSimplicialComplex ι) (hDP : D ≤ P) (q : ι → κ)
    (hq : ∀ s ∈ D.faces, (s : Set ι).InjOn q)
    (F : C((DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space, Y))
    (hF : ∀ x y : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space,
      x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization D).space → y.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization D).space →
      (F x = F y ↔ DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward q x.val = DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward q y.val)) :
    ∃ G : C((subcomplexQuotientComplex P D q).space, Y),
      (∀ x, G (realizedPolyhedralQuotientMap P D q x) = F x) ∧
      IsClosedEmbedding (fun z : realizedPolyhedralQuotientMap P D q ''
        {x | x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization D).space} => G z.val) := by
  let Q := realizedPolyhedralQuotientMap P D q
  have hQs : Function.Surjective Q := surjective_realizedPolyhedralQuotientMap P D q
  let G : (subcomplexQuotientComplex P D q).space → Y := fun z => F (Function.surjInv hQs z)
  have hfactor : ∀ x, G (Q x) = F x := by
    intro x
    have he := Function.surjInv_eq hQs (Q x)
    rcases (realizedPolyhedralQuotientMap_fiber_iff P D hDP q hq _ _).mp he with
      heq | ⟨hxA, hyA, heq⟩
    · exact congrArg F heq
    · exact (hF _ _ hxA hyA).mpr heq
  have hGc : Continuous G := by
    apply (isQuotientMap_realizedPolyhedralQuotientMap P D q).continuous_iff.mpr
    have he : G ∘ Q = F := funext hfactor
    rw [show G ∘ realizedPolyhedralQuotientMap P D q = F from he]
    exact F.continuous
  let S : Set (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space := {x | x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization D).space}
  have hSc : IsCompact S :=
    ((DifferentialGeometry.Topology.SimplicialComplex.Realization.isCompact_standardRealization_space D).isClosed.preimage continuous_subtype_val).isCompact
  have hQSc : IsCompact (Q '' S) := hSc.image (continuous_realizedPolyhedralQuotientMap P D q)
  let : CompactSpace (Q '' S) := isCompact_iff_compactSpace.mp hQSc
  refine ⟨⟨G, hGc⟩, hfactor, Continuous.isClosedEmbedding
    (hGc.comp continuous_subtype_val) ?_⟩
  intro z w hzw
  obtain ⟨x, hx, hxz⟩ := z.property
  obtain ⟨y, hy, hyw⟩ := w.property
  change Q x = z.val at hxz
  change Q y = w.val at hyw
  have hxy : F x = F y := by
    rw [← hfactor x, ← hfactor y, hxz, hyw]
    exact hzw
  apply Subtype.ext
  rw [← hxz, ← hyw]
  exact (realizedPolyhedralQuotientMap_fiber_iff P D hDP q hq x y).mpr
    (Or.inr ⟨hx, hy, (hF x y hx hy).mp hxy⟩)

end

end

section

open Set _root_.Geometry _root_.Topology

noncomputable section

variable {E F : Type*} [DecidableEq E] [DecidableEq F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def hasFacewiseAffineSections (K J : SimplicialComplex ℝ E)
    (Q R : SimplicialComplex ℝ F) (q : K.space → Q.space) : Prop :=
  ∀ t ∈ R.faces, ∃ s ∈ J.faces, ∃ B : F →ᵃ[ℝ] E,
    ∀ y ∈ convexHull ℝ (t : Set F), ∃ x : K.space,
      x.val = B y ∧ x.val ∈ convexHull ℝ (s : Set E) ∧ (q x).val = y

def ambientVertexSubcomplex (K D : SimplicialComplex ℝ E) :
    PreAbstractSimplicialComplex K.vertices where
  faces := {s | s.image Subtype.val ∈ D.faces}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨Finset.image_nonempty.mp (D.nonempty_of_mem_faces hs), ?_⟩
    intro t hts ht
    exact D.down_closed hs (Finset.image_subset_image hts) (Finset.image_nonempty.mpr ht)

omit [FiniteDimensional ℝ E] in
theorem ambientVertexSubcomplex_le (K D : SimplicialComplex ℝ E)
    (hDK : D.faces ⊆ K.faces) : ambientVertexSubcomplex K D ≤ DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex K :=
  fun _ hs => hDK hs

omit [FiniteDimensional ℝ E] in
theorem ambientVertexSubcomplex_map (K D : SimplicialComplex ℝ E)
    (hDK : D.faces ⊆ K.faces) :
    ((ambientVertexSubcomplex K D).map Subtype.val).faces = D.faces := by
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hs
    let j : s → K.vertices := fun x => ⟨x.val, K.down_closed (hDK hs)
      (Finset.singleton_subset_iff.mpr x.property) (Finset.singleton_nonempty _)⟩
    let t : Finset K.vertices := s.attach.image j
    have ht : t.image Subtype.val = s := by
      change (s.attach.image j).image Subtype.val = s
      rw [Finset.image_image]
      exact Finset.attach_image_val
    refine ⟨t, ?_, ht⟩
    change t.image Subtype.val ∈ D.faces
    rwa [ht]

theorem vertexEvaluation_mem_ambientVertexSubcomplex_iff
    (K D : SimplicialComplex ℝ E) [Fintype K.vertices]
    (hDK : D.faces ⊆ K.faces) {x : K.vertices → ℝ}
    (hx : x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex K)).space) :
    DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val x ∈ D.space ↔
      x ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (ambientVertexSubcomplex K D)).space := by
  have himage := DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_image_space (ambientVertexSubcomplex K D)
    Subtype.val D (ambientVertexSubcomplex_map K D hDK).symm
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := himage.symm.subset h
    have hyK := DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization_mono (ambientVertexSubcomplex_le K D hDK) hy
    have hyx := DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_injOn_space (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex K) Subtype.val
      Subtype.val_injective K (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex_map K).symm hyK hx he
    exact hyx ▸ hy
  · intro h
    exact himage.subset (mem_image_of_mem _ h)

theorem exists_euclidean_complex_model {ι : Type*} [Finite ι]
    (K : SimplicialComplex ℝ (ι → ℝ)) (hK : K.faces.Finite) {d : ℕ}
    (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ n : ℕ, ∃ Q : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      Q.faces.Finite ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧ Nonempty (K.space ≃ₜ Q.space) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e₀ : (ι → ℝ) ≃L[ℝ] (Fin (Fintype.card ι) → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin (Fintype.card ι) => ℝ) (Fintype.equivFin ι)
  let e := e₀.trans (EuclideanSpace.equiv (Fin (Fintype.card ι)) ℝ).symm
  let ha : ∀ s ∈ K.faces, ∃ A : (ι → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card ι)),
      EqOn e.toHomeomorph A (convexHull ℝ (s : Set (ι → ℝ))) :=
    fun _ _ => ⟨e.toLinearEquiv.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  let Q := Maps.homeomorphImageComplex K e.toHomeomorph ha
  have hspace : Q.space = e.toHomeomorph '' K.space := Maps.homeomorphImageComplex_space K _ ha
  refine ⟨Fintype.card ι, Q, Maps.homeomorphImageComplex_finite_faces K hK _ ha,
    Maps.homeomorphImageComplex_face_card_le K _ ha hd, ?_⟩
  exact ⟨(e.toHomeomorph.image K.space).trans (Homeomorph.setCongr hspace.symm)⟩

omit [DecidableEq E] [DecidableEq F] in
theorem exists_geometric_polyhedral_quotient_full
    (K D : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hDK : D.faces ⊆ K.faces)
    (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ n : ℕ, ∃ Q : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ q : C(K.space, Q.space),
      Q.faces.Finite ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧ IsQuotientMap q ∧
      (∀ x y : K.space, q x = q y ↔
        x = y ∨ (x.val ∈ D.space ∧ y.val ∈ D.space ∧ f x.val = f y.val)) ∧
      (∀ J : SimplicialComplex ℝ E, J.faces ⊆ K.faces →
        ∃ R : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
          R.faces ⊆ Q.faces ∧ R.space = (fun x : K.space => (q x).val) '' {x | x.val ∈ J.space} ∧
          (∀ r : ℕ, (∀ s ∈ J.faces, s.card ≤ r) → ∀ s ∈ R.faces, s.card ≤ r) ∧
          hasFacewiseAffineSections K J Q R q) ∧
      hasNondegeneratePLSubdivision K (fun x => (q x).val) := by
  classical
  obtain ⟨T, hTf, hTspace, hTdim, hTcompat, hTparent⟩ :=
    exists_compatible_image_triangulation K hK f hf hinj hd
  obtain ⟨B⟩ := exists_facewiseAffineInverse K f hf hinj
  let hT := fun s : K.faces => hTcompat s.val s.property
  let L := B.pullbackComplex T hT
  let J := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction L D
  have hL : L.faces.Finite := B.pullbackComplex_finite_faces hK T hTf hT
  have hLspace : L.space = K.space := B.pullbackComplex_space T hT
  have hJspace : J.space = D.space := B.pullbackComplex_subcomplex_space T hT D hDK
  have hJL : J.faces ⊆ L.faces := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_faces_subset L D
  have href : DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.simplicialRefines L K := B.pullbackComplex_refines T hT
  have hmap : ∀ s ∈ L.faces, s.image f ∈ T.faces :=
    fun _ hs => B.pullbackComplex_face_image_mem T hT hs
  have hfL : ∀ s ∈ L.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := href s hs
    obtain ⟨A, hA⟩ := hf t ht
    exact ⟨A, hA.mono hst⟩
  have hinjL : ∀ s ∈ L.faces, InjOn f (convexHull ℝ (s : Set E)) := by
    intro s hs
    obtain ⟨t, ht, hst⟩ := href s hs
    exact (hinj t ht).mono hst
  let : Fintype L.vertices := (DifferentialGeometry.Topology.SimplicialComplex.Realization.finite_vertices_of_finite_faces L hL).fintype
  let : Fintype T.vertices := (DifferentialGeometry.Topology.SimplicialComplex.Realization.finite_vertices_of_finite_faces T hTf).fintype
  let P := DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex L
  let A := ambientVertexSubcomplex L J
  let v := geometricSimplicialVertexMap L T f hmap
  have hAP : A ≤ P := ambientVertexSubcomplex_le L J hJL
  have hv : ∀ s ∈ A.faces, (s : Set L.vertices).InjOn v :=
    fun s hs => geometricSimplicialVertexMap_injOn_face L T f hmap hinjL s (hAP hs)
  let H : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space ≃ₜ K.space :=
    (DifferentialGeometry.Topology.SimplicialComplex.Realization.geometricRealizationHomeomorph P Subtype.val Subtype.val_injective L
      (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex_map L).symm).trans (Homeomorph.setCongr hLspace)
  have hHeval : ∀ x : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space,
      (H x).val = DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val x.val := fun _ => rfl
  have hHinv : ∀ x : K.space,
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val (H.symm x).val = x.val := by
    intro x
    exact congrArg Subtype.val (H.apply_symm_apply x)
  have hAmem : ∀ x : K.space,
      (H.symm x).val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization A).space ↔ x.val ∈ D.space := by
    intro x
    rw [← vertexEvaluation_mem_ambientVertexSubcomplex_iff L J hJL (H.symm x).property,
      hHinv, hJspace]
  have hveq : ∀ x y : K.space,
      DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward v (H.symm x).val = DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward v (H.symm y).val ↔
        f x.val = f y.val := by
    intro x y
    rw [← geometricSimplicialVertexMap_fiber_iff L T f hmap hfL
      (H.symm x).property (H.symm y).property, hHinv, hHinv]
  let Q₀ := subcomplexQuotientComplex P A v
  have hQ₀ : Q₀.faces.Finite := subcomplexQuotientComplex_finite_faces P A v
  have hdim₀ : ∀ s ∈ Q₀.faces, s.card ≤ d + 1 :=
    subcomplexQuotientComplex_face_card_le P A v
      (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex_face_card_le L (B.pullbackComplex_face_card_le T hT hd))
  let I := Finset (Finset T.vertices) ⊕ Finset (Finset L.vertices)
  let n := Fintype.card I
  let e₀ : (I → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin n => ℝ) (Fintype.equivFin I)
  let e := e₀.trans (EuclideanSpace.equiv (Fin n) ℝ).symm
  let ha : ∀ s ∈ Q₀.faces, ∃ B : (I → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n),
      EqOn e.toHomeomorph B (convexHull ℝ (s : Set (I → ℝ))) :=
    fun _ _ => ⟨e.toLinearEquiv.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  let Q := Maps.homeomorphImageComplex Q₀ e.toHomeomorph ha
  have hQ := Maps.homeomorphImageComplex_finite_faces Q₀ hQ₀ e.toHomeomorph ha
  have hdim := Maps.homeomorphImageComplex_face_card_le Q₀ e.toHomeomorph ha hdim₀
  let HQ : Q₀.space ≃ₜ Q.space := (e.toHomeomorph.image Q₀.space).trans
    (Homeomorph.setCongr (Maps.homeomorphImageComplex_space Q₀ e.toHomeomorph ha).symm)
  let q₀ := realizedPolyhedralQuotientMap P A v
  let q : C(K.space, Q.space) := ⟨HQ ∘ q₀ ∘ H.symm,
    HQ.continuous.comp ((continuous_realizedPolyhedralQuotientMap P A v).comp H.symm.continuous)⟩
  have hqs : Function.Surjective q :=
    HQ.surjective.comp ((surjective_realizedPolyhedralQuotientMap P A v).comp H.symm.surjective)
  let tag := quotientFaceLabel A.faces (fun s : Finset L.vertices => s.image v)
  let W := e.toLinearMap.comp (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward tag)
  have hW : ∀ C ∈ (abstractBarycentric (abstractBarycentric P)).faces,
      InjOn W (convexHull ℝ (C.image (fun i => Pi.single i (1 : ℝ)) :
        Set (Finset (Finset L.vertices) → ℝ))) := by
    intro C hC x hx y hy he
    apply DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_injective_of_supported tag
      (quotientLabel_injOn_doubleFace P A v hv hC)
      ((DifferentialGeometry.Topology.SimplicialComplex.Realization.mem_standardFace_iff C x).mp hx).2 ((DifferentialGeometry.Topology.SimplicialComplex.Realization.mem_standardFace_iff C y).mp hy).2
    exact e.injective he
  have hWq : ∀ x : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric P))).space,
      (q (H (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P x))).val = W x.val := by
    intro x
    change e ((q₀ (H.symm (H (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P x)))).val) =
      e (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward tag x.val)
    rw [H.symm_apply_apply]
    exact congrArg (fun z => e z.val) (realizedPolyhedralQuotientMap_subdivision P A v x)
  have hcompact : IsCompact K.space := Approximation.isCompact_space_of_finite_faces K hK
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp hcompact
  refine ⟨n, Q, q, hQ, hdim, IsQuotientMap.of_surjective_continuous hqs q.continuous, ?_, ?_, ?_⟩
  · intro x y
    change HQ (q₀ (H.symm x)) = HQ (q₀ (H.symm y)) ↔ _
    rw [HQ.injective.eq_iff, realizedPolyhedralQuotientMap_fiber_iff P A hAP v hv,
      H.symm.injective.eq_iff, hAmem, hAmem, hveq]
  · intro N hNK
    let R := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction L N
    have hRL : R.faces ⊆ L.faces := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_faces_subset L N
    have hRspace : R.space = N.space := B.pullbackComplex_subcomplex_space T hT N hNK
    let AR := ambientVertexSubcomplex L R
    have hARP : AR ≤ P := ambientVertexSubcomplex_le L R hRL
    let R₀ := realizedQuotientImageComplex A AR v
    have hR₀Q : R₀.faces ⊆ Q₀.faces := realizedQuotientImageComplex_faces_subset P A AR hARP v
    let haR := fun s hs => ha s (hR₀Q hs)
    let RQ := Maps.homeomorphImageComplex R₀ e.toHomeomorph haR
    refine ⟨RQ, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨s, hR₀Q hs, rfl⟩
    · rw [Maps.homeomorphImageComplex_space, realizedQuotientImageComplex_space P A AR hARP v,
        image_image]
      have hmem : ∀ x : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization P).space,
          x.val ∈ (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization AR).space ↔ (H x).val ∈ N.space := by
        intro x
        rw [← vertexEvaluation_mem_ambientVertexSubcomplex_iff L R hRL x.property,
          ← hHeval, hRspace]
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨H x, (hmem x).mp hx, ?_⟩
        change e ((q₀ (H.symm (H x))).val) = e ((q₀ x).val)
        rw [H.symm_apply_apply]
      · rintro ⟨x, hx, rfl⟩
        refine ⟨H.symm x, ?_, rfl⟩
        change x.val ∈ N.space at hx
        exact (hmem (H.symm x)).mpr (by simpa only [H.apply_symm_apply] using hx)
    · intro r hr t ht
      obtain ⟨s, hs, rfl⟩ := ht
      rw [Finset.card_image_of_injective _ e.toHomeomorph.injective]
      apply realizedQuotientImageComplex_face_card_le A AR v ?_ s hs
      intro u hu
      have hu' : u.image Subtype.val ∈ R.faces := hu
      obtain ⟨w, hw, huw⟩ := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_refines_right L N _ hu'
      have hc := ((R.indep hu').card_le_card_of_subset_affineSpan
        (fun x hx => convexHull_subset_affineSpan _
          (huw (subset_convexHull ℝ _ hx)))).trans (hr w hw)
      rwa [Finset.card_image_of_injective _ Subtype.val_injective] at hc
    · rintro t ⟨t₀, ⟨t₁, ⟨C, hC, rfl⟩, rfl⟩, rfl⟩
      have hCP := abstractBarycentric_mono (abstractBarycentric_mono hARP) hC
      let S := DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric P))
      have hstd : C.image (fun i => Pi.single i (1 : ℝ)) ∈ S.faces := ⟨C, hCP, rfl⟩
      obtain ⟨u, hu, hCu⟩ := doubleBarycentricEvaluation_face_parent AR hC
      have huR : u.image Subtype.val ∈ R.faces := hu
      obtain ⟨s, hs, hus⟩ := DifferentialGeometry.Topology.SimplicialComplex.Refinement.complexRestriction_refines_right L N _ huR
      obtain ⟨B₀, hB₀, _⟩ := Maps.exists_affine_inverse_on_affineSpan
        (S.nonempty_of_mem_faces hstd) W.toAffineMap
        (Maps.affineIndependent_of_injOn_convexHull (S.indep hstd) W.toAffineMap (hW C hCP))
      let V : (Finset (Finset L.vertices) → ℝ) →ₗ[ℝ] E :=
        (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation Subtype.val).comp DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricEvaluation
      refine ⟨s, hs, V.toAffineMap.comp B₀, ?_⟩
      have himage : (C.image (fun i => Pi.single i (1 : ℝ))).image W =
          ((C.image tag).image (fun i => Pi.single i (1 : ℝ))).image e.toHomeomorph := by
        simp only [Finset.image_image]
        apply Finset.image_congr
        intro i hi
        change e (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward tag (Pi.single i 1)) = e (Pi.single (tag i) 1)
        rw [DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward_single]
      intro y hy
      change y ∈ convexHull ℝ
        ((((C.image tag).image (fun i => Pi.single i (1 : ℝ))).image e.toHomeomorph) :
          Set (EuclideanSpace ℝ (Fin n))) at hy
      rw [← himage, Finset.coe_image, ← W.image_convexHull] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      let z' : S.space := ⟨z, S.convexHull_subset_space hstd hz⟩
      refine ⟨H (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P z'), ?_, ?_, hWq z'⟩
      · change V z = V (B₀ (W z))
        exact congrArg V (hB₀ z (convexHull_subset_affineSpan _ hz)).symm
      · apply hus
        exact (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexEvaluation_image_face (Subtype.val : L.vertices → E) u).subset
          (mem_image_of_mem _ (hCu (mem_image_of_mem _ hz)))
  · let qL : L.space → EuclideanSpace ℝ (Fin n) :=
      fun x => (q (Homeomorph.setCongr hLspace x)).val
    have hcomm : ∀ x : (DifferentialGeometry.Topology.SimplicialComplex.Realization.standardRealization (abstractBarycentric (abstractBarycentric P))).space,
        qL (DifferentialGeometry.Topology.SimplicialComplex.Realization.geometricRealizationHomeomorph P Subtype.val Subtype.val_injective L
          (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex_map L).symm (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P x)) =
            W x.val := by
      intro x
      change e ((q₀ (H.symm (H (DifferentialGeometry.Topology.SimplicialComplex.Realization.doubleBarycentricRealizationHomeomorph P x)))).val) =
        e (DifferentialGeometry.Topology.SimplicialComplex.Realization.vertexPushforward tag x.val)
      rw [H.symm_apply_apply]
      exact congrArg (fun z => e z.val) (realizedPolyhedralQuotientMap_subdivision P A v x)
    obtain ⟨R, hR, hRLspace, hRLref, hRaff⟩ := exists_geometric_double_subdivision
      P Subtype.val Subtype.val_injective L (DifferentialGeometry.Topology.SimplicialComplex.Realization.abstractVertexComplex_map L).symm W hW qL hcomm
    refine ⟨R, hR, hRLspace.trans hLspace, ?_, ?_⟩
    · intro s hs
      obtain ⟨t, ht, hst⟩ := hRLref s hs
      obtain ⟨u, hu, htu⟩ := href t ht
      exact ⟨u, hu, hst.trans htu⟩
    · intro s hs
      obtain ⟨B, hB, hBi⟩ := hRaff s hs
      refine ⟨B, ?_, hBi⟩
      intro x hx
      exact hB ((Homeomorph.setCongr hLspace).symm x) hx

omit [DecidableEq E] [DecidableEq F] in
theorem exists_geometric_polyhedral_quotient_with_subcomplex_images
    (K D : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hDK : D.faces ⊆ K.faces)
    (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ n : ℕ, ∃ Q : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ q : C(K.space, Q.space),
      Q.faces.Finite ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧ IsQuotientMap q ∧
      (∀ x y : K.space, q x = q y ↔
        x = y ∨ (x.val ∈ D.space ∧ y.val ∈ D.space ∧ f x.val = f y.val)) ∧
      (∀ J : SimplicialComplex ℝ E, J.faces ⊆ K.faces →
        ∃ R : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
          R.faces ⊆ Q.faces ∧ R.space = (fun x : K.space => (q x).val) '' {x | x.val ∈ J.space} ∧
          ∀ r : ℕ, (∀ s ∈ J.faces, s.card ≤ r) → ∀ s ∈ R.faces, s.card ≤ r) := by
  classical
  obtain ⟨n, Q, q, hQ, hdQ, hq, hrel, himages, _⟩ :=
    exists_geometric_polyhedral_quotient_full K D hK hDK f hf hinj hd
  refine ⟨n, Q, q, hQ, hdQ, hq, hrel, ?_⟩
  intro J hJK
  obtain ⟨R, hR, hspace, hdim, _⟩ := himages J hJK
  exact ⟨R, hR, hspace, hdim⟩

omit [DecidableEq E] [DecidableEq F] in
theorem exists_geometric_polyhedral_quotient
    (K D : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hDK : D.faces ⊆ K.faces)
    (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1) :
    ∃ n : ℕ, ∃ Q : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ q : C(K.space, Q.space),
      Q.faces.Finite ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧ IsQuotientMap q ∧
      (∀ x y : K.space, q x = q y ↔
        x = y ∨ (x.val ∈ D.space ∧ y.val ∈ D.space ∧ f x.val = f y.val)) := by
  classical
  obtain ⟨n, Q, q, hQ, hdQ, hq, hrel, _⟩ :=
    exists_geometric_polyhedral_quotient_with_subcomplex_images K D hK hDK f hf hinj hd
  exact ⟨n, Q, q, hQ, hdQ, hq, hrel⟩

theorem exists_descended_map_of_subspace_fibers
    {X Y Z M : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] [T2Space M]
    (q : C(X, Y)) (hq : IsQuotientMap q) (S : Set X) (hS : IsCompact S)
    (f : X → Z)
    (hrel : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ S ∧ y ∈ S ∧ f x = f y))
    (F : C(X, M)) (hF : ∀ x ∈ S, ∀ y ∈ S, F x = F y ↔ f x = f y) :
    ∃ G : C(Y, M), (∀ x, G (q x) = F x) ∧
      IsClosedEmbedding (fun z : q '' S => G z.val) := by
  let G : Y → M := fun z => F (Function.surjInv hq.surjective z)
  have hfactor : ∀ x, G (q x) = F x := by
    intro x
    have he := Function.surjInv_eq hq.surjective (q x)
    rcases (hrel _ _).mp he with heq | ⟨hx, hy, heq⟩
    · exact congrArg F heq
    · exact (hF _ hx _ hy).mpr heq
  have hGc : Continuous G := by
    apply hq.continuous_iff.mpr
    rw [show G ∘ q = F from funext hfactor]
    exact F.continuous
  have hQS : IsCompact (q '' S) := hS.image q.continuous
  let : CompactSpace (q '' S) := isCompact_iff_compactSpace.mp hQS
  refine ⟨⟨G, hGc⟩, hfactor, Continuous.isClosedEmbedding
    (hGc.comp continuous_subtype_val) ?_⟩
  intro z w hzw
  obtain ⟨x, hx, hxz⟩ := z.property
  obtain ⟨y, hy, hyw⟩ := w.property
  have hxy : F x = F y := by
    rw [← hfactor x, ← hfactor y, hxz, hyw]
    exact hzw
  apply Subtype.ext
  rw [← hxz, ← hyw]
  exact (hrel x y).mpr (Or.inr ⟨hx, hy, (hF x hx y hy).mp hxy⟩)

theorem injOn_of_subspace_fibers {X Y Z : Type*} (q : X → Y) (S : Set X) (f : X → Z)
    (hrel : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ S ∧ y ∈ S ∧ f x = f y))
    {A : Set X} (hA : InjOn f (A ∩ S)) : InjOn q A := by
  intro x hx y hy he
  rcases (hrel x y).mp he with heq | ⟨hxS, hyS, hxy⟩
  · exact heq
  · exact hA ⟨hx, hxS⟩ ⟨hy, hyS⟩ hxy

theorem preimage_image_eq_of_subspace_fibers {X Y Z : Type*}
    (q : X → Y) (S : Set X) (f : X → Z)
    (hrel : ∀ x y, q x = q y ↔ x = y ∨ (x ∈ S ∧ y ∈ S ∧ f x = f y))
    {A : Set X} (hA : ∀ x ∈ A ∩ S, ∀ y ∈ S, f y = f x → y ∈ A) :
    q ⁻¹' (q '' A) = A := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, hxy⟩
    rcases (hrel x y).mp hxy with rfl | ⟨hxS, hyS, he⟩
    · exact hx
    · exact hA x ⟨hx, hxS⟩ y hyS he.symm
  · exact subset_preimage_image _ _

omit [DecidableEq E] [DecidableEq F] in
theorem exists_geometric_polyhedral_quotient_with_descent
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (K D : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hDK : D.faces ⊆ K.faces)
    (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1)
    (F₀ : C(K.space, M))
    (hF : ∀ x y : K.space, x.val ∈ D.space → y.val ∈ D.space →
      (F₀ x = F₀ y ↔ f x.val = f y.val)) :
    ∃ n : ℕ, ∃ Q : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ q : C(K.space, Q.space), ∃ G : C(Q.space, M),
      Q.faces.Finite ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧ IsQuotientMap q ∧
      (∀ x y : K.space, q x = q y ↔
        x = y ∨ (x.val ∈ D.space ∧ y.val ∈ D.space ∧ f x.val = f y.val)) ∧
      (∀ x, G (q x) = F₀ x) ∧
      IsClosedEmbedding (fun z : q '' {x | x.val ∈ D.space} => G z.val) := by
  classical
  obtain ⟨n, Q, q, hQ, hdim, hq, hrel⟩ :=
    exists_geometric_polyhedral_quotient K D hK hDK f hf hinj hd
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (Approximation.isCompact_space_of_finite_faces K hK)
  have hS : IsCompact {x : K.space | x.val ∈ D.space} :=
    ((Approximation.isCompact_space_of_finite_faces D (hK.subset hDK)).isClosed.preimage
      continuous_subtype_val).isCompact
  obtain ⟨G, hfactor, hemb⟩ := exists_descended_map_of_subspace_fibers q hq
    {x | x.val ∈ D.space} hS (fun x => f x.val) hrel F₀
    (fun x hx y hy => hF x y hx hy)
  exact ⟨n, Q, q, G, hQ, hdim, hq, hrel, hfactor, hemb⟩

omit [DecidableEq E] [DecidableEq F] in
theorem exists_geometric_polyhedral_quotient_full_with_descent
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (K D : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hDK : D.faces ⊆ K.faces)
    (f : E → F)
    (hf : ∀ s ∈ K.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ K.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1)
    (F₀ : C(K.space, M))
    (hF : ∀ x y : K.space, x.val ∈ D.space → y.val ∈ D.space →
      (F₀ x = F₀ y ↔ f x.val = f y.val)) :
    ∃ n : ℕ, ∃ Q : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ q : C(K.space, Q.space), ∃ G : C(Q.space, M),
      Q.faces.Finite ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧ IsQuotientMap q ∧
      (∀ x y : K.space, q x = q y ↔
        x = y ∨ (x.val ∈ D.space ∧ y.val ∈ D.space ∧ f x.val = f y.val)) ∧
      (∀ x, G (q x) = F₀ x) ∧
      IsClosedEmbedding (fun z : q '' {x | x.val ∈ D.space} => G z.val) ∧
      (∀ J : SimplicialComplex ℝ E, J.faces ⊆ K.faces →
        ∃ R : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
          R.faces ⊆ Q.faces ∧ R.space = (fun x : K.space => (q x).val) '' {x | x.val ∈ J.space} ∧
          (∀ r : ℕ, (∀ s ∈ J.faces, s.card ≤ r) → ∀ s ∈ R.faces, s.card ≤ r) ∧
          hasFacewiseAffineSections K J Q R q) ∧
      hasNondegeneratePLSubdivision K (fun x => (q x).val) := by
  classical
  obtain ⟨n, Q, q, hQ, hdim, hq, hrel, himages, hPL⟩ :=
    exists_geometric_polyhedral_quotient_full K D hK hDK f hf hinj hd
  let : CompactSpace K.space := isCompact_iff_compactSpace.mp
    (Approximation.isCompact_space_of_finite_faces K hK)
  have hS : IsCompact {x : K.space | x.val ∈ D.space} :=
    ((Approximation.isCompact_space_of_finite_faces D (hK.subset hDK)).isClosed.preimage
      continuous_subtype_val).isCompact
  obtain ⟨G, hfactor, hemb⟩ := exists_descended_map_of_subspace_fibers q hq
    {x | x.val ∈ D.space} hS (fun x => f x.val) hrel F₀
    (fun x hx y hy => hF x y hx hy)
  exact ⟨n, Q, q, G, hQ, hdim, hq, hrel, hfactor, hemb, himages, hPL⟩

end

end

variable {E F M : Type*} [DecidableEq E] [DecidableEq F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M]

omit [DecidableEq E] [DecidableEq F] in
theorem exists_local_geometric_polyhedral_quotient
    (K D : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hDK : D.faces ⊆ K.faces)
    (f : E → F)
    (hf : ∀ s ∈ D.faces, ∃ A : E →ᵃ[ℝ] F, EqOn f A (convexHull ℝ (s : Set E)))
    (hinj : ∀ s ∈ D.faces, InjOn f (convexHull ℝ (s : Set E)))
    {d : ℕ} (hd : ∀ s ∈ K.faces, s.card ≤ d + 1)
    (F₀ : C(K.space, M))
    (hF : ∀ x y : K.space, x.val ∈ D.space → y.val ∈ D.space →
      (F₀ x = F₀ y ↔ f x.val = f y.val)) :
    ∃ n : ℕ, ∃ Q : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
      ∃ q : C(K.space, Q.space), ∃ G : C(Q.space, M),
      Q.faces.Finite ∧ (∀ s ∈ Q.faces, s.card ≤ d + 1) ∧ IsQuotientMap q ∧
      (∀ x y : K.space, q x = q y ↔
        x = y ∨ (x.val ∈ D.space ∧ y.val ∈ D.space ∧ f x.val = f y.val)) ∧
      (∀ x, G (q x) = F₀ x) ∧
      IsClosedEmbedding (fun z : q '' {x | x.val ∈ D.space} => G z.val) ∧
      (∀ J : SimplicialComplex ℝ E, J.faces ⊆ K.faces →
        ∃ R : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)),
          R.faces ⊆ Q.faces ∧ R.space = (fun x : K.space => (q x).val) '' {x | x.val ∈ J.space} ∧
          (∀ r : ℕ, (∀ s ∈ J.faces, s.card ≤ r) → ∀ s ∈ R.faces, s.card ≤ r) ∧
          hasFacewiseAffineSections K J Q R q) ∧
      hasNondegeneratePLSubdivision K (fun x => (q x).val) := by
  classical
  obtain ⟨m, g, hg, hgaff, hginj⟩ := exists_nondegenerate_PL_extension K D hK hDK f hf hinj
  let KB := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision K
  let DB := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision D
  have hKBspace : KB.space = K.space := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_space K
  have hDBspace : DB.space = D.space := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_space D
  let H : KB.space ≃ₜ K.space := Homeomorph.setCongr hKBspace
  let FB : C(KB.space, M) := ⟨F₀ ∘ H, F₀.continuous.comp H.continuous⟩
  have hFB : ∀ x y : KB.space, x.val ∈ DB.space → y.val ∈ DB.space →
      (FB x = FB y ↔ g x.val = g y.val) := by
    intro x y hx hy
    have hxD := hDBspace.subset hx
    have hyD := hDBspace.subset hy
    exact (hF (H x) (H y) hxD hyD).trans (extension_fiber_iff hg hxD hyD).symm
  obtain ⟨n, Q, qB, G, hQ, hdim, hqB, hrelB, hfactorB, hembB, himagesB, hPLB⟩ :=
    exists_geometric_polyhedral_quotient_full_with_descent KB DB
      (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_finite_faces K hK) (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_faces_subset hDK)
      g hgaff hginj ((DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_refines K).face_card_le hd) FB hFB
  let q : C(K.space, Q.space) := ⟨qB ∘ H.symm, qB.continuous.comp H.symm.continuous⟩
  have hq : IsQuotientMap q := hqB.comp H.symm.isQuotientMap
  have hrel : ∀ x y : K.space, q x = q y ↔
      x = y ∨ (x.val ∈ D.space ∧ y.val ∈ D.space ∧ f x.val = f y.val) := by
    intro x y
    change qB (H.symm x) = qB (H.symm y) ↔ _
    rw [hrelB, H.symm.injective.eq_iff]
    constructor
    · rintro (he | ⟨hx, hy, he⟩)
      · exact Or.inl he
      · have hxD : x.val ∈ D.space := hDBspace.subset hx
        have hyD : y.val ∈ D.space := hDBspace.subset hy
        exact Or.inr ⟨hxD, hyD, (extension_fiber_iff hg hxD hyD).mp he⟩
    · rintro (he | ⟨hx, hy, he⟩)
      · exact Or.inl he
      · exact Or.inr ⟨hDBspace.symm.subset hx, hDBspace.symm.subset hy,
          (extension_fiber_iff hg hx hy).mpr he⟩
  have hfactor : ∀ x, G (q x) = F₀ x := by
    intro x
    have he := hfactorB (H.symm x)
    change G (q x) = F₀ (H (H.symm x)) at he
    simpa only [H.apply_symm_apply] using he
  have hDimage : qB '' {x : KB.space | x.val ∈ DB.space} =
      q '' {x : K.space | x.val ∈ D.space} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨H x, hDBspace.subset hx, ?_⟩
      change qB (H.symm (H x)) = qB x
      rw [H.symm_apply_apply]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨H.symm x, hDBspace.symm.subset hx, rfl⟩
  have hemb : IsClosedEmbedding (fun z : q '' {x | x.val ∈ D.space} => G z.val) := by
    rwa [hDimage] at hembB
  refine ⟨n, Q, q, G, hQ, hdim, hq, hrel, hfactor, hemb, ?_, ?_⟩
  · intro J hJK
    obtain ⟨R, hRQ, hRspace, hRdim, hsections⟩ :=
      himagesB (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision J) (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_faces_subset hJK)
    refine ⟨R, hRQ, ?_, ?_, ?_⟩
    · rw [hRspace, DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_space J]
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨H x, hx, ?_⟩
        change (qB (H.symm (H x))).val = (qB x).val
        rw [H.symm_apply_apply]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨H.symm x, hx, rfl⟩
    · intro r hr
      apply hRdim r
      simpa only [DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter] using DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivisionIter_face_card_le_nat J hr 1
    · intro t ht
      obtain ⟨u, hu, B, hB⟩ := hsections t ht
      obtain ⟨s, hs, hus⟩ := DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_refines J u hu
      refine ⟨s, hs, B, ?_⟩
      intro y hy
      obtain ⟨x, hxB, hxu, hqx⟩ := hB y hy
      refine ⟨H x, hxB, hus hxu, ?_⟩
      change (qB (H.symm (H x))).val = y
      rwa [H.symm_apply_apply]
  · obtain ⟨R, hR, hRspace, hRref, hRaff⟩ := hPLB
    refine ⟨R, hR, hRspace.trans hKBspace,
      hRref.trans (DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.barycentricSubdivision_refines K), ?_⟩
    intro s hs
    obtain ⟨B, hB, hBi⟩ := hRaff s hs
    exact ⟨B, fun x hx => hB (H.symm x) hx, hBi⟩

end

end DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Quotient
