module

public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.NatEmbedding
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Topology.PiecewiseLinear.MarkedCellSides
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnClosure
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}

private theorem model_region_isImage (hu : IsPLHomeomorphInto 3 u P) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M,
      e.source = interior P ∧ (e : EuclideanSpace ℝ (Fin 3) → M) = u ∧
        ∀ X : Set M, e.IsImage (P ∩ u ⁻¹' X) X := by
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hτpl : IsPLOn 3 3 τ (u '' P) := hu.isPLOn_inverse hleft
  have hτint : MapsTo τ (interior (u '' P)) (interior P) := by
    intro y hy
    rw [← hu.image_interior] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hleft (interior_subset hx)]
    exact hx
  have hτcont : ContinuousOn τ (u '' P) := fun y hy => (hτpl y hy).continuousWithinAt
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M :=
    { toFun := u
      invFun := τ
      source := interior P
      target := interior (u '' P)
      map_source' := fun x hx => hu.image_interior ▸ ⟨x, hx, rfl⟩
      map_target' := hτint
      left_inv' := fun x hx => hleft (interior_subset hx)
      right_inv' := fun y hy => hright (interior_subset hy)
      open_source := isOpen_interior
      open_target := isOpen_interior
      continuousOn_toFun := hu.continuousOn.mono interior_subset
      continuousOn_invFun := hτcont.mono interior_subset }
  refine ⟨e, rfl, rfl, ?_⟩
  intro X x hx
  exact ⟨fun h => ⟨interior_subset hx, h⟩, fun h => h.2⟩

theorem IsPLHomeomorphInto.clipped_region_topology (hu : IsPLHomeomorphInto 3 u P)
    (X : Set M) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ interior P) :
    (x ∈ interior (P ∩ u ⁻¹' X) ↔ u x ∈ interior X) ∧
      (x ∈ frontier (P ∩ u ⁻¹' X) ↔ u x ∈ frontier X) ∧
      (x ∈ closure (interior (P ∩ u ⁻¹' X)) ↔ u x ∈ closure (interior X)) := by
  obtain ⟨e, hsource, hfun, hX⟩ := model_region_isImage hu
  have hxe : x ∈ e.source := hsource.symm ▸ hx
  constructor
  · simpa only [hfun] using ((hX X).interior hxe).symm
  constructor
  · simpa only [hfun] using ((hX X).frontier hxe).symm
  · simpa only [hfun] using ((hX X).interior.closure hxe).symm

theorem IsPLHomeomorphInto.isClosed_clipped_region (hu : IsPLHomeomorphInto 3 u P)
    (hP : IsClosed P) {X : Set M} (hX : IsClosed X) :
    IsClosed (P ∩ u ⁻¹' X) :=
  hu.continuousOn.preimage_isClosed_of_isClosed hP hX

theorem IsPLHomeomorphInto.regularized_clipped_region (hu : IsPLHomeomorphInto 3 u P)
    (hP : IsClosed P) {X : Set M} (hX : IsClosed X)
    (hreg : closure (interior X) = X) :
    IsClosed (closure (interior (P ∩ u ⁻¹' X))) ∧
      closure (interior (closure (interior (P ∩ u ⁻¹' X)))) =
        closure (interior (P ∩ u ⁻¹' X)) ∧
      closure (interior (P ∩ u ⁻¹' X)) ⊆ P ∩ u ⁻¹' X ∧
      ∀ x ∈ interior P, x ∈ closure (interior (P ∩ u ⁻¹' X)) ↔ u x ∈ X := by
  refine ⟨isClosed_closure, closure_interior_idem,
    (hu.isClosed_clipped_region hP hX).closure_interior_subset, ?_⟩
  intro x hx
  rw [(hu.clipped_region_topology X hx).2.2, hreg]

theorem IsPLHomeomorphInto.regularized_clipped_region_frontier
    (hu : IsPLHomeomorphInto 3 u P) {X : Set M}
    (hreg : closure (interior X) = X) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ interior P) :
    (x ∈ frontier (closure (interior (P ∩ u ⁻¹' X))) ↔ u x ∈ frontier X) ∧
      (x ∈ interior (closure (interior (P ∩ u ⁻¹' X))) ↔ u x ∈ interior X) := by
  obtain ⟨e, hsource, hfun, hX⟩ := model_region_isImage hu
  have hxe : x ∈ e.source := hsource.symm ▸ hx
  have himage := (hX X).interior.closure
  rw [hreg] at himage
  constructor
  · simpa only [hfun] using (himage.frontier hxe).symm
  · simpa only [hfun] using (himage.interior hxe).symm

end DifferentialGeometry.Topology.PiecewiseLinear

section CrossingModelRegions

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.crossing_traces_of_image {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hP : IsClosed P) (hCP : C ⊆ interior P)
    {f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : IsCylindricalDiagram f spliceSquare C) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B)
    (hregA : closure (interior A) = A) (hregB : closure (interior B) = B)
    (hfirst : u '' (f '' (markedRibbon 0 ∪ markedRibbon 2)) =
      u '' C ∩ frontier A)
    (hsecond : u '' (f '' (markedRibbon 1 ∪ markedRibbon 3)) =
      u '' C ∩ frontier B)
    (hpages : ∀ j : Fin 4, u '' (f '' markedRibbon j) = u '' C ∩
      ![frontier A ∩ B, frontier B ∩ A, frontier A \ interior B, frontier B \ interior A] j) :
    let X := closure (interior (P ∩ u ⁻¹' A))
    let Y := closure (interior (P ∩ u ⁻¹' B))
    f '' (markedRibbon 0 ∪ markedRibbon 2) = C ∩ frontier X ∧
      f '' (markedRibbon 1 ∪ markedRibbon 3) = C ∩ frontier Y ∧
      ∀ j : Fin 4, f '' markedRibbon j = C ∩
        ![frontier X ∩ Y, frontier Y ∩ X, frontier X \ interior Y, frontier Y \ interior X] j := by
  let X := closure (interior (P ∩ u ⁻¹' A))
  let Y := closure (interior (P ∩ u ⁻¹' B))
  have himage {D S : Set (EuclideanSpace ℝ (Fin 3))} {T : Set M}
      (hDC : D ⊆ C) (hST : ∀ x ∈ C, x ∈ S ↔ u x ∈ T)
      (hD : u '' D = u '' C ∩ T) : D = C ∩ S := by
    apply (hu.injOn.image_eq_image_iff (hDC.trans (hCP.trans interior_subset))
      (inter_subset_left.trans (hCP.trans interior_subset))).mp
    rw [hD]
    apply Subset.antisymm
    · rintro _ ⟨⟨x, hxC, rfl⟩, hxT⟩
      exact ⟨x, ⟨hxC, (hST x hxC).mpr hxT⟩, rfl⟩
    · rintro _ ⟨x, ⟨hxC, hxS⟩, rfl⟩
      exact ⟨⟨x, hxC, rfl⟩, (hST x hxC).mp hxS⟩
  have hD (j : Fin 4) : f '' markedRibbon j ⊆ C :=
    (image_mono (marked_ribbon_subset_cylinder j)).trans hf.image_eq.subset
  have hAX (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ C) :
      x ∈ frontier X ↔ u x ∈ frontier A :=
    (hu.regularized_clipped_region_frontier hregA (hCP hx)).1
  have hBY (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ C) :
      x ∈ frontier Y ↔ u x ∈ frontier B :=
    (hu.regularized_clipped_region_frontier hregB (hCP hx)).1
  have hXA (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ C) : x ∈ X ↔ u x ∈ A :=
    (hu.regularized_clipped_region hP hA hregA).2.2.2 x (hCP hx)
  have hYB (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ C) : x ∈ Y ↔ u x ∈ B :=
    (hu.regularized_clipped_region hP hB hregB).2.2.2 x (hCP hx)
  refine ⟨himage (by rw [image_union]; exact union_subset (hD 0) (hD 2)) hAX hfirst,
    himage (by rw [image_union]; exact union_subset (hD 1) (hD 3)) hBY hsecond, ?_⟩
  intro j
  apply himage (hD j) ?_ (hpages j)
  intro x hx
  fin_cases j
  · exact (hAX x hx).and (hYB x hx)
  · exact (hBY x hx).and (hXA x hx)
  · exact (hAX x hx).and (hu.regularized_clipped_region_frontier hregB (hCP hx)).2.not
  · exact (hBY x hx).and (hu.regularized_clipped_region_frontier hregA (hCP hx)).2.not

end DifferentialGeometry.Topology.PiecewiseLinear

end CrossingModelRegions

section CurrentFillingRegions

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.filling_regions_of_cell_contacts
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P R : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) {A As B Bs D F J : Set M}
    (hcellA : IsPLCellOn 3 A As) (hcellB : IsPLCellOn 3 B Bs)
    (hRint : R ⊆ interior P) (hclosed : IsClosed R)
    (hreg : closure (interior R) = R) (hconn : IsConnected (interior R))
    (hfront : u '' frontier R = D ∪ F)
    (hcontactA : As ∩ u '' R = F) (hcontactB : Bs ∩ u '' R = D)
    (hJDF : J ⊆ D ∩ F) :
    let X := closure (interior (P ∩ u ⁻¹' A))
    let Y := closure (interior (P ∩ u ⁻¹' B))
    let τ := Function.invFunOn u P
    R ⊆ interior P ∧ IsClosed X ∧ IsClosed Y ∧
      closure (interior X) = X ∧ closure (interior Y) = Y ∧
      (∀ x ∈ interior P,
        (x ∈ frontier X ↔ u x ∈ As) ∧
        (x ∈ frontier Y ↔ u x ∈ Bs)) ∧
      IsClosed R ∧ closure (interior R) = R ∧
      IsConnected (interior R) ∧
      R ∩ frontier X = τ '' F ∧ R ∩ frontier Y = τ '' D ∧
      R ∩ frontier X ⊆ frontier R ∧
      R ∩ frontier Y ⊆ frontier R ∧
      frontier R ⊆ frontier X ∪ frontier Y ∧ τ '' J ⊆ R := by
  let X := closure (interior (P ∩ u ⁻¹' A))
  let Y := closure (interior (P ∩ u ⁻¹' B))
  let τ := Function.invFunOn u P
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hRP : R ⊆ P := hRint.trans interior_subset
  have hregA : closure (interior A) =
      A := by
    rw [← hcellA.sdiff_boundary_eq_interior]
    exact hcellA.closure_sdiff_boundary
  have hregB : closure (interior B) =
      B := by
    rw [← hcellB.sdiff_boundary_eq_interior]
    exact hcellB.closure_sdiff_boundary
  have hread (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ interior P) :
      (x ∈ frontier X ↔ u x ∈ As) ∧
      (x ∈ frontier Y ↔ u x ∈ Bs) := by
    constructor
    · rw [hu.regularized_clipped_region_frontier hregA hx |>.1,
        ← hcellA.boundary_eq_frontier]
    · rw [hu.regularized_clipped_region_frontier hregB hx |>.1,
        ← hcellB.boundary_eq_frontier]
  have hfrontR : frontier R ⊆ R := hclosed.frontier_subset
  have hcontact (S : Set M) (Z : Set (EuclideanSpace ℝ (Fin 3))) (E : Set M)
      (hSZ : ∀ x ∈ R, x ∈ Z ↔ u x ∈ S)
      (hSE : S ∩ u '' R = E) : R ∩ Z = τ '' E := by
    apply Subset.antisymm
    · intro x hx
      exact ⟨u x, hSE.subset ⟨(hSZ x hx.1).mp hx.2, x, hx.1, rfl⟩,
        hleft (hRP hx.1)⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hyS, x, hx, rfl⟩ := hSE.symm.subset hy
      rw [hleft (hRP hx)]
      exact ⟨hx, (hSZ x hx).mpr hyS⟩
  have hfirst : R ∩ frontier X = τ '' F :=
    hcontact _ _ _ (fun x hx => (hread x (hRint hx)).1) hcontactA
  have hsecond : R ∩ frontier Y = τ '' D :=
    hcontact _ _ _ (fun x hx => (hread x (hRint hx)).2) hcontactB
  have hbackfront : τ '' (D ∪ F) ⊆ frontier R := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hfront.symm.subset hy
    rw [hleft (hRP (hfrontR hx))]
    exact hx
  refine ⟨hRint, isClosed_closure, isClosed_closure, closure_interior_idem,
    closure_interior_idem, hread, hclosed, hreg, hconn, hfirst, hsecond, ?_, ?_, ?_, ?_⟩
  · rw [hfirst]
    exact (image_mono subset_union_right).trans hbackfront
  · rw [hsecond]
    exact (image_mono subset_union_left).trans hbackfront
  · intro x hx
    rcases hfront.subset ⟨x, hx, rfl⟩ with hxD | hxF
    · exact Or.inr ((hread x (hRint (hfrontR hx))).2.mpr
        (hcontactB.symm.subset hxD).1)
    · exact Or.inl ((hread x (hRint (hfrontR hx))).1.mpr
        (hcontactA.symm.subset hxF).1)
  · exact ((image_mono (hJDF.trans inter_subset_left)).trans
      (image_mono subset_union_left)).trans (hbackfront.trans hfrontR)

end DifferentialGeometry.Topology.PiecewiseLinear

end CurrentFillingRegions
