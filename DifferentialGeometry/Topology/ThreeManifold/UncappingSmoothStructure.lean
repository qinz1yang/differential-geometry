module

public import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Coordinates
public import DifferentialGeometry.Topology.ThreeManifold.SmoothUncapping
public import DifferentialGeometry.Topology.ThreeManifold.UncappingLocalMap
public import DifferentialGeometry.Topology.ThreeManifold.UncappingOrientation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result

@[expose] public section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Sphere" => Metric.sphere (0 : E3) 1
local notation "Annulus" => Sphere × Icc (1 / 4 : ℝ) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

def uncappingInteriorProjection : C(C.uncappingInterior,C.UncappingQuotient) :=
  ⟨C.uncappingProjection ∘ C.uncappingInteriorInclusion,
    C.uncappingProjection.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem exists_uncapping_smooth_structure :
    ∃ charts : ChartedSpace E3 C.UncappingQuotient,
      let _ := charts
      ∃ _ : IsManifold (𝓡 3) ∞ C.UncappingQuotient,
        ∃ D : C.UncappingQuotient ≃ₘ⟮𝓡 3,𝓡 3⟯ M.Carrier,
          (∀ x : T.core, D (Quot.mk C.innerCapRelation
            (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
              (C.coreImageHomeomorph x))) = x.val) ∧
          IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection ∧
          ∀ (a : T.Index) (z : S2),
            IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
              (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)) := by
  obtain ⟨H,hcore,hinterior,hseam⟩ := C.exists_uncapping_homeomorph_localDiffeomorph
  let charts : ChartedSpace E3 C.UncappingQuotient := Handle.chartedSpaceOfHomeomorph H
  let _ := charts
  let smooth : IsManifold (𝓡 3) ∞ C.UncappingQuotient := Handle.isManifoldOfHomeomorph (𝓡 3) H
  let _ := smooth
  let D : C.UncappingQuotient ≃ₘ⟮𝓡 3,𝓡 3⟯ M.Carrier :=
    { toEquiv := H.toEquiv
      contMDiff_toFun := Handle.contMDiff_homeomorph_of_chartedSpaceOfHomeomorph H (𝓡 3) ∞
      contMDiff_invFun := Handle.contMDiff_homeomorph_symm_of_chartedSpaceOfHomeomorph H (𝓡 3) ∞ }
  refine ⟨charts,smooth,D,hcore,?_,?_⟩
  · intro y
    have h := (hinterior y).comp (𝓡 3) C.UncappingQuotient (D.symm.isLocalDiffeomorph (C.uncappingInteriorMap H y))
    have heq : D.symm ∘ C.uncappingInteriorMap H = C.uncappingInteriorProjection := by
      funext x
      change D.symm (D (C.uncappingInteriorProjection x)) = C.uncappingInteriorProjection x
      exact D.symm_apply_apply _
    exact heq ▸ h
  · intro a z
    have h := (hseam a z).comp (𝓡 3) C.UncappingQuotient
      (D.symm.isLocalDiffeomorph (H (C.uncappingSeam a (z,⟨0,by constructor <;> norm_num⟩))))
    have heq : D.symm ∘ (H ∘ C.uncappingSeam a) = C.uncappingSeam a := by
      funext x
      exact D.symm_apply_apply _
    exact heq ▸ h

private theorem capAnnulusMap_mem_uncappingInterior (b : T.Boundary) (q : Annulus)
    (hq : 1 / 4 < q.2.val) : C.capAnnulusMap b q ∈ C.uncappingInterior := by
  let x : ClosedCell 3 := ⟨q.2.val • q.1.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
      norm_eq_of_mem_sphere, mul_one]
    exact q.2.property.2⟩
  have hx : 1 / 4 < ‖x.val‖ := by
    change 1 / 4 < ‖q.2.val • q.1.val‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [q.2.property.1]),
      norm_eq_of_mem_sphere, mul_one]
    exact hq
  exact C.cap_comp_homeomorph_notMem_iUnion_capBallChart_closedBall b
    (Homeomorph.refl (ClosedCell 3)) (fun _ _ => rfl) x hx

theorem uncappingQuotient_covered_by_interior_and_seam (q : C.UncappingQuotient) :
    (∃ y : C.uncappingInterior,
      C.uncappingProjection (C.uncappingInteriorInclusion y) = q) ∨
    ∃ (a : T.Index) (z : Sphere), C.uncappingSeam a
      (z, ⟨0, by constructor <;> norm_num [ConnectedSumQuotient.collarInterval]⟩) = q := by
  induction q using Quot.inductionOn with
  | h q =>
    induction q using Quot.inductionOn with
    | h q =>
      cases q with
      | inr x =>
        obtain ⟨x, hx⟩ := x.property
        left
        refine ⟨⟨C.coreInclusion x, C.coreInclusion_mem_uncappingInterior x⟩, ?_⟩
        rw [C.uncappingProjection_of_eq_coreInclusion x _ rfl]
        apply congrArg (Quot.mk C.innerCapRelation)
        apply congrArg (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T))
          C.capAnnuliAttachingMap)
        exact Subtype.ext hx
      | inl q =>
        obtain ⟨⟨a, side⟩, z, r⟩ := q
        by_cases hr : r.val = 1 / 4
        · right
          refine ⟨a, -z, ?_⟩
          have hr' : r = (⟨1 / 4, by norm_num⟩ : Icc (1 / 4 : ℝ) 1) := Subtype.ext hr
          subst r
          cases side
          · simpa only [neg_neg, add_zero, adjunctionCell, adjunctionMk] using C.uncappingSeam_of_nonneg a
              (-z, ⟨0, by constructor <;> norm_num [ConnectedSumQuotient.collarInterval]⟩)
              (by norm_num)
          · simpa only [neg_neg, sub_zero, adjunctionCell, adjunctionMk] using C.uncappingSeam_of_nonpos a
              (-z, ⟨0, by constructor <;> norm_num [ConnectedSumQuotient.collarInterval]⟩)
              (by norm_num)
        · left
          have hlt : 1 / 4 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
          let y : C.uncappingInterior :=
            ⟨C.capAnnulusMap (a, side) (z, r), C.capAnnulusMap_mem_uncappingInterior (a, side) (z, r) hlt⟩
          exact ⟨y, C.uncappingProjection_annulus (a, side) (z, r) (C.uncappingInteriorInclusion y) rfl⟩

section Uniqueness

variable [ChartedSpace E3 C.UncappingQuotient]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E3 P]

theorem isLocalDiffeomorph_of_uncapping_generators
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (f : C.UncappingQuotient → P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (f ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := by
  intro q
  rcases C.uncappingQuotient_covered_by_interior_and_seam q with ⟨y,hy⟩ | ⟨a,z,hz⟩
  · change C.uncappingInteriorProjection y = q at hy
    rw [← hy]
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hi y) (hinterior y)
  · rw [← hz]
    exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hs a z) (hseam a z)

def uncappingDiffeomorphOfHomeomorph
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (H : C.UncappingQuotient ≃ₜ P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    C.UncappingQuotient ≃ₘ⟮𝓡 3,𝓡 3⟯ P :=
  (C.isLocalDiffeomorph_of_uncapping_generators hinterior hseam H hi hs).diffeomorphOfBijective H.bijective

private theorem uncappingDiffeomorphOfHomeomorph_apply_aux
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (H : C.UncappingQuotient ≃ₜ P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) (q : C.UncappingQuotient) :
    C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs q = H q := rfl

@[simp] theorem uncappingDiffeomorphOfHomeomorph_apply
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (H : C.UncappingQuotient ≃ₜ P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) (q : C.UncappingQuotient) :
    C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs q = H q :=
  uncappingDiffeomorphOfHomeomorph_apply_aux (C := C) hinterior hseam H hi hs q

theorem uncappingDiffeomorphOfHomeomorph_symm_apply
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (H : C.UncappingQuotient ≃ₜ P)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (H ∘ C.uncappingInteriorProjection))
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (H ∘ C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) (p : P) :
    (C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs).symm p = H.symm p := by
  apply H.injective
  exact (C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs).apply_symm_apply p |>.trans
    (H.apply_symm_apply p).symm

theorem exists_uncapping_diffeomorph
    (hinterior : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hseam : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    ∃ D : C.UncappingQuotient ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier,
      ∀ x : T.core, D (Quot.mk C.innerCapRelation
        (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
          (C.coreImageHomeomorph x))) = x.val := by
  obtain ⟨H, hcore, hi, hs⟩ := C.exists_uncapping_homeomorph_localDiffeomorph
  exact ⟨C.uncappingDiffeomorphOfHomeomorph hinterior hseam H hi hs, hcore⟩

end Uniqueness

theorem contMDiff_id_of_uncapping_generators
    (α β : ChartedSpace E3 C.UncappingQuotient)
    (hαi : letI := α; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hβi : letI := β; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hαs : letI := α; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (hβs : letI := β; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    @ContMDiff ℝ _ E3 _ _ E3 _ (𝓡 3) C.UncappingQuotient _ α
      E3 _ _ E3 _ (𝓡 3) C.UncappingQuotient _ β ∞ id := by
  let _ := β
  intro q
  rcases C.uncappingQuotient_covered_by_interior_and_seam q with ⟨y,hy⟩ | ⟨a,z,hz⟩
  · rw [← hy]
    exact @IsLocalDiffeomorphAt.contMDiffAt_of_comp ℝ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (𝓡 3) (𝓡 3) (𝓡 3) C.uncappingInterior _ _ _ _ _ α _ β
      ∞ _ y (hαi y) id ((hβi y).contMDiffAt)
  · rw [← hz]
    exact @IsLocalDiffeomorphAt.contMDiffAt_of_comp ℝ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (𝓡 3) _ _ _ _ _ _ α _ β
      ∞ _ _ (hαs a z) id ((hβs a z).contMDiffAt)

def uncappingStructureDiffeomorph
    (α β : ChartedSpace E3 C.UncappingQuotient)
    (hαi : letI := α; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hβi : letI := β; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hαs : letI := α; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (hβs : letI := β; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) :
    @Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 3) (𝓡 3)
      C.UncappingQuotient _ α C.UncappingQuotient _ β ∞ :=
  @Diffeomorph.mk ℝ _ _ _ _ _ _ _ _ _ _ _ (𝓡 3) (𝓡 3)
    _ _ α _ _ β ∞ (Equiv.refl _)
    (C.contMDiff_id_of_uncapping_generators α β hαi hβi hαs hβs)
    (C.contMDiff_id_of_uncapping_generators β α hβi hαi hβs hαs)

@[simp] theorem uncappingStructureDiffeomorph_apply
    (α β : ChartedSpace E3 C.UncappingQuotient)
    (hαi : letI := α; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hβi : letI := β; IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hαs : letI := α; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (hβs : letI := β; ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval))) (q : C.UncappingQuotient) :
    C.uncappingStructureDiffeomorph α β hαi hβi hαs hβs q = q := rfl

section OrientationTransport

variable [ChartedSpace E3 C.UncappingQuotient] [IsManifold (𝓡 3) ∞ C.UncappingQuotient]
  [PreconnectedSpace M.Carrier]

theorem preservesOrientation_uncapping_of_core
    (o : ManifoldOrientation (𝓡 3) C.UncappingQuotient 3)
    (D : C.UncappingQuotient ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier)
    (hcore : ∀ x : T.core, D (Quot.mk C.innerCapRelation
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x))) = x.val)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (x : T.core) :
    letI := C.coreCharts
    (𝓡∂ 3).IsInteriorPoint x →
      Orientation.map (Fin 3)
        ((hi ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩).mfderivToContinuousLinearEquiv
          (by simp)).toLinearEquiv
        (N.orientation.orientation (C.coreInclusion x)) =
          o.orientation (C.uncappingInteriorProjection
            ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩) →
      D.preservesOrientation o M.orientation := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  intro hx hproj
  let y : C.uncappingInterior := ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩
  let A := ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let B := (D.mfderivToContinuousLinearEquiv (by simp) (C.uncappingInteriorProjection y)).toLinearEquiv
  let L := ((C.isLocalDiffeomorphAt_uncappingInteriorMap_core D.toHomeomorph hcore x hx).mfderivToContinuousLinearEquiv
    (by simp)).toLinearEquiv
  have hlin : A.trans B = L := by
    apply LinearEquiv.ext
    intro w
    change mfderiv (𝓡 3) (𝓡 3) D (C.uncappingInteriorProjection y)
      (mfderiv (𝓡 3) (𝓡 3) C.uncappingInteriorProjection y w) =
      mfderiv (𝓡 3) (𝓡 3) (C.uncappingInteriorMap D.toHomeomorph) y w
    exact (mfderiv_comp_apply y (D.mdifferentiable (by simp) _)
      ((hi y).mdifferentiableAt (by simp)) w).symm
  have hor := C.uncappingInteriorMap_orientation_core D.toHomeomorph hcore x hx
  apply Diffeomorph.preservesOrientation_of_eq_at D o M.orientation (C.uncappingInteriorProjection y)
  change Orientation.map (Fin 3) B (o.orientation (C.uncappingInteriorProjection y)) = _
  change Orientation.map (Fin 3) A (N.orientation.orientation (C.coreInclusion x)) = _ at hproj
  erw [← hproj, ← DifferentialGeometry.orientation_map_trans A B, hlin]
  have hpoint : D (C.uncappingInteriorProjection y) = x.val :=
    C.uncappingInteriorMap_core D.toHomeomorph hcore x
  rw [hpoint]
  exact hor

end OrientationTransport

end DifferentialGeometry.Topology.SphericalCapping
