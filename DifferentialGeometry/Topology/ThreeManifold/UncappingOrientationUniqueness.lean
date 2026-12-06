module

public import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
public import DifferentialGeometry.Topology.ThreeManifold.UncappingSmoothStructure
public import DifferentialGeometry.Topology.ThreeManifold.UncappingInteriorCover
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Orientation
public import DifferentialGeometry.Topology.ThreeManifold.UncappingLocalMap
public import DifferentialGeometry.Topology.ThreeManifold.SmoothSchoenflies
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result

@[expose] public section

section

noncomputable section

open Set Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
private local instance constantCellCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
private local instance constantCellSmooth : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem eq_of_uncappingInterior_core {Y : Type*} (f : C.uncappingInterior → Y)
    (hf : IsLocallyConstant f) (v : Y)
    (hcore : letI := C.coreCharts
      ∀ x : T.core, (𝓡∂ 3).IsInteriorPoint x →
        f ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩ = v) :
    ∀ y, f y = v := by
  let _ := C.coreCharts
  let _ := C.coreSmooth
  let g : T.core → C.uncappingInterior :=
    fun x => ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩
  have hg : Continuous g := C.coreInclusion.continuous.subtype_mk _
  have hall : ∀ x : T.core, f (g x) = v := by
    have hc := (hf.comp_continuous hg).isClosed_fiber v
    have hi : (𝓡∂ 3).interior T.core ⊆ {x | (f ∘ g) x = v} := hcore
    exact fun x => (closure_minimal hi hc) (ModelWithCorners.dense_interior (𝓡∂ 3) x)
  intro y
  let z₀ : S2 := ⟨EuclideanSpace.single 0 1,by simp⟩
  let B : T.Boundary → ClosedCell 3 ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ ClosedCell 3 :=
    fun _ => Diffeomorph.refl _ _ ∞
  rcases C.uncappingInterior_cover B (by intros; rfl) (by intros; rfl) z₀ y with
    ⟨x,_,hy⟩ | ⟨b,z,hy⟩ | ⟨b,q,hq,hy⟩
  · have heq : y = g x := Subtype.ext hy
    rw [heq]
    exact hall x
  · have heq : y = g (T.coreBoundarySphere b (C.attaching b z)) :=
      Subtype.ext (hy.trans (C.boundary_eq b z))
    rw [heq]
    exact hall _
  · let R := Icc q.2 (1 : ℝ)
    let radial : R → ClosedCell 3 := fun r => ⟨r.val • q.1.val, by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [r.property.1,hq.1]),
        norm_eq_of_mem_sphere,mul_one]
      exact r.property.2⟩
    have hnorm (r : R) : ‖(radial r).val‖ = r.val := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [r.property.1,hq.1]),
        norm_eq_of_mem_sphere,mul_one]
    let γ : R → C.uncappingInterior := fun r => ⟨C.cap b (radial r),by
      apply C.cap_comp_homeomorph_notMem_iUnion_capBallChart_closedBall b (Homeomorph.refl _) (by intros; rfl)
      rw [hnorm]
      exact hq.1.trans_le r.property.1⟩
    have hγ : Continuous γ := by
      apply Continuous.subtype_mk
      apply (C.cap b).continuous.comp
      apply Continuous.subtype_mk
      exact continuous_subtype_val.smul continuous_const
    let _ : PreconnectedSpace R := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have heq := (hf.comp_continuous hγ).apply_eq_of_preconnectedSpace
      (⟨q.2,le_rfl,hq.2.le⟩ : R) (⟨1,hq.2.le,le_rfl⟩ : R)
    have hfirst : γ ⟨q.2,le_rfl,hq.2.le⟩ = y := by
      apply Subtype.ext
      rw [hy,C.capAnnulusInteriorChart_apply b (B b) z₀ q ⟨by linarith [hq.1],hq.2⟩]
      rfl
    have hlast : γ ⟨1,hq.2.le,le_rfl⟩ = g (T.coreBoundarySphere b (C.attaching b q.1)) := by
      apply Subtype.ext
      change C.cap b (radial _) = C.coreInclusion _
      have hrad : radial ⟨1,hq.2.le,le_rfl⟩ = sphereToClosedCell q.1 := by
        apply Subtype.ext
        exact one_smul ℝ q.1.val
      rw [hrad,C.boundary_eq]
    change f (γ _) = f (γ _) at heq
    rw [hfirst,hlast] at heq
    exact heq.trans (hall _)

end DifferentialGeometry.Topology.SphericalCapping
end
end

section

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem uncappingInteriorMap_preservesOrientation
    (H : C.UncappingQuotient ≃ₜ M.Carrier)
    (hcore : ∀ x : T.core, H (Quot.mk C.innerCapRelation
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x))) = x.val)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (C.uncappingInteriorMap H))
    (y : C.uncappingInterior) :
    Orientation.map (Fin 3) ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (N.orientation.orientation y.val) = M.orientation.orientation (C.uncappingInteriorMap H y) := by
  let f : C.uncappingInterior → Prop := fun z =>
    Orientation.map (Fin 3) ((hi z).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (N.orientation.orientation z.val) = M.orientation.orientation (C.uncappingInteriorMap H z)
  have hf : IsLocallyConstant f :=
    hi.orientation_agreement_isLocallyConstant (N.orientation.restrictOpen C.uncappingInterior) M.orientation
  have heq : f y = True := C.eq_of_uncappingInterior_core f hf True (by
    let _ := C.coreCharts
    let _ := C.coreSmooth
    intro x hx
    apply propext
    constructor
    · intro _; trivial
    · intro _
      change Orientation.map (Fin 3)
        ((hi _).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
          (N.orientation.orientation (C.coreInclusion x)) = _
      rw [C.uncappingInteriorMap_core H hcore x]
      exact C.uncappingInteriorMap_orientation_core H hcore x hx) y
  exact of_eq_true heq

end DifferentialGeometry.Topology.SphericalCapping
end
end

section

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

section Orientation

variable [ChartedSpace E3 C.UncappingQuotient] [IsManifold (𝓡 3) ∞ C.UncappingQuotient]

theorem uncappingInteriorProjection_orientation
    (o : ManifoldOrientation (𝓡 3) C.UncappingQuotient 3)
    (D : C.UncappingQuotient ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier)
    (hcore : ∀ x : T.core, D (Quot.mk C.innerCapRelation
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x))) = x.val)
    (hD : D.preservesOrientation o M.orientation)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (y : C.uncappingInterior) :
    Orientation.map (Fin 3) ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (N.orientation.orientation y.val) = o.orientation (C.uncappingInteriorProjection y) := by
  have hmap : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (C.uncappingInteriorMap D.toHomeomorph) :=
    fun z => (hi z).comp (𝓡 3) M.Carrier (D.isLocalDiffeomorph _)
  let A := ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  let B := (D.mfderivToContinuousLinearEquiv (by simp) (C.uncappingInteriorProjection y)).toLinearEquiv
  let L := ((hmap y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
  have hlin : A.trans B = L := by
    apply LinearEquiv.ext
    intro w
    change mfderiv (𝓡 3) (𝓡 3) D (C.uncappingInteriorProjection y)
      (mfderiv (𝓡 3) (𝓡 3) C.uncappingInteriorProjection y w) =
      mfderiv (𝓡 3) (𝓡 3) (C.uncappingInteriorMap D.toHomeomorph) y w
    exact (mfderiv_comp_apply y (D.mdifferentiable (by simp) _)
      ((hi y).mdifferentiableAt (by simp)) w).symm
  change Orientation.map (Fin 3) A (N.orientation.orientation y.val) = _
  apply (Orientation.map (Fin 3) B).injective
  erw [← DifferentialGeometry.orientation_map_trans A B,hlin]
  exact (C.uncappingInteriorMap_preservesOrientation D.toHomeomorph hcore hmap y).trans (hD _).symm

theorem exists_uncapping_orientation
    (D : C.UncappingQuotient ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier)
    (hcore : ∀ x : T.core, D (Quot.mk C.innerCapRelation
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x))) = x.val)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection) :
    ∃ o : ManifoldOrientation (𝓡 3) C.UncappingQuotient 3,
      D.preservesOrientation o M.orientation ∧
      ∀ y : C.uncappingInterior,
        Orientation.map (Fin 3) ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
          (N.orientation.orientation y.val) = o.orientation (C.uncappingInteriorProjection y) := by
  obtain ⟨o,ho⟩ := Manifold.exists_manifoldOrientation_diffeomorph_map D.symm M.orientation
  have hsymm : D.symm.preservesOrientation M.orientation o := by
    intro x
    rw [ho]
    beta_reduce
    change _ = Orientation.map (Fin 3)
      (D.symm.mfderivToContinuousLinearEquiv (by simp) (D (D.symm x))).toLinearEquiv
      (M.orientation.orientation (D (D.symm x)))
    rw [D.apply_symm_apply]
  have hD : D.preservesOrientation o M.orientation := by
    have heq : D.symm.symm = D := by ext q; rfl
    exact heq ▸ Diffeomorph.preservesOrientation_symm hsymm
  exact ⟨o,hD,C.uncappingInteriorProjection_orientation o D hcore hD hi⟩

end Orientation

theorem exists_oriented_uncapping_smooth_structure :
    ∃ charts : ChartedSpace E3 C.UncappingQuotient,
      let _ := charts
      ∃ _ : IsManifold (𝓡 3) ∞ C.UncappingQuotient,
        ∃ o : ManifoldOrientation (𝓡 3) C.UncappingQuotient 3,
          ∃ D : C.UncappingQuotient ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier,
            (∀ x : T.core, D (Quot.mk C.innerCapRelation
              (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
                (C.coreImageHomeomorph x))) = x.val) ∧
            D.preservesOrientation o M.orientation ∧
            ∃ hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection,
              (∀ y : C.uncappingInterior,
                Orientation.map (Fin 3) ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
                  (N.orientation.orientation y.val) = o.orientation (C.uncappingInteriorProjection y)) ∧
              ∀ (a : T.Index) (z : S2),
                IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
                  (z,(⟨0,by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)) := by
  obtain ⟨charts,smooth,D,hcore,hi,hs⟩ := C.exists_uncapping_smooth_structure
  let _ := charts
  let _ := smooth
  obtain ⟨o,ho,hproj⟩ := C.exists_uncapping_orientation D hcore hi
  exact ⟨charts,smooth,o,D,hcore,ho,hi,hproj,hs⟩

end DifferentialGeometry.Topology.SphericalCapping
end
end

section

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1
local notation "Annulus" => S2 × Icc (1 / 4 : ℝ) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

theorem eq_of_uncappingInteriorProjection {Y : Type*} (f : C.UncappingQuotient → Y)
    (hf : IsLocallyConstant f) (v : Y)
    (hi : ∀ y : C.uncappingInterior, f (C.uncappingInteriorProjection y) = v)
    (q : C.UncappingQuotient) : f q = v := by
  rcases C.uncappingQuotient_covered_by_interior_and_seam q with ⟨y,rfl⟩ | ⟨a,z,rfl⟩
  · exact hi y
  · let γ : Icc (1 / 4 : ℝ) 1 → C.UncappingQuotient := fun r =>
      Quot.mk C.innerCapRelation (adjunctionCell (capAnnuliBoundaryInclusion (T := T))
        C.capAnnuliAttachingMap ⟨(a,false),-z,r⟩)
    have hγ : Continuous γ := continuous_quot_mk.comp
      ((continuous_adjunctionCell _ _).comp
        (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id)))
    let _ : PreconnectedSpace (Icc (1 / 4 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have heq := (hf.comp_continuous hγ).apply_eq_of_preconnectedSpace
      (⟨1 / 4,by norm_num⟩ : Icc (1 / 4 : ℝ) 1) ⟨1,by norm_num⟩
    have hfirst : C.uncappingSeam a (z,⟨0,by constructor <;> norm_num⟩) = γ ⟨1 / 4,by norm_num⟩ := by
      simpa only [add_zero] using C.uncappingSeam_of_nonneg a
        (z,⟨0,by constructor <;> norm_num⟩) (by norm_num)
    let x := T.coreBoundarySphere (a,false) (C.attaching (a,false) (-z))
    let y : C.uncappingInterior := ⟨C.coreInclusion x,C.coreInclusion_mem_uncappingInterior x⟩
    have hlast : C.uncappingInteriorProjection y = γ ⟨1,by norm_num⟩ := by
      apply C.uncappingProjection_annulus (a,false) (-z,⟨1,by norm_num⟩)
      change C.coreInclusion x = C.capAnnulusMap (a,false) (-z,⟨1,by norm_num⟩)
      rw [C.capAnnulusMap_outer]
    change f (γ _) = f (γ _) at heq
    rw [hfirst]
    exact heq.trans (hlast ▸ hi y)

end DifferentialGeometry.Topology.SphericalCapping
end
end

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.SphericalCapping

universe u
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)
  [ChartedSpace E3 C.UncappingQuotient] [IsManifold (𝓡 3) ∞ C.UncappingQuotient]

theorem uncapping_orientation_unique
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (o₁ o₂ : ManifoldOrientation (𝓡 3) C.UncappingQuotient 3)
    (h₁ : ∀ y : C.uncappingInterior,
      Orientation.map (Fin 3) ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (N.orientation.orientation y.val) = o₁.orientation (C.uncappingInteriorProjection y))
    (h₂ : ∀ y : C.uncappingInterior,
      Orientation.map (Fin 3) ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (N.orientation.orientation y.val) = o₂.orientation (C.uncappingInteriorProjection y)) : o₁ = o₂ := by
  have hf : IsLocallyConstant (fun q => o₁.orientation q = o₂.orientation q) := by
    let h := Diffeomorph.refl (𝓡 3) C.UncappingQuotient ∞
    have hc := h.isLocalDiffeomorph.orientation_agreement_isLocallyConstant o₁ o₂
    have heq (q : C.UncappingQuotient) :
        ((h.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv =
          LinearEquiv.refl ℝ (TangentSpace (𝓡 3) q) := by
      apply LinearEquiv.ext
      intro w
      change mfderiv (𝓡 3) (𝓡 3) id q w = w
      rw [mfderiv_id]
      rfl
    have heqfun : (fun q => Orientation.map (Fin 3)
        ((h.isLocalDiffeomorph q).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
          (o₁.orientation q) = o₂.orientation (h q)) =
        (fun q => o₁.orientation q = o₂.orientation q) := by
      funext q
      erw [heq,Orientation.map_refl]
      rfl
    exact heqfun ▸ hc
  apply ManifoldOrientation.ext
  intro q
  apply of_eq_true
  exact C.eq_of_uncappingInteriorProjection _ hf True (fun y =>
    propext ⟨fun _ => trivial,fun _ => (h₁ y).symm.trans (h₂ y)⟩) q

theorem preservesOrientation_uncapping
    (o : ManifoldOrientation (𝓡 3) C.UncappingQuotient 3)
    (D : C.UncappingQuotient ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier)
    (hcore : ∀ x : T.core, D (Quot.mk C.innerCapRelation
      (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
        (C.coreImageHomeomorph x))) = x.val)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hproj : ∀ y : C.uncappingInterior,
      Orientation.map (Fin 3) ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (N.orientation.orientation y.val) = o.orientation (C.uncappingInteriorProjection y)) :
    D.preservesOrientation o M.orientation := by
  obtain ⟨o',hD,hproj'⟩ := C.exists_uncapping_orientation D hcore hi
  exact C.uncapping_orientation_unique hi o' o hproj' hproj ▸ hD

theorem exists_oriented_uncapping_diffeomorph
    (o : ManifoldOrientation (𝓡 3) C.UncappingQuotient 3)
    (hi : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ C.uncappingInteriorProjection)
    (hs : ∀ (a : T.Index) (z : S2),
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (C.uncappingSeam a)
        (z, (⟨0, by constructor <;> norm_num⟩ : ConnectedSumQuotient.collarInterval)))
    (hproj : ∀ y : C.uncappingInterior,
      Orientation.map (Fin 3) ((hi y).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (N.orientation.orientation y.val) = o.orientation (C.uncappingInteriorProjection y)) :
    ∃ D : C.UncappingQuotient ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.Carrier,
      (∀ x : T.core, D (Quot.mk C.innerCapRelation
        (adjunctionLower (i := capAnnuliBoundaryInclusion (T := T)) C.capAnnuliAttachingMap
          (C.coreImageHomeomorph x))) = x.val) ∧ D.preservesOrientation o M.orientation := by
  obtain ⟨D,hcore⟩ := C.exists_uncapping_diffeomorph hi hs
  exact ⟨D,hcore,C.preservesOrientation_uncapping o D hcore hi hproj⟩

end DifferentialGeometry.Topology.SphericalCapping
