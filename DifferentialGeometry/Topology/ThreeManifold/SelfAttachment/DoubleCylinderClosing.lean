module

public import DifferentialGeometry.Topology.Manifold.SphereCylinderReturnDegree
public import DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.DoubleCylinderMappingTorus
public import DifferentialGeometry.Topology.Manifold.CylinderCollar.DoubleSlabMatching
public import DifferentialGeometry.Topology.ThreeManifold.SelfAttachment.DoubleCylinderInterior
public import DifferentialGeometry.Topology.ThreeManifold.SphereMappingTorusTrivialization
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

section DoubleCylinderRealization

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
  (a c : Cylinder → M) (ha : Continuous a) (hc : Continuous c)
  (hai : Injective a) (hci : Injective c)
  (hcover : range a ∪ range c = univ)
  (hcross : ∀ p q, a p = c q ↔ ∃ z : Bool × SphereTwo,
    Defs.boundaryInclusion z = p ∧ attachingMap f z = q)

def ambientHomeomorph : Space f ≃ₜ M := by
  have hsurj : Surjective (Sum.elim a c) := by
    intro y
    have hy : y ∈ range a ∪ range c := hcover.symm ▸ mem_univ y
    rcases hy with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · exact ⟨Sum.inl p, rfl⟩
    · exact ⟨Sum.inr q, rfl⟩
  have hquot : _root_.Topology.IsQuotientMap (Sum.elim a c) :=
    _root_.Topology.IsQuotientMap.of_surjective_continuous hsurj
      (continuous_sum_dom.mpr ⟨ha, hc⟩)
  exact adjunctionHomeomorphOfFibers Defs.boundaryInclusion (attachingMap f)
    (Sum.elim a c) hquot hai hci hcross

@[simp] theorem ambientHomeomorph_mk (p : Cylinder ⊕ Cylinder) :
    ambientHomeomorph f a c ha hc hai hci hcover hcross
      (adjunctionMk Defs.boundaryInclusion (attachingMap f) p) = Sum.elim a c p := rfl

@[simp] theorem ambientHomeomorph_band (p : Cylinder) :
    ambientHomeomorph f a c ha hc hai hci hcover hcross (band f p) = a p := rfl

@[simp] theorem ambientHomeomorph_core (p : Cylinder) :
    ambientHomeomorph f a c ha hc hai hci hcover hcross (core f p) = c p := rfl

def ambientMappingTorusHomeomorph : M ≃ₜ SphereMappingTorus f :=
  (ambientHomeomorph f a c ha hc hai hci hcover hcross).symm.trans (mappingTorusHomeomorph f)

@[simp] theorem ambientMappingTorusHomeomorph_band (p : Cylinder) :
    ambientMappingTorusHomeomorph f a c ha hc hai hci hcover hcross (a p) =
      bandToMappingTorus f p := by
  change mappingTorusHomeomorph f
    ((ambientHomeomorph f a c ha hc hai hci hcover hcross).symm (a p)) = _
  rw [← ambientHomeomorph_band f a c ha hc hai hci hcover hcross p,
    Homeomorph.symm_apply_apply]
  rfl

@[simp] theorem ambientMappingTorusHomeomorph_core (p : Cylinder) :
    ambientMappingTorusHomeomorph f a c ha hc hai hci hcover hcross (c p) =
      coreToMappingTorus f p := by
  change mappingTorusHomeomorph f
    ((ambientHomeomorph f a c ha hc hai hci hcover hcross).symm (c p)) = _
  rw [← ambientHomeomorph_core f a c ha hc hai hci hcover hcross p,
    Homeomorph.symm_apply_apply]
  rfl

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

variable {M : Type*}
  (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) (a c : Cylinder → M)
  (hai : Injective a) (hci : Injective c)
  (hinter : range a ∩ range c ⊆
    range (fun z => c (z, ⟨0, by norm_num⟩)) ∪
      range (fun z => c (z, ⟨1, by norm_num⟩)))
  (hzero : ∀ z, a (z, ⟨0, by norm_num⟩) = c (z, ⟨0, by norm_num⟩))
  (hone : ∀ z, a (z, ⟨1, by norm_num⟩) = c (f.symm z, ⟨1, by norm_num⟩))

include hai hci hinter hzero hone in
theorem band_eq_core_iff_of_boundary_eq (p q : Cylinder) :
    a p = c q ↔ ∃ z : Bool × SphereTwo,
      Defs.boundaryInclusion z = p ∧ attachingMap f z = q := by
  constructor
  · intro hpq
    have hm : a p ∈ range a ∩ range c := ⟨⟨p, rfl⟩, ⟨q, hpq.symm⟩⟩
    rcases hinter hm with ⟨z, hz⟩ | ⟨z, hz⟩
    · refine ⟨(false, z), hai ((hzero z).trans hz), hci (hz.trans hpq)⟩
    · refine ⟨(true, f z), ?_, ?_⟩
      · apply hai
        change a (f z, ⟨1, by norm_num⟩) = a p
        rw [hone, f.symm_apply_apply]
        exact hz
      · apply hci
        change c (f.symm (f z), ⟨1, by norm_num⟩) = c q
        rw [f.symm_apply_apply]
        exact hz.trans hpq
  · rintro ⟨⟨b, z⟩, rfl, rfl⟩
    cases b
    · exact hzero z
    · exact hone z

variable [TopologicalSpace M] [T2Space M]
  (ha : Continuous a) (hc : Continuous c) (hcover : range a ∪ range c = univ)

def ambientMappingTorusHomeomorphOfBoundaryEquations : M ≃ₜ SphereMappingTorus f :=
  ambientMappingTorusHomeomorph f a c ha hc hai hci hcover
    (band_eq_core_iff_of_boundary_eq f a c hai hci hinter hzero hone)

@[simp] theorem ambientMappingTorusHomeomorphOfBoundaryEquations_band (p : Cylinder) :
    ambientMappingTorusHomeomorphOfBoundaryEquations f a c hai hci hinter hzero hone
      ha hc hcover (a p) = bandToMappingTorus f p :=
  ambientMappingTorusHomeomorph_band f a c ha hc hai hci hcover _ p

@[simp] theorem ambientMappingTorusHomeomorphOfBoundaryEquations_core (p : Cylinder) :
    ambientMappingTorusHomeomorphOfBoundaryEquations f a c hai hci hinter hzero hone
      ha hc hcover (c p) = coreToMappingTorus f p :=
  ambientMappingTorusHomeomorph_core f a c ha hc hai hci hcover _ p

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment
end
end
end DoubleCylinderRealization

section DoubleCylinderSmoothRealization

noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

abbrev DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

def slabMap (c : PartialDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I (SphereTwo × ℝ) M ∞) (p : Cylinder) : M :=
  c (p.1,p.2.val)

theorem continuous_slabMap (c : PartialDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I (SphereTwo × ℝ) M ∞)
    (hc : univ ×ˢ Icc (0 : ℝ) 1 ⊆ c.source) : Continuous (slabMap c) :=
  continuousOn_univ.mp (c.contMDiffOn_toFun.continuousOn.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
    (fun p _ => hc ⟨mem_univ _,p.2.property⟩))

theorem slabMap_injective (c : PartialDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I (SphereTwo × ℝ) M ∞)
    (hc : univ ×ˢ Icc (0 : ℝ) 1 ⊆ c.source) : Injective (slabMap c) := by
  intro p q h
  have heq := c.injOn (hc ⟨mem_univ _,p.2.property⟩) (hc ⟨mem_univ _,q.2.property⟩) h
  apply Prod.ext
  · exact congrArg (fun x : SphereTwo × ℝ => x.1) heq
  · exact Subtype.ext (congrArg (fun x : SphereTwo × ℝ => x.2) heq)

theorem range_slabMap (c : PartialDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I (SphereTwo × ℝ) M ∞) :
    range (slabMap c) = c '' (univ ×ˢ Icc (0 : ℝ) 1) := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(p.1,p.2.val),⟨mem_univ _,p.2.property⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(p.1,⟨p.2,hp.2⟩),rfl⟩

private theorem lowerSeam_zero (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) (z : SphereTwo) :
    lowerSeam f ⟨(z,0),mem_univ _,by norm_num⟩ = core f (z,⟨0,by norm_num⟩) := by
  simp only [lowerSeam,le_refl,dite_eq_left]

private theorem upperSeam_zero (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) (z : SphereTwo) :
    upperSeam f ⟨(z,0),mem_univ _,by norm_num⟩ = band f (f z,⟨1,by norm_num⟩) := by
  simp only [upperSeam,le_refl,dite_eq_left,sub_zero]

private theorem interior_zero_seam_cover
    (f : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) (q : Space f) :
    (∃ p : Interior, interiorCore f p = q) ∨
      (∃ p : Interior, interiorBand f p = q) ∨
      (∃ z : SphereTwo, lowerSeam f ⟨(z,0),mem_univ _,by norm_num⟩ = q) ∨
      ∃ z : SphereTwo, upperSeam f ⟨(z,0),mem_univ _,by norm_num⟩ = q := by
  induction q using Quot.inductionOn with
  | h q =>
    cases q with
    | inl p =>
      by_cases hz : p.2.val = 0
      · right; right; left
        refine ⟨p.1,?_⟩
        rw [lowerSeam_zero]
        have hp : p = (p.1,⟨0,by norm_num⟩) := by
          apply Prod.ext
          · rfl
          · exact Subtype.ext hz
        rw [hp]
        exact (adjunction_coherence Defs.boundaryInclusion (attachingMap f) (false,p.1)).symm
      · by_cases ho : p.2.val = 1
        · right; right; right
          refine ⟨f.symm p.1,?_⟩
          rw [upperSeam_zero,f.apply_symm_apply]
          apply congrArg (band f)
          apply Prod.ext
          · rfl
          · exact Subtype.ext ho.symm
        · right; left
          exact ⟨⟨(p.1,p.2.val),mem_univ _,lt_of_le_of_ne p.2.property.1 (Ne.symm hz),
            lt_of_le_of_ne p.2.property.2 ho⟩,rfl⟩
    | inr p =>
      by_cases hz : p.2.val = 0
      · right; right; left
        refine ⟨p.1,?_⟩
        rw [lowerSeam_zero]
        apply congrArg (core f)
        apply Prod.ext
        · rfl
        · exact Subtype.ext hz.symm
      · by_cases ho : p.2.val = 1
        · right; right; right
          refine ⟨p.1,?_⟩
          rw [upperSeam_zero]
          have hh := adjunction_coherence Defs.boundaryInclusion (attachingMap f) (true,f p.1)
          change band f (f p.1,⟨1,by norm_num⟩) = core f (f.symm (f p.1),⟨1,by norm_num⟩) at hh
          rw [f.symm_apply_apply] at hh
          refine hh.trans ?_
          apply congrArg (core f)
          apply Prod.ext
          · rfl
          · exact Subtype.ext ho.symm
        · left
          exact ⟨⟨(p.1,p.2.val),mem_univ _,lt_of_le_of_ne p.2.property.1 (Ne.symm hz),
            lt_of_le_of_ne p.2.property.2 ho⟩,rfl⟩

theorem isLocalDiffeomorph_ambient_of_collar_equations
    (J : SphereMappingTorusIsotopy)
    (hJ : ContMDiff DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))
    (a c : PartialDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I (SphereTwo × ℝ) M ∞)
    (ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source)
    (hc : univ ×ˢ Icc (0 : ℝ) 1 ⊆ c.source)
    (hlo : ∀ z : SphereTwo, (a : SphereTwo × ℝ → M) =ᶠ[𝓝 (z,0)] (fun q => c (q.1,-q.2)))
    (hhi : ∀ z : SphereTwo, (a : SphereTwo × ℝ → M) =ᶠ[𝓝 (z,1)] (fun q => c (J.target.symm q.1,2-q.2)))
    (H₀ : Space J.target ≃ₜ M)
    (hband : ∀ p : Cylinder, H₀ (band J.target p) = slabMap a p)
    (hcore : ∀ p : Cylinder, H₀ (core J.target p) = slabMap c p) :
    let _ := sphereMappingTorusChartedSpace J.flatten
    let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
      (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (mappingTorusHomeomorph J.target)
    IsLocalDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ H₀ := by
  let _ := sphereMappingTorusChartedSpace J.flatten
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (mappingTorusHomeomorph J.target)
  have hci : IsLocalDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ (H₀ ∘ interiorCore J.target) := by
    have hh : IsLocalDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ (fun p : Interior => c p.val) :=
      DifferentialGeometry.isLocalDiffeomorph_restrict_open Interior (fun p =>
        c.isLocalDiffeomorphAt _ _ ∞ (hc ⟨mem_univ _,p.property.2.1.le,p.property.2.2.le⟩))
    have heq : H₀ ∘ interiorCore J.target = (fun p : Interior => c p.val) := by
      funext p
      exact hcore _
    exact heq ▸ hh
  have hai : IsLocalDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ (H₀ ∘ interiorBand J.target) := by
    have hh : IsLocalDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ (fun p : Interior => a p.val) :=
      DifferentialGeometry.isLocalDiffeomorph_restrict_open Interior (fun p =>
        a.isLocalDiffeomorphAt _ _ ∞ (ha ⟨mem_univ _,p.property.2.1.le,p.property.2.2.le⟩))
    have heq : H₀ ∘ interiorBand J.target = (fun p : Interior => a p.val) := by
      funext p
      exact hband _
    exact heq ▸ hh
  have hls (z : SphereTwo) : IsLocalDiffeomorphAt DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ (H₀ ∘ lowerSeam J.target)
      (⟨(z,0),mem_univ _,by norm_num⟩ : Topology.sphereMappingTorusSeamDomain) := by
    let p₀ : Topology.sphereMappingTorusSeamDomain := ⟨(z,0),mem_univ _,by norm_num⟩
    have hlocal : IsLocalDiffeomorphAt DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ (fun p : Topology.sphereMappingTorusSeamDomain => c p.val) p₀ :=
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val Topology.sphereMappingTorusSeamDomain p₀).comp I M
        (c.isLocalDiffeomorphAt _ _ ∞ (hc ⟨mem_univ _,by constructor <;> norm_num⟩))
    have ht : Tendsto (fun p : Topology.sphereMappingTorusSeamDomain => (p.val.1,-p.val.2)) (𝓝 p₀) (𝓝 (z,0)) := by
      have hh : Continuous (fun p : Topology.sphereMappingTorusSeamDomain => (p.val.1,-p.val.2)) :=
        (continuous_fst.comp continuous_subtype_val).prodMk (continuous_snd.comp continuous_subtype_val).neg
      simpa only [p₀,neg_zero] using hh.tendsto p₀
    apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq _ hlocal
    filter_upwards [(hlo z).comp_tendsto ht] with p hp
    change H₀ (lowerSeam J.target p) = c p.val
    unfold lowerSeam
    split_ifs with h
    · exact hcore _
    · rw [hband]
      change a (p.val.1,-p.val.2) = c p.val
      change a (p.val.1,-p.val.2) = c (p.val.1,- -p.val.2) at hp
      simpa only [neg_neg,Prod.mk.eta] using hp
  have hus (z : SphereTwo) : IsLocalDiffeomorphAt DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ (H₀ ∘ upperSeam J.target)
      (⟨(z,0),mem_univ _,by norm_num⟩ : Topology.sphereMappingTorusSeamDomain) := by
    let p₀ : Topology.sphereMappingTorusSeamDomain := ⟨(z,0),mem_univ _,by norm_num⟩
    let T : (SphereTwo × ℝ) ≃ₘ⟮DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel,DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel⟯ (SphereTwo × ℝ) :=
      Diffeomorph.fiberwiseAffine (fun _ => (1:ℝ)) (fun _ => (1:ℝ))
        contMDiff_const contMDiff_const (fun _ => one_ne_zero)
    have hT (q : SphereTwo × ℝ) : T q = (q.1,1+q.2) := by
      change (q.1,1+1*q.2) = _
      rw [one_mul]
    have hlocT := (DifferentialGeometry.isLocalDiffeomorph_subtype_val Topology.sphereMappingTorusSeamDomain p₀).comp DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel (SphereTwo × ℝ)
      (T.isLocalDiffeomorph p₀.val)
    have hmem : T p₀.val ∈ c.source := by
      rw [hT]
      exact hc ⟨mem_univ _,by constructor <;> norm_num [p₀]⟩
    have hlocal := hlocT.comp I M (c.isLocalDiffeomorphAt _ _ ∞ hmem)
    have ht : Tendsto (fun p : Topology.sphereMappingTorusSeamDomain => (J.target p.val.1,1-p.val.2))
        (𝓝 p₀) (𝓝 (J.target z,1)) := by
      have hh : Continuous (fun p : Topology.sphereMappingTorusSeamDomain => (J.target p.val.1,1-p.val.2)) :=
        (J.target.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_const.sub (continuous_snd.comp continuous_subtype_val))
      simpa only [p₀,sub_zero] using hh.tendsto p₀
    apply DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.IsLocalDiffeomorphAt.of_eventuallyEq _ hlocal
    filter_upwards [(hhi (J.target z)).comp_tendsto ht] with p hp
    change H₀ (upperSeam J.target p) = c (T p.val)
    rw [hT]
    unfold upperSeam
    split_ifs with h
    · rw [hband]
      change a (J.target p.val.1,1-p.val.2) = _
      change a (J.target p.val.1,1-p.val.2) = c (J.target.symm (J.target p.val.1),2-(1-p.val.2)) at hp
      rw [J.target.symm_apply_apply] at hp
      exact hp.trans (congrArg c (by congr 1; ring))
    · exact hcore _
  change IsLocalDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ H₀
  intro q
  rcases interior_zero_seam_cover J.target q with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨z,rfl⟩ | ⟨z,rfl⟩
  · exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hci p) (interiorCore_isLocalDiffeomorph J hJ hJi p)
  · exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hai p) (interiorBand_isLocalDiffeomorph J hJ hJi p)
  · exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hls z) (lowerSeam_isLocalDiffeomorph J _)
  · exact DifferentialGeometry.isLocalDiffeomorphAt_of_comp (hus z) (upperSeam_isLocalDiffeomorph J hJ hJi _)

theorem exists_mappingTorus_diffeomorph_of_double_slab
    [T2Space M]
    (J : SphereMappingTorusIsotopy)
    (hJ : ContMDiff DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))
    (a c : PartialDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I (SphereTwo × ℝ) M ∞)
    (ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source)
    (hc : univ ×ˢ Icc (0 : ℝ) 1 ⊆ c.source)
    (hzero : ∀ z : SphereTwo, a (z,0) = c (z,0))
    (hone : ∀ z : SphereTwo, a (z,1) = c (J.target.symm z,1))
    (hmeet : a '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ c '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      c '' (univ ×ˢ ({0} : Set ℝ)) ∪ c '' (univ ×ˢ ({1} : Set ℝ)))
    (hcover : a '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ c '' (univ ×ˢ Icc (0 : ℝ) 1) = univ) :
    ∃ G : (SphereTwo × ℝ) ≃ₘ⟮DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel,DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel⟯ (SphereTwo × ℝ),
      G '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
      (∀ z : SphereTwo, G (z,0) = (z,0)) ∧ (∀ z : SphereTwo, G (z,1) = (z,1)) ∧
      (∀ z : SphereTwo, (fun q => a (G q)) =ᶠ[𝓝 (z,0)] (fun q => c (q.1,-q.2))) ∧
      (∀ z : SphereTwo, (fun q => a (G q)) =ᶠ[𝓝 (z,1)] (fun q => c (J.target.symm q.1,2-q.2))) ∧
      let _ := sphereMappingTorusChartedSpace J.flatten
      ∃ D : M ≃ₘ⟮I,DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel⟯ SphereMappingTorus J.target,
        (∀ p : Cylinder, D (a (G (p.1,p.2.val))) = bandToMappingTorus J.target p) ∧
        ∀ p : Cylinder, D (c (p.1,p.2.val)) = coreToMappingTorus J.target p := by
  obtain ⟨G,hGb,hG0,hG1,hGlo,hGhi⟩ :=
    Manifold.exists_double_slab_collar_matching a c J.target ha hc hzero hone hmeet
  let a' := G.toPartialDiffeomorph.trans a
  have ha' : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a'.source := by
    intro q hq
    refine ⟨mem_univ _,ha ?_⟩
    change G q ∈ univ ×ˢ Icc (0 : ℝ) 1
    rw [← hGb]
    exact mem_image_of_mem G hq
  have ha'i : a' '' (univ ×ˢ Icc (0 : ℝ) 1) = a '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    calc
      _ = a '' (G '' (univ ×ˢ Icc (0 : ℝ) 1)) := by rw [image_image]; rfl
      _ = _ := by rw [hGb]
  have ha'0 (z : SphereTwo) : slabMap a' (z,⟨0,by norm_num⟩) = slabMap c (z,⟨0,by norm_num⟩) := by
    change a (G (z,0)) = c (z,0)
    rw [hG0,hzero]
  have ha'1 (z : SphereTwo) : slabMap a' (z,⟨1,by norm_num⟩) = slabMap c (J.target.symm z,⟨1,by norm_num⟩) := by
    change a (G (z,1)) = c (J.target.symm z,1)
    rw [hG1,hone]
  have hcross := band_eq_core_iff_of_boundary_eq J.target (slabMap a') (slabMap c)
    (slabMap_injective a' ha') (slabMap_injective c hc) (by
      rw [range_slabMap,range_slabMap,ha'i]
      intro y hy
      rcases hmeet hy with ⟨q,hq,hqy⟩ | ⟨q,hq,hqy⟩
      · left
        refine ⟨q.1,?_⟩
        change c (q.1,0) = y
        have he : q = (q.1,0) := Prod.ext rfl hq.2
        exact he ▸ hqy
      · right
        refine ⟨q.1,?_⟩
        change c (q.1,1) = y
        have he : q = (q.1,1) := Prod.ext rfl hq.2
        exact he ▸ hqy) ha'0 ha'1
  have hcov : range (slabMap a') ∪ range (slabMap c) = univ := by
    rw [range_slabMap,range_slabMap,ha'i,hcover]
  let H₀ := ambientHomeomorph J.target (slabMap a') (slabMap c)
    (continuous_slabMap a' ha') (continuous_slabMap c hc) (slabMap_injective a' ha')
    (slabMap_injective c hc) hcov hcross
  let _ := sphereMappingTorusChartedSpace J.flatten
  let _ := DifferentialGeometry.Manifold.Homeomorph.pullbackChartedSpace
    (H := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ) (mappingTorusHomeomorph J.target)
  have hloc : IsLocalDiffeomorph DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel I ∞ H₀ := isLocalDiffeomorph_ambient_of_collar_equations
    J hJ hJi a' c ha' hc hGlo hGhi H₀ (fun _ => rfl) (fun _ => rfl)
  let A : Space J.target ≃ₘ⟮DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel,I⟯ M := hloc.diffeomorphOfBijective H₀.bijective
  let B := DifferentialGeometry.Manifold.Homeomorph.pullbackDiffeomorph
    (I := DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel) (n := ∞) (mappingTorusHomeomorph J.target)
  let D := A.symm.trans B
  refine ⟨G,hGb,hG0,hG1,hGlo,hGhi,?_⟩
  change ∃ D : M ≃ₘ⟮I,DoubleCylinderClosing.DoubleCylinderSmoothRealization.CollarModel⟯ SphereMappingTorus J.target, _
  refine ⟨D,?_,?_⟩
  · intro p
    change B (A.symm (a (G (p.1,p.2.val)))) = bandToMappingTorus J.target p
    have hA : A (band J.target p) = a (G (p.1,p.2.val)) := rfl
    rw [← hA,A.symm_apply_apply]
    rfl
  · intro p
    change B (A.symm (c (p.1,p.2.val))) = coreToMappingTorus J.target p
    have hA : A (core J.target p) = c (p.1,p.2.val) := rfl
    rw [← hA,A.symm_apply_apply]
    rfl

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment
end
end DoubleCylinderSmoothRealization

noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.SelfAttachment

abbrev DoubleCylinderClosing.CollarModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

theorem exists_mappingTorus_diffeomorph_of_opposite_slabs
    (J : SphereMappingTorusIsotopy)
    (hJ : ContMDiff DoubleCylinderClosing.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => J.isotopy p.2 p.1))
    (hJi : ContMDiff DoubleCylinderClosing.CollarModel (𝓡 2) ∞ (fun p : SphereTwo × ℝ => (J.isotopy p.2).symm p.1))
    (A P : PartialDiffeomorph DoubleCylinderClosing.CollarModel I (SphereTwo × ℝ) M ∞)
    (η κ : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
    (hmonodromy : J.target = κ.symm.trans η)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source)
    (hP : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (hzero : ∀ z : SphereTwo, A (z,0) = P (κ z,1))
    (hone : ∀ z : SphereTwo, A (z,1) = P (η z,0))
    (hmeet : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)))
    (hcover : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1) = univ) :
    ∃ K : (SphereTwo × ℝ) ≃ₘ⟮DoubleCylinderClosing.CollarModel,DoubleCylinderClosing.CollarModel⟯ (SphereTwo × ℝ),
      K '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 ∧
      (∀ z : SphereTwo, K (z,0) = (η.symm z,1)) ∧
      (∀ z : SphereTwo, K (z,1) = (η.symm z,0)) ∧
      (∀ z : SphereTwo, (fun q => A (K q)) =ᶠ[𝓝 (z,0)] (fun q => P (q.1,-q.2))) ∧
      (∀ z : SphereTwo, (fun q => A (K q)) =ᶠ[𝓝 (z,1)] (fun q => P (J.target.symm q.1,2-q.2))) ∧
      let _ := sphereMappingTorusChartedSpace J.flatten
      ∃ D : M ≃ₘ⟮I,DoubleCylinderClosing.CollarModel⟯ SphereMappingTorus J.target,
        (∀ p : Cylinder, D (A (K (p.1,p.2.val))) = bandToMappingTorus J.target p) ∧
        ∀ p : Cylinder, D (P (p.1,p.2.val)) = coreToMappingTorus J.target p := by
  let R : (SphereTwo × ℝ) ≃ₘ⟮DoubleCylinderClosing.CollarModel,DoubleCylinderClosing.CollarModel⟯ (SphereTwo × ℝ) :=
    (η.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).trans
      (Diffeomorph.fiberwiseAffine (fun _ => (1:ℝ)) (fun _ => (-1:ℝ))
        contMDiff_const contMDiff_const (fun _ => by norm_num))
  have hR (q : SphereTwo × ℝ) : R q = (η.symm q.1,1-q.2) := by
    change (η.symm q.1,1 + -1*q.2) = _
    rw [neg_one_mul]
    rfl
  have hRb : R '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [hR]
      exact ⟨mem_univ _,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
    · intro hq
      refine ⟨(η q.1,1-q.2),⟨mem_univ _,by constructor <;> linarith [hq.2.1,hq.2.2]⟩,?_⟩
      rw [hR,η.symm_apply_apply,sub_sub_cancel]
  let a := R.toPartialDiffeomorph.trans A
  have ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source := by
    intro q hq
    refine ⟨mem_univ _,hA ?_⟩
    change R q ∈ univ ×ˢ Icc (0 : ℝ) 1
    rw [← hRb]
    exact mem_image_of_mem R hq
  have hai : a '' (univ ×ˢ Icc (0 : ℝ) 1) = A '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    calc
      _ = A '' (R '' (univ ×ˢ Icc (0 : ℝ) 1)) := by rw [image_image]; rfl
      _ = _ := by rw [hRb]
  have ha0 (z : SphereTwo) : a (z,0) = P (z,0) := by
    change A (R (z,0)) = _
    rw [hR,sub_zero,hone,η.apply_symm_apply]
  have ha1 (z : SphereTwo) : a (z,1) = P (J.target.symm z,1) := by
    change A (R (z,1)) = _
    rw [hR,sub_self,hzero,hmonodromy]
    rfl
  obtain ⟨G,hGb,hG0,hG1,hGlo,hGhi,hD⟩ := exists_mappingTorus_diffeomorph_of_double_slab J hJ hJi a P ha hP
    ha0 ha1 (by rw [hai]; exact hmeet) (by rw [hai]; exact hcover)
  let K := G.trans R
  refine ⟨K,?_,?_,?_,hGlo,hGhi,?_⟩
  · calc
      _ = R '' (G '' (univ ×ˢ Icc (0 : ℝ) 1)) := by rw [image_image]; rfl
      _ = _ := by rw [hGb,hRb]
  · intro z
    change R (G (z,0)) = _
    rw [hG0,hR,sub_zero]
  · intro z
    change R (G (z,1)) = _
    rw [hG1,hR,sub_self]
  · exact hD

theorem nonempty_diffeomorph_sphereTwoTimesCircle_of_opposite_slabs
    (A P : PartialDiffeomorph DoubleCylinderClosing.CollarModel I (SphereTwo × ℝ) M ∞)
    (η κ : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
    (hdegree : Manifold.sphereDiffeomorphDegree (κ.symm.trans η) = 1)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source)
    (hP : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (hzero : ∀ z : SphereTwo, A (z,0) = P (κ z,1))
    (hone : ∀ z : SphereTwo, A (z,1) = P (η z,0))
    (hmeet : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)))
    (hcover : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1) = univ) :
    Nonempty (M ≃ₘ⟮I,(𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) := by
  obtain ⟨J,hJtarget,hJ,hJi,_,_⟩ := exists_sphereMappingTorusIsotopy_of_degree_one _ hdegree
  obtain ⟨_,_,_,_,_,_,hD⟩ := exists_mappingTorus_diffeomorph_of_opposite_slabs J hJ hJi
    A P η κ hJtarget hA hP hzero hone hmeet hcover
  let _ := sphereMappingTorusChartedSpace J.flatten
  obtain ⟨D,_,_⟩ := hD
  exact ⟨D.trans (sphereMappingTorusDiffeomorphSphereTwoTimesCircle J.flatten)⟩

theorem nonempty_diffeomorph_sphereTwoTimesCircle_of_oriented_opposite_slabs
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (o : Manifold.SmoothOrientation (𝓡 3) M)
    (A P : PartialDiffeomorph DoubleCylinderClosing.CollarModel (𝓡 3) (SphereTwo × ℝ) M ∞)
    (η κ : SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo)
    (hA : univ ×ˢ Icc (0 : ℝ) 1 ⊆ A.source)
    (hP : univ ×ˢ Icc (0 : ℝ) 1 ⊆ P.source)
    (hzero : ∀ z : SphereTwo, A (z,0) = P (κ z,1))
    (hone : ∀ z : SphereTwo, A (z,1) = P (η z,0))
    (hmeet : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ P '' (univ ×ˢ Icc (0 : ℝ) 1) ⊆
      P '' (univ ×ˢ ({0} : Set ℝ)) ∪ P '' (univ ×ˢ ({1} : Set ℝ)))
    (hcover : A '' (univ ×ˢ Icc (0 : ℝ) 1) ∪ P '' (univ ×ˢ Icc (0 : ℝ) 1) = univ) :
    Nonempty (M ≃ₘ⟮𝓡 3,(𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) := by
  let R : (SphereTwo × ℝ) ≃ₘ⟮DoubleCylinderClosing.CollarModel,DoubleCylinderClosing.CollarModel⟯ (SphereTwo × ℝ) :=
    (η.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).trans
      (Diffeomorph.fiberwiseAffine (fun _ => (1:ℝ)) (fun _ => (-1:ℝ))
        contMDiff_const contMDiff_const (fun _ => by norm_num))
  have hR (q : SphereTwo × ℝ) : R q = (η.symm q.1,1-q.2) := by
    change (η.symm q.1,1 + -1*q.2) = _
    rw [neg_one_mul]
    rfl
  have hRb : R '' (univ ×ˢ Icc (0 : ℝ) 1) = univ ×ˢ Icc (0 : ℝ) 1 := by
    ext q
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [hR]
      exact ⟨mem_univ _,by constructor <;> linarith [hp.2.1,hp.2.2]⟩
    · intro hq
      refine ⟨(η q.1,1-q.2),⟨mem_univ _,by constructor <;> linarith [hq.2.1,hq.2.2]⟩,?_⟩
      rw [hR,η.symm_apply_apply,sub_sub_cancel]
  let a := R.toPartialDiffeomorph.trans A
  have ha : univ ×ˢ Icc (0 : ℝ) 1 ⊆ a.source := by
    intro q hq
    refine ⟨mem_univ _,hA ?_⟩
    change R q ∈ univ ×ˢ Icc (0 : ℝ) 1
    rw [← hRb]
    exact mem_image_of_mem R hq
  have hai : a '' (univ ×ˢ Icc (0 : ℝ) 1) = A '' (univ ×ˢ Icc (0 : ℝ) 1) := by
    calc
      _ = A '' (R '' (univ ×ˢ Icc (0 : ℝ) 1)) := by rw [image_image]; rfl
      _ = _ := by rw [hRb]
  have ha0 (z : SphereTwo) : a (z,0) = P (z,0) := by
    change A (R (z,0)) = _
    rw [hR,sub_zero,hone,η.apply_symm_apply]
  have ha1 (z : SphereTwo) : a (z,1) = P ((κ.symm.trans η).symm z,1) := by
    change A (R (z,1)) = _
    rw [hR,sub_self,hzero]
    rfl
  have hd := Manifold.sphereDiffeomorphDegree_eq_one_of_closed_cylinder_return a P o ha hP
    (by rw [hai]; exact hmeet) (κ.symm.trans η) ha0 ha1
  exact nonempty_diffeomorph_sphereTwoTimesCircle_of_opposite_slabs
    A P η κ hd hA hP hzero hone hmeet hcover

end DifferentialGeometry.Topology.ThreeManifold.SelfAttachment
