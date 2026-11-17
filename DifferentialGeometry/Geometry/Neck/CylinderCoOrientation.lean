module

public import DifferentialGeometry.Geometry.Neck.CylinderReference

@[expose] public section

noncomputable section
open Set
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

section CylinderCoOrientation

def cylinderAxialReflection : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞ where
  toPartialEquiv :=
    { toFun := fun y : Cylinder => (y.1, -y.2)
      invFun := fun y : Cylinder => (y.1, -y.2)
      source := Set.univ
      target := Set.univ
      map_source' := fun _ _ => trivial
      map_target' := fun _ _ => trivial
      left_inv' := fun _ _ => by simp
      right_inv' := fun _ _ => by simp }
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contMDiff_fst.prodMk (contMDiff_snd.neg)).contMDiffOn
  contMDiffOn_invFun := (contMDiff_fst.prodMk (contMDiff_snd.neg)).contMDiffOn

@[simp]
theorem cylinderAxialReflection_apply (y : Cylinder) :
    cylinderAxialReflection y = (y.1, -y.2) := rfl

theorem cylinderAxialReflection_symm_apply (y : Cylinder) :
    cylinderAxialReflection.symm y = (y.1, -y.2) := rfl

theorem cylinderAxialReflection_axial_fderiv (z : Cylinder) :
    fderiv ℝ (fun a : ℝ => (cylinderAxialReflection (z.1, a)).2) z.2 1 = -1 := by
  have h : (fun a : ℝ => (cylinderAxialReflection (z.1, a)).2) = fun a : ℝ => -a := by
    funext a
    rw [cylinderAxialReflection_apply]
  rw [h]
  simp


def CylinderFiberPreserving (Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) : Prop :=
  ∀ y : Cylinder, ∀ a : ℝ, (Ψ (y.1, a)).1 = (Ψ y).1

def CylinderAxiallyIncreasing (Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) : Prop :=
  ∀ y ∈ Ψ.source, 0 < fderiv ℝ (fun a : ℝ => (Ψ (y.1, a)).2) y.2 1

def CylinderCoOriented (Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) : Prop :=
  CylinderFiberPreserving Ψ ∧ CylinderFiberPreserving Ψ.symm ∧ CylinderAxiallyIncreasing Ψ

theorem cylinderAxialReflection_fiberPreserving :
    CylinderFiberPreserving cylinderAxialReflection := by
  intro y a
  rfl

theorem cylinderAxialReflection_symm_fiberPreserving :
    CylinderFiberPreserving cylinderAxialReflection.symm := by
  intro y a
  rfl

theorem not_cylinderCoOriented_cylinderAxialReflection (z : Cylinder) :
    ¬ CylinderCoOriented cylinderAxialReflection := by
  intro h
  have hpos := h.2.2 z (by trivial)
  rw [cylinderAxialReflection_axial_fderiv z] at hpos
  norm_num at hpos


private theorem cylinder_axial_differentiableAt
    (Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞) {y : Cylinder} (hy : y ∈ Ψ.source) :
    DifferentiableAt ℝ (fun a : ℝ => (Ψ (y.1, a)).2) y.2 := by
  have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) CylinderModel ∞ (fun a : ℝ => (y.1, a)) y.2 :=
    (contMDiffAt_const (c := y.1)).prodMk contMDiffAt_id
  have hmap : ContMDiffAt CylinderModel CylinderModel ∞ (Ψ : Cylinder → Cylinder) y :=
    Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds hy)
  exact (((hmap.comp y.2 hcurve).snd).mdifferentiableAt (by simp)).differentiableAt

end CylinderCoOrientation

theorem CylinderCoOriented.axial_fderiv_symm_pos {Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞}
    (h : CylinderCoOriented Ψ) {z : Cylinder} (hz : z ∈ Ψ.target) :
    0 < fderiv ℝ (fun a : ℝ => (Ψ.symm (z.1, a)).2) z.2 1 := by
  have hmem : Ψ.symm z ∈ Ψ.source := Ψ.map_target' hz
  let η : ℝ → ℝ := fun a => (Ψ.symm (z.1, a)).2
  let G : ℝ → ℝ := fun b => (Ψ ((Ψ.symm z).1, b)).2
  have hG : 0 < fderiv ℝ G (η z.2) 1 :=
    h.2.2 (Ψ.symm z) hmem
  have hcont : ∀ᶠ a : ℝ in 𝓝 z.2, (z.1, a) ∈ Ψ.target := by
    have hpre : {a : ℝ | (z.1, a) ∈ Ψ.target} ∈ 𝓝 z.2 :=
      (Ψ.open_target.preimage (Continuous.prodMk_right z.1)).mem_nhds (by simpa using hz)
    exact Filter.eventually_of_mem hpre fun _ ha => ha
  have hev : (G ∘ η) =ᶠ[𝓝 z.2]
      fun a : ℝ => a := by
    refine Filter.eventually_of_mem hcont fun a ha => ?_
    change (Ψ ((Ψ.symm z).1, (Ψ.symm (z.1, a)).2)).2 = a
    have h1 : Ψ.symm (z.1, a) = ((Ψ.symm z).1, (Ψ.symm (z.1, a)).2) :=
      Prod.ext (h.2.1 z a) rfl
    rw [← h1]
    exact congrArg Prod.snd (Ψ.right_inv' ha)
  have hηdiff : DifferentiableAt ℝ η z.2 := cylinder_axial_differentiableAt Ψ.symm hz
  have hGdiff : DifferentiableAt ℝ G (η z.2) := cylinder_axial_differentiableAt Ψ hmem
  have hchain : fderiv ℝ (G ∘ η) z.2 =
      (fderiv ℝ G (η z.2)).comp (fderiv ℝ η z.2) := fderiv_comp z.2 hGdiff hηdiff
  have hmul (L : ℝ →L[ℝ] ℝ) (c : ℝ) : L c = c * L 1 := by
    have hc : c = c • (1 : ℝ) := by simp
    conv_lhs => rw [hc]
    rw [map_smul, smul_eq_mul]
  have hid : fderiv ℝ (G ∘ η) z.2 1 = 1 := by
    rw [hev.fderiv_eq]
    simp
  have hfinal : fderiv ℝ η z.2 1 * fderiv ℝ G (η z.2) 1 = 1 := by
    rw [hchain, ContinuousLinearMap.comp_apply, hmul] at hid
    exact hid
  exact pos_of_mul_pos_left (by rw [hfinal]; exact zero_lt_one) (le_of_lt hG)

section FiberPreserving

variable {Ψ Φ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞}

theorem CylinderFiberPreserving.eq_fst_of_fst_eq (h : CylinderFiberPreserving Ψ) {z z' : Cylinder}
    (hz : z.1 = z'.1) : (Ψ z).1 = (Ψ z').1 := by
  have hzz : z' = (z.1, z'.2) := by rw [hz]
  rw [hzz, ← h z z'.2]

protected theorem CylinderFiberPreserving.trans (hΦ : CylinderFiberPreserving Φ)
    (hΨ : CylinderFiberPreserving Ψ) : CylinderFiberPreserving (Φ.trans Ψ) := by
  intro y a
  have h1 : (Φ.trans Ψ) (y.1, a) = Ψ (Φ (y.1, a)) := rfl
  have h2 : (Φ.trans Ψ) y = Ψ (Φ y) := rfl
  rw [h1, h2]
  exact hΨ.eq_fst_of_fst_eq (hΦ y a)

end FiberPreserving

section AxialNonvanishing

theorem CylinderFiberPreserving.axial_fderiv_ne_zero
    {Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞}
    (h : CylinderFiberPreserving Ψ) {y : Cylinder} (hy : y ∈ Ψ.source) :
    fderiv ℝ (fun a : ℝ => (Ψ (y.1, a)).2) y.2 1 ≠ 0 := by
  have hmem : Ψ y ∈ Ψ.target := Ψ.map_source' hy
  have hψ : ContMDiffAt CylinderModel CylinderModel ∞ (Ψ : Cylinder → Cylinder) y :=
    Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds hy)
  have hψs : ContMDiffAt CylinderModel CylinderModel ∞ (Ψ.symm : Cylinder → Cylinder) (Ψ y) :=
    Ψ.symm.contMDiffOn_toFun.contMDiffAt (Ψ.open_target.mem_nhds hmem)
  have hv : DifferentiableAt ℝ (fun a : ℝ => (Ψ (y.1, a)).2) y.2 := by
    have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) CylinderModel ∞ (fun a : ℝ => (y.1, a)) y.2 :=
      (contMDiffAt_const (c := y.1)).prodMk contMDiffAt_id
    exact (((hψ.comp y.2 hcurve).snd).mdifferentiableAt (by simp)).differentiableAt
  have hβ : DifferentiableAt ℝ (fun t : ℝ => (Ψ.symm ((Ψ y).1, t)).2) (Ψ y).2 := by
    have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) CylinderModel ∞ (fun t : ℝ => ((Ψ y).1, t)) (Ψ y).2 :=
      (contMDiffAt_const (c := (Ψ y).1)).prodMk contMDiffAt_id
    exact (((hψs.comp (Ψ y).2 hcurve).snd).mdifferentiableAt (by simp)).differentiableAt
  have hcomp : ((fun t : ℝ => (Ψ.symm ((Ψ y).1, t)).2) ∘
      (fun a : ℝ => (Ψ (y.1, a)).2)) =ᶠ[𝓝 y.2] fun a : ℝ => a := by
    have hpre : {a : ℝ | (y.1, a) ∈ Ψ.source} ∈ 𝓝 y.2 :=
      (Ψ.open_source.preimage (Continuous.prodMk_right y.1)).mem_nhds (by simpa using hy)
    refine Filter.eventually_of_mem hpre fun a ha => ?_
    have h1 : Ψ (y.1, a) = ((Ψ y).1, (Ψ (y.1, a)).2) := Prod.ext (h y a) rfl
    have h2 : Ψ.symm (Ψ (y.1, a)) = (y.1, a) := Ψ.left_inv' ha
    rw [Function.comp_apply, h1.symm, h2]
  have hchain := fderiv_comp y.2 hβ hv
  have hkey : (fderiv ℝ ((fun t : ℝ => (Ψ.symm ((Ψ y).1, t)).2) ∘
      (fun a : ℝ => (Ψ (y.1, a)).2)) y.2) 1 = 1 := by
    rw [hcomp.fderiv_eq]
    simp
  rw [hchain, ContinuousLinearMap.comp_apply] at hkey
  intro hzero
  rw [hzero, map_zero] at hkey
  exact one_ne_zero hkey.symm

end AxialNonvanishing

section CoOrientedClosure

variable {Φ Ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞}

protected theorem CylinderCoOriented.symm (h : CylinderCoOriented Ψ) : CylinderCoOriented Ψ.symm := by
  refine ⟨h.2.1, ?_, ?_⟩
  · have hss : Ψ.symm.symm = Ψ := by
      refine (PartialDiffeomorph.mk.injEq Ψ.symm.symm.toPartialEquiv _ _ _ _
        Ψ.toPartialEquiv _ _ _ _).mpr ?_
      rw [PartialDiffeomorph.symm_toPartialEquiv, PartialDiffeomorph.symm_toPartialEquiv,
        PartialEquiv.symm_symm]
    rw [hss]
    exact h.1
  · intro z hz
    exact CylinderCoOriented.axial_fderiv_symm_pos h hz

protected theorem CylinderCoOriented.trans (hΦ : CylinderCoOriented Φ) (hΨ : CylinderCoOriented Ψ) :
    CylinderCoOriented (Φ.trans Ψ) := by
  refine ⟨hΦ.1.trans hΨ.1, ?_, ?_⟩
  · intro y a
    have hcoe : ((Φ.trans Ψ).symm : Cylinder → Cylinder) =
        (Φ.symm : Cylinder → Cylinder) ∘ (Ψ.symm : Cylinder → Cylinder) := by
      funext z
      have h1 : (Φ.trans Ψ).symm.toPartialEquiv =
          (Φ.toPartialEquiv.trans Ψ.toPartialEquiv).symm := by
        rw [PartialDiffeomorph.symm_toPartialEquiv, PartialDiffeomorph.trans_toPartialEquiv,
          OpenPartialHomeomorph.trans_toPartialEquiv]
        rfl
      rw [show ((Φ.trans Ψ).symm : Cylinder → Cylinder) z =
          (Φ.trans Ψ).symm.toPartialEquiv.toFun z from rfl, h1, PartialEquiv.coe_trans_symm,
        Function.comp_apply]
      rfl
    have h1 : (Ψ.symm (y.1, a)).1 = (Ψ.symm y).1 := hΨ.2.1 y a
    have h2 : (Φ.symm (Ψ.symm (y.1, a))).1 = (Φ.symm (Ψ.symm y)).1 :=
      hΦ.2.1.eq_fst_of_fst_eq h1
    rw [hcoe]
    exact h2
  · intro y hy
    have hsrc : (Φ.trans Ψ).source = Φ.source ∩ Φ ⁻¹' Ψ.source := by
      rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_source]
      rfl
    rw [hsrc] at hy
    obtain ⟨hyΦ, hyΨ⟩ := hy
    have hβ : DifferentiableAt ℝ (fun a : ℝ => (Φ (y.1, a)).2) y.2 := by
      have hΦdiff : ContMDiffAt CylinderModel CylinderModel ∞ (Φ : Cylinder → Cylinder) y :=
        Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hyΦ)
      have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) CylinderModel ∞ (fun a : ℝ => (y.1, a)) y.2 :=
        (contMDiffAt_const (c := y.1)).prodMk contMDiffAt_id
      exact (((hΦdiff.comp y.2 hcurve).snd).mdifferentiableAt (by simp)).differentiableAt
    have hγ : DifferentiableAt ℝ (fun t : ℝ => (Ψ ((Φ y).1, t)).2) ((Φ y).2) := by
      have hΨdiff : ContMDiffAt CylinderModel CylinderModel ∞ (Ψ : Cylinder → Cylinder) (Φ y) :=
        Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds hyΨ)
      have hcurve : ContMDiffAt 𝓘(ℝ, ℝ) CylinderModel ∞ (fun t : ℝ => ((Φ y).1, t)) ((Φ y).2) :=
        (contMDiffAt_const (c := (Φ y).1)).prodMk contMDiffAt_id
      exact (((hΨdiff.comp (Φ y).2 hcurve).snd).mdifferentiableAt (by simp)).differentiableAt
    have hcomp : (fun a : ℝ => (Ψ (Φ (y.1, a))).2) =ᶠ[𝓝 y.2]
        ((fun t : ℝ => (Ψ ((Φ y).1, t)).2) ∘ (fun a : ℝ => (Φ (y.1, a)).2)) := by
      filter_upwards with a
      simp only [Function.comp_apply]
      have h1 : Φ (y.1, a) = ((Φ y).1, (Φ (y.1, a)).2) := Prod.ext (hΦ.1 y a) rfl
      rw [h1]
    have hchain := fderiv_comp y.2 hγ hβ
    have hval : (fderiv ℝ (fun a : ℝ => (Ψ (Φ (y.1, a))).2) y.2) 1 =
        (fderiv ℝ (fun t : ℝ => (Ψ ((Φ y).1, t)).2) ((Φ y).2))
          ((fderiv ℝ (fun a : ℝ => (Φ (y.1, a)).2) y.2) 1) := by
      rw [hcomp.fderiv_eq, hchain, ContinuousLinearMap.comp_apply]
    have hβpos : 0 < (fderiv ℝ (fun a : ℝ => (Φ (y.1, a)).2) y.2) 1 := hΦ.2.2 y hyΦ
    have hγpos : 0 < (fderiv ℝ (fun t : ℝ => (Ψ ((Φ y).1, t)).2) ((Φ y).2)) 1 :=
      hΨ.2.2 (Φ y) hyΨ
    have hmul : (fderiv ℝ (fun t : ℝ => (Ψ ((Φ y).1, t)).2) ((Φ y).2))
        ((fderiv ℝ (fun a : ℝ => (Φ (y.1, a)).2) y.2) 1) =
        ((fderiv ℝ (fun a : ℝ => (Φ (y.1, a)).2) y.2) 1) *
          ((fderiv ℝ (fun t : ℝ => (Ψ ((Φ y).1, t)).2) ((Φ y).2)) 1) := by
      conv_lhs => rw [show (fderiv ℝ (fun a : ℝ => (Φ (y.1, a)).2) y.2) 1 =
        ((fderiv ℝ (fun a : ℝ => (Φ (y.1, a)).2) y.2) 1) • (1 : ℝ) by simp]
      rw [map_smul, smul_eq_mul]
    have hgoal : (fderiv ℝ (fun a : ℝ => (Ψ (Φ (y.1, a))).2) y.2) 1 =
        ((fderiv ℝ (fun a : ℝ => (Φ (y.1, a)).2) y.2) 1) *
          ((fderiv ℝ (fun t : ℝ => (Ψ ((Φ y).1, t)).2) ((Φ y).2)) 1) := by
      rw [hval, hmul]
    change 0 < (fderiv ℝ (fun a : ℝ => (Ψ (Φ (y.1, a))).2) y.2) 1
    rw [hgoal]
    exact mul_pos hβpos hγpos

end CoOrientedClosure

section TransitionReduction

open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ThreeSpace N]

theorem PartialDiffeomorph.mem_target_of_mem_trans_target
    (Φ : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder N ∞)
    (ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞)
    {z : Cylinder} (hz : z ∈ Φ.source)
    (hzt : Φ z ∈ (ψ.trans Φ).target) : z ∈ ψ.target := by
  have htgt : (ψ.trans Φ).target = Φ.target ∩ Φ.symm ⁻¹' ψ.target := by
    rw [PartialDiffeomorph.trans_toPartialEquiv, OpenPartialHomeomorph.trans_toPartialEquiv,
      PartialEquiv.trans_target]
    rfl
  rw [htgt] at hzt
  have h2 : Φ.symm (Φ z) ∈ ψ.target := hzt.2
  have h3 : Φ.symm (Φ z) = z := PartialEquiv.left_inv' _ hz
  rwa [h3] at h2

theorem partialDiffeomorph_trans_symm_axial_fderiv
    {Φ Ψ : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder N ∞}
    {ψ : PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞}
    (h : Ψ = ψ.trans Φ) {z : Cylinder} (hz : z ∈ Φ.source) :
    fderiv ℝ (fun a : ℝ => (Ψ.symm (Φ (z.1, a))).2) z.2 1 =
      fderiv ℝ (fun a : ℝ => (ψ.symm (z.1, a)).2) z.2 1 := by
  have hev : (fun a : ℝ => (Ψ.symm (Φ (z.1, a))).2) =ᶠ[𝓝 z.2]
      fun a : ℝ => (ψ.symm (z.1, a)).2 := by
    refine Filter.eventually_of_mem (U := {a : ℝ | (z.1, a) ∈ Φ.source}) ?_ ?_
    · refine (Φ.open_source.preimage ?_).mem_nhds ?_
      · exact Continuous.prodMk_right z.1
      · simpa using hz
    · intro a ha
      rw [h]
      have htrans : (ψ.trans Φ).symm (Φ (z.1, a)) = ψ.symm (z.1, a) := by
        simp only [PartialDiffeomorph.symm_toPartialEquiv, PartialDiffeomorph.trans_toPartialEquiv,
          OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.coe_trans_symm,
          Function.comp_apply]
        change (ψ.toPartialEquiv.symm : Cylinder → Cylinder)
            ((Φ.toPartialEquiv.symm : N → Cylinder) (Φ.toPartialEquiv (z.1, a))) =
          (ψ.toPartialEquiv.symm : Cylinder → Cylinder) (z.1, a)
        have h2 : (Φ.toPartialEquiv.symm : N → Cylinder) (Φ.toPartialEquiv (z.1, a)) = (z.1, a) :=
          PartialEquiv.left_inv' Φ.toPartialEquiv ha
        rw [h2]
      exact congrArg Prod.snd htrans
  rw [hev.fderiv_eq]

end TransitionReduction

end DifferentialGeometry.Geometry.Neck
