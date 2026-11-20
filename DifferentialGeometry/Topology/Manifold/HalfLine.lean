module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.Interval.Tangent

@[expose] public section

noncomputable section
open Set Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Manifold

def halfSpaceOneHomeomorph : EuclideanHalfSpace 1 ≃ₜ Ici (0 : ℝ) := by
  let T : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  refine
    { toFun := fun t ↦ ⟨t.1 0, t.2⟩
      invFun := fun t ↦ ⟨T.symm t.1, ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change 0 ≤ t.1
    exact t.2
  · intro t
    apply Subtype.ext
    exact T.symm_apply_apply t.1
  · intro t
    apply Subtype.ext
    exact T.apply_symm_apply t.1
  · exact ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).subtype_mk _
  · exact (T.symm.continuous.comp continuous_subtype_val).subtype_mk _

def halfSpaceOneLift (t : ℝ) : EuclideanHalfSpace 1 :=
  (𝓡∂ 1).symm ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm t)

theorem halfSpaceOneLift_eq (t : ℝ) :
    halfSpaceOneLift t = halfSpaceOneHomeomorph.symm ⟨max 0 t, le_max_left 0 t⟩ := by
  apply Subtype.ext
  apply (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).injective
  change max t 0 = max 0 t
  exact max_comm _ _

theorem halfSpaceOneLift_val_zero_self (y : EuclideanHalfSpace 1) :
    halfSpaceOneLift (y.1 0) = y := by
  rw [halfSpaceOneLift_eq]
  have heq : (⟨max 0 (y.1 0), le_max_left 0 (y.1 0)⟩ : Ici (0 : ℝ)) =
      halfSpaceOneHomeomorph y := Subtype.ext (max_eq_right y.2)
  rw [heq]
  exact halfSpaceOneHomeomorph.symm_apply_apply y

theorem halfSpaceOneLift_coord_pos {t : ℝ} (ht : 0 < t) : 0 < (halfSpaceOneLift t).1 0 := by
  change 0 < max t 0
  exact lt_max_of_lt_left ht

theorem le_zero_of_halfSpaceOneLift_eq_zero {s : ℝ}
    (hs : halfSpaceOneLift s = halfSpaceOneLift 0) : s ≤ 0 := by
  have hcoord := congrArg (fun h : EuclideanHalfSpace 1 => h.1 0) hs
  change max s 0 = max 0 0 at hcoord
  rw [max_self] at hcoord
  exact (le_max_left s 0).trans hcoord.le

theorem halfSpaceOneLift_injOn_Ici : InjOn halfSpaceOneLift (Ici (0 : ℝ)) := by
  intro s hs t ht h
  have h' := congrArg (fun q : EuclideanHalfSpace 1 => q.val 0) h
  change max s 0 = max t 0 at h'
  rwa [max_eq_left hs, max_eq_left ht] at h'

theorem isOpen_prod_halfSpaceOne_lt_one {X : Type*} [TopologicalSpace X] :
    IsOpen {p : X × EuclideanHalfSpace 1 | p.2.1 0 < 1} :=
  isOpen_lt (((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val).comp
    continuous_snd) continuous_const

theorem min_halfSpaceOne_coord_mem_Icc (h : EuclideanHalfSpace 1) :
    0 ≤ min (h.val 0) 1 ∧ min (h.val 0) 1 ≤ 1 :=
  ⟨le_min h.2 zero_le_one, min_le_right _ _⟩

theorem contMDiffOn_halfSpaceOneLift :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ halfSpaceOneLift (Ici 0) := by
  let T := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  apply (𝓡∂ 1).contMDiffOn_symm.comp T.symm.contDiff.contMDiff.contMDiffOn
  intro t ht
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact ht

theorem contMDiff_halfSpaceOneCoordinate :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (fun t : EuclideanHalfSpace 1 ↦ t.1 0) :=
  (EuclideanSpace.proj 0).contDiff.contMDiff.comp (𝓡∂ 1).contMDiff

def halfSpaceOneInteriorDiffeomorph : PartialDiffeomorph 𝓘(ℝ) (𝓡∂ 1)
    ℝ (EuclideanHalfSpace 1) ∞ := by
  have htime (t : ℝ) : (halfSpaceOneLift t).1 0 = max t 0 := rfl
  refine
    { toFun := halfSpaceOneLift
      invFun := fun t ↦ t.1 0
      source := Ioi 0
      target := {t : EuclideanHalfSpace 1 | 0 < t.1 0}
      map_source' := ?_
      map_target' := fun _ ht ↦ ht
      left_inv' := ?_
      right_inv' := ?_
      open_source := isOpen_Ioi
      open_target := isOpen_lt continuous_const
        ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)
      contMDiffOn_toFun := contMDiffOn_halfSpaceOneLift.mono Ioi_subset_Ici_self
      contMDiffOn_invFun := contMDiff_halfSpaceOneCoordinate.contMDiffOn }
  · intro t ht
    change 0 < (halfSpaceOneLift t).1 0
    rw [htime, max_eq_left ht.le]
    exact ht
  · intro t ht
    change (halfSpaceOneLift t).1 0 = t
    rw [htime, max_eq_left ht.le]
  · intro t _
    rw [halfSpaceOneLift_eq]
    have heq : (⟨max 0 (t.1 0), le_max_left 0 (t.1 0)⟩ : Ici (0 : ℝ)) =
        halfSpaceOneHomeomorph t := Subtype.ext (max_eq_right t.2)
    rw [heq]
    exact halfSpaceOneHomeomorph.symm_apply_apply t

set_option backward.isDefEq.respectTransparency false in
theorem hasMFDerivAt_halfSpaceOneCoordinate (x : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun t : EuclideanHalfSpace 1 ↦ t.1 0) x
      (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toContinuousLinearMap := by
  let T := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have hh := T.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.comp x (𝓡∂ 1).hasMFDerivAt
  convert hh using 1
  · funext t
    rfl
  · exact (ContinuousLinearMap.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
theorem injective_mfderiv_scaledHalfSpaceOneProductCoordinate
    {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
    (I : ModelWithCorners ℝ E H) {σ : ℝ} (hσ : σ ≠ 0) (x : B × EuclideanHalfSpace 1) :
    Function.Injective (mfderiv (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ))
      (fun z : B × EuclideanHalfSpace 1 ↦ (z.1, σ * z.2.1 0)) x) := by
  let T := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have ht : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ) (fun t : EuclideanHalfSpace 1 ↦ σ * t.1 0) x.2
      (σ • T.toContinuousLinearMap) := (hasMFDerivAt_halfSpaceOneCoordinate x.2).const_smul σ
  change Function.Injective (mfderiv (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ))
    (Prod.map id (fun t : EuclideanHalfSpace 1 ↦ σ * t.1 0)) x)
  rw [mfderiv_prodMap mdifferentiableAt_id ht.mdifferentiableAt, mfderiv_id, ht.mfderiv]
  intro v w hvw
  apply Prod.ext
  · exact congrArg (fun p : TangentSpace I x.1 × ℝ ↦ p.1) hvw
  · apply T.injective
    have hs := congrArg (fun p : TangentSpace I x.1 × ℝ ↦ p.2) hvw
    change σ * T v.2 = σ * T w.2 at hs
    exact mul_left_cancel₀ hσ hs

theorem continuous_halfSpaceOneLift : Continuous fun s : ℝ => halfSpaceOneLift s := by
  rw [show (fun s : ℝ => halfSpaceOneLift s) =
    fun s => (halfSpaceOneHomeomorph.symm ⟨max 0 s, le_max_left 0 s⟩) from
    funext halfSpaceOneLift_eq]
  exact halfSpaceOneHomeomorph.symm.continuous.comp
    ((continuous_const.max continuous_id).subtype_mk _)

theorem hasMFDerivAt_halfSpaceOneLift {t : ℝ} (ht : 0 < t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfSpaceOneLift t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  let T := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) halfSpaceOneLift t :=
    (contMDiffOn_halfSpaceOneLift.contMDiffAt (Ici_mem_nhds ht)).mdifferentiableAt (by simp)
  have hcomp := (hasMFDerivAt_halfSpaceOneCoordinate (halfSpaceOneLift t)).comp t hd.hasMFDerivAt
  have hid : (fun t' : ℝ => (halfSpaceOneLift t').1 0) =ᶠ[𝓝 t] id := by
    filter_upwards [Ioi_mem_nhds ht] with t' ht'
    change max t' 0 = t'
    exact max_eq_left ht'.le
  have h1 : T.toContinuousLinearMap.comp (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) halfSpaceOneLift t) =
      ContinuousLinearMap.id ℝ ℝ := by
    have h2 := (hcomp.congr_of_eventuallyEq hid.symm).mfderiv
    rw [mfderiv_id] at h2
    exact h2.symm
  have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) halfSpaceOneLift t = T.symm.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h4 : T (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 1) halfSpaceOneLift t v) = v :=
      congrArg (fun L => L v) h1
    change _ = T.symm v
    conv_rhs => rw [← h4]
    exact (T.symm_apply_apply _).symm
  have h5 : T.symm.toContinuousLinearMap =
      (1 : ℝ →L[ℝ] ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    refine ContinuousLinearMap.ext_ring ?_
    change T.symm 1 = (1 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    rw [one_smul]
    ext i
    fin_cases i
    simp [T]
  exact hd.hasMFDerivAt.congr_mfderiv (h3.trans h5)

theorem contMDiff_halfSpace_constSection (v : EuclideanSpace ℝ (Fin 1)) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1).tangent ∞
      (fun h : EuclideanHalfSpace 1 =>
        (⟨h, v⟩ : TangentBundle (𝓡∂ 1) (EuclideanHalfSpace 1))) := by
  intro h
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨contMDiffAt_id, ?_⟩
  convert contMDiffAt_const (c := v) using 1
  ext h'
  simp

section

variable {ℓ : ℝ} [Fact (0 < ℓ)]

theorem injective_mfderiv_subtypeVal_Icc (z : Icc (0 : ℝ) ℓ) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) ℓ → ℝ) z) := by
  intro v w h
  apply (DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc z).injective
  rw [DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc_apply,
    DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc_apply, h]

theorem contMDiff_liftIcc :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (fun s : Icc (0 : ℝ) ℓ => halfSpaceOneLift s.1) :=
  contMDiffOn_halfSpaceOneLift.comp_contMDiff contMDiff_subtypeVal_Icc fun s => s.2.1

theorem injective_mfderiv_liftIcc (z : Icc (0 : ℝ) ℓ) :
    Function.Injective
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) (fun s : Icc (0 : ℝ) ℓ => halfSpaceOneLift s.1) z) := by
  have hc := mfderiv_comp z
    (contMDiff_halfSpaceOneCoordinate.mdifferentiableAt (by simp))
    ((contMDiff_liftIcc (ℓ := ℓ)).mdifferentiableAt (x := z) (by simp))
  have heq : (fun t : EuclideanHalfSpace 1 => t.1 0) ∘
      (fun s : Icc (0 : ℝ) ℓ => halfSpaceOneLift s.1) = Subtype.val := by
    funext s
    change max s.1 0 = s.1
    exact max_eq_left s.2.1
  rw [heq] at hc
  intro v w h
  apply injective_mfderiv_subtypeVal_Icc z
  rw [hc]
  exact congrArg (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : EuclideanHalfSpace 1 => t.1 0)
    (halfSpaceOneLift z.1)) h

end

end DifferentialGeometry.Topology.Manifold
