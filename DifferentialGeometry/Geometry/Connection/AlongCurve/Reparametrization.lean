module

public import DifferentialGeometry.Geometry.Connection.AlongCurve

@[expose] public section

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

theorem derivAlongWithin_comp (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {Z : ∀ t, V (γ t)} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t))
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (Set.univ : Set ℝ) (φ t))
    (hφ : DifferentiableAt ℝ φ t) :
    cov.derivAlongWithin (fun s => γ (φ s)) (fun s => Z (φ s))
        (Set.univ : Set ℝ) t =
      deriv φ t • cov.derivAlongWithin γ Z (Set.univ : Set ℝ) (φ t) := by
  classical
  let e := trivializationAt F V (γ (φ t))
  have he : γ (φ t) ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt F V (γ (φ t))
  let z : ℝ → F := fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)
  have hZcomp : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ (φ s), Z (φ s)⟩ : TotalSpace F V)) (Set.univ : Set ℝ) t :=
    hZ.comp t hφ.differentiableWithinAt.mdifferentiableWithinAt (by simp)
  have hzmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
      (fun s => (e (⟨γ s, Z s⟩ : TotalSpace F V)).2) (Set.univ : Set ℝ) (φ t) :=
    ((e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ).2
  have hz : DifferentiableWithinAt ℝ z (Set.univ : Set ℝ) (φ t) := by
    apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    refine hzmd.congr_of_eventuallyEq ?_ ?_
    · have hpre : γ ⁻¹' e.baseSet ∈ 𝓝[Set.univ] (φ t) :=
        mem_nhdsWithin_of_mem_nhds
          (hγ.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds he))
      filter_upwards [hpre] with s hs
      exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z s)
    · exact e.continuousLinearMapAt_apply_of_mem ℝ he (Z (φ t))
  rw [cov.derivAlongWithin_eq (γ := fun s => γ (φ s)) e he hZcomp,
    cov.derivAlongWithin_eq (γ := γ) e he hZ]
  have hz_comp : (fun s => z (φ s)) =
      fun s => e.continuousLinearMapAt ℝ (γ (φ s)) (Z (φ s)) := rfl
  rw [hz_comp]
  have hder : derivWithin (fun s => z (φ s)) (Set.univ : Set ℝ) t =
      deriv φ t • derivWithin z (Set.univ : Set ℝ) (φ t) := by
    have hz' : HasDerivWithinAt z (derivWithin z (Set.univ : Set ℝ) (φ t))
        (Set.univ : Set ℝ) (φ t) := hz.hasDerivWithinAt
    have hφd : DifferentiableWithinAt ℝ φ (Set.univ : Set ℝ) t :=
      hφ.differentiableWithinAt
    have hφ' : HasDerivWithinAt φ (derivWithin φ (Set.univ : Set ℝ) t)
        (Set.univ : Set ℝ) t := hφd.hasDerivWithinAt
    have h := hz'.scomp (x := t) (s := Set.univ) hφ' (by simp)
    have h' : HasDerivWithinAt (fun s => z (φ s))
        (deriv φ t • derivWithin z (Set.univ : Set ℝ) (φ t)) (Set.univ : Set ℝ) t := by
      simpa only [Function.comp_def, derivWithin_univ] using h
    exact h'.derivWithin (uniqueDiffWithinAt_univ)
  have hmf :
      mfderivWithin 𝓘(ℝ, ℝ) I (fun s => γ (φ s)) (Set.univ : Set ℝ) t
          ((NormedSpace.fromTangentSpace t).symm 1) =
        deriv φ t • mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) (φ t)
          ((NormedSpace.fromTangentSpace (φ t)).symm 1) := by
    change mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ φ) (Set.univ : Set ℝ) t
        ((NormedSpace.fromTangentSpace t).symm 1) =
      deriv φ t • mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) (φ t)
        ((NormedSpace.fromTangentSpace (φ t)).symm 1)
    have hφ' : DifferentiableWithinAt ℝ φ (Set.univ : Set ℝ) t :=
      hφ.differentiableWithinAt
    have hcomp := mfderivWithin_comp (x := t) hγ
      hφ'.mdifferentiableWithinAt (by simp)
      (uniqueMDiffWithinAt_univ (I := 𝓘(ℝ, ℝ)))
    rw [hcomp, ContinuousLinearMap.comp_apply]
    have hφ1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Set.univ : Set ℝ) t
          ((NormedSpace.fromTangentSpace t).symm 1) =
        deriv φ t • ((NormedSpace.fromTangentSpace (φ t)).symm 1) := by
      rw [mfderivWithin_eq_fderivWithin]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      simp only [ContinuousLinearEquiv.apply_symm_apply, fderivWithin_derivWithin,
        derivWithin_univ]
      simpa using
        (map_smul (NormedSpace.fromTangentSpace (φ t)).symm (deriv φ t) (1 : ℝ))
    rw [hφ1, map_smul]
  rw [hder, hmf]
  simp only [map_smul, smul_apply]
  rw [← smul_add]
  simp only [map_smul]
  simp only [z]

end DifferentialGeometry.Geometry.Connection
