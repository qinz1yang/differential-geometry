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

theorem derivAlongWithin_smulFun (cov : CovariantDerivative I F V)
    {γ : ℝ → M} {Z : ∀ t, V (γ t)} {f : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t)
    (hZ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (Set.univ : Set ℝ) t) :
    cov.derivAlongWithin γ (fun s => f s • Z s) (Set.univ : Set ℝ) t =
      deriv f t • Z t + f t • cov.derivAlongWithin γ Z (Set.univ : Set ℝ) t := by
  classical
  let e := trivializationAt F V (γ t)
  have he : γ t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt F V (γ t)
  let z : ℝ → F := fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)
  have hproj : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) t :=
    ((e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ).1
  have hcoord_eq (s : ℝ) (hs : γ s ∈ e.baseSet) :
      (e (⟨γ s, f s • Z s⟩ : TotalSpace F V)).2 =
        f s • (e (⟨γ s, Z s⟩ : TotalSpace F V)).2 := by
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hs,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hs, map_smul]
  have hzmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
      (fun s => (e (⟨γ s, Z s⟩ : TotalSpace F V)).2) (Set.univ : Set ℝ) t :=
    ((e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mp hZ).2
  have hZsmul : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, F))
      (fun s => (⟨γ s, f s • Z s⟩ : TotalSpace F V)) (Set.univ : Set ℝ) t := by
    refine (e.mdifferentiableWithinAt_totalSpace_iff I
      (fun s => (⟨γ s, f s • Z s⟩ : TotalSpace F V)) (e.mem_source.mpr he)).mpr
      ⟨hproj, ?_⟩
    have hcoord : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F)
        (fun s => f s • (e (⟨γ s, Z s⟩ : TotalSpace F V)).2) (Set.univ : Set ℝ) t :=
      (hf.differentiableWithinAt.mdifferentiableWithinAt).smul hzmd
    refine hcoord.congr_of_eventuallyEq ?_ ?_
    · have hpre : γ ⁻¹' e.baseSet ∈ 𝓝[Set.univ] t :=
        hproj.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds he)
      filter_upwards [hpre] with s hs
      exact hcoord_eq s hs
    · exact hcoord_eq t he
  have hz : DifferentiableWithinAt ℝ z (Set.univ : Set ℝ) t := by
    apply mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    refine hzmd.congr_of_eventuallyEq ?_ ?_
    · have hpre : γ ⁻¹' e.baseSet ∈ 𝓝[Set.univ] t :=
        hproj.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds he)
      filter_upwards [hpre] with s hs
      exact e.continuousLinearMapAt_apply_of_mem ℝ hs (Z s)
    · exact e.continuousLinearMapAt_apply_of_mem ℝ he (Z t)
  rw [cov.derivAlongWithin_eq e he hZsmul,
    cov.derivAlongWithin_eq e he hZ]
  have hsm : e.continuousLinearMapAt ℝ (γ t) (f t • Z t) = f t • z t := by
    rw [map_smul]
  rw [hsm]
  have hZt : e.symmL ℝ (γ t) (z t) = Z t := e.symmL_continuousLinearMapAt he (Z t)
  rw [← hZt]
  have hderiv_fun :
      (fun s => e.continuousLinearMapAt ℝ (γ s) (f s • Z s)) = fun s => f s • z s := by
    funext s
    rw [map_smul]
  rw [hderiv_fun, e.continuousLinearMapAt_symmL he]
  have hz_inner :
      derivWithin (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s))
          (Set.univ : Set ℝ) t +
        (cov.connectionForm e (γ t))
          (mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) t
            ((NormedSpace.fromTangentSpace t).symm 1))
          (e.continuousLinearMapAt ℝ (γ t) (Z t)) =
      derivWithin z (Set.univ : Set ℝ) t +
        (cov.connectionForm e (γ t))
          (mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) t
            ((NormedSpace.fromTangentSpace t).symm 1)) (z t) := rfl
  rw [hz_inner]
  have hder : derivWithin (fun s => f s • z s) (Set.univ : Set ℝ) t =
      f t • derivWithin z (Set.univ : Set ℝ) t + deriv f t • z t := by
    simpa only [derivWithin_univ] using
      derivWithin_fun_smul hf.differentiableWithinAt hz
  have hconn :
      (cov.connectionForm e (γ t))
          (mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) t
            ((NormedSpace.fromTangentSpace t).symm 1)) (f t • z t) =
        f t • (cov.connectionForm e (γ t))
          (mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) t
            ((NormedSpace.fromTangentSpace t).symm 1)) (z t) := by
    rw [map_smul]
  rw [hder, hconn]
  rw [show f t • derivWithin z (Set.univ : Set ℝ) t + deriv f t • z t +
        f t • (cov.connectionForm e (γ t))
          (mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) t
            ((NormedSpace.fromTangentSpace t).symm 1)) (z t) =
      deriv f t • z t +
        f t • (derivWithin z (Set.univ : Set ℝ) t +
          (cov.connectionForm e (γ t))
            (mfderivWithin 𝓘(ℝ, ℝ) I γ (Set.univ : Set ℝ) t
              ((NormedSpace.fromTangentSpace t).symm 1)) (z t)) by
    rw [smul_add]
    abel]
  simp only [map_add, map_smul]

end DifferentialGeometry.Geometry.Connection
