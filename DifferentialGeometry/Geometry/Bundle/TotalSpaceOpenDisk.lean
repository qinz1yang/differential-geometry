module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Dynamics.Flow
public import DifferentialGeometry.Geometry.Bundle.TotalSpaceSmul
public import DifferentialGeometry.Geometry.Comparison.Soul.NormalBundleCompactness

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Bundle.VectorBundle

section FiberScaling

variable {EB F : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V]

theorem contMDiffOn_totalSpace_smul_of_contMDiffOn {f : TotalSpace F V → ℝ}
    {s : Set (TotalSpace F V)} (hf : ContMDiffOn (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ f s) :
    ContMDiffOn (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F)) ∞
      (fun z : TotalSpace F V => (⟨z.proj, f z • z.snd⟩ : TotalSpace F V)) s :=
  (DifferentialGeometry.Geometry.Bundle.VectorBundle.contMDiff_totalSpace_smul (IB := IB) (F := F) (V := V)).comp_contMDiffOn
    (hf.prodMk contMDiffOn_id)

theorem exists_openDisk_partialDiffeomorph (Q : TotalSpace F V → ℝ)
    (hQ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞ Q) (hQ0 : ∀ z, 0 ≤ Q z)
    (hQsmul : ∀ (c : ℝ) (z : TotalSpace F V), Q ⟨z.proj, c • z.snd⟩ = c ^ 2 * Q z) :
    ∃ Ψ : PartialDiffeomorph (IB.prod 𝓘(ℝ, F)) (IB.prod 𝓘(ℝ, F))
        (TotalSpace F V) (TotalSpace F V) ∞,
      Ψ.source = {z | Q z < 1} ∧ Ψ.target = univ ∧
      (∀ z, Ψ z = ⟨z.proj, (Real.sqrt (1 - Q z))⁻¹ • z.snd⟩) ∧
      ∀ w, Ψ.symm w = ⟨w.proj, (Real.sqrt (1 + Q w))⁻¹ • w.snd⟩ := by
  classical
  let fwd : TotalSpace F V → TotalSpace F V := fun z => ⟨z.proj, (Real.sqrt (1 - Q z))⁻¹ • z.snd⟩
  let bwd : TotalSpace F V → TotalSpace F V := fun w => ⟨w.proj, (Real.sqrt (1 + Q w))⁻¹ • w.snd⟩
  have hsource : IsOpen {z : TotalSpace F V | Q z < 1} := isOpen_lt hQ.continuous continuous_const
  have hcoef₁ : ContMDiffOn (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun z => (Real.sqrt (1 - Q z))⁻¹) {z | Q z < 1} := by
    intro z hz
    have hpos : 0 < 1 - Q z := by simp only [mem_ofPred_eq] at hz; linarith
    have hsq : ContDiffAt ℝ ∞ (fun x : ℝ => (Real.sqrt x)⁻¹) (1 - Q z) :=
      (Real.contDiffAt_sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
    exact (hsq.contMDiffAt.comp z ((contMDiffAt_const.sub (hQ z)))).contMDiffWithinAt
  have hcoef₂ : ContMDiffOn (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
      (fun w => (Real.sqrt (1 + Q w))⁻¹) univ := by
    intro w _
    have hpos : 0 < 1 + Q w := by linarith [hQ0 w]
    have hsq : ContDiffAt ℝ ∞ (fun x : ℝ => (Real.sqrt x)⁻¹) (1 + Q w) :=
      (Real.contDiffAt_sqrt hpos.ne').inv (Real.sqrt_pos.mpr hpos).ne'
    exact (hsq.contMDiffAt.comp w ((contMDiffAt_const.add (hQ w)))).contMDiffWithinAt
  have hQfwd : ∀ z, Q z < 1 → Q (fwd z) = Q z / (1 - Q z) := by
    intro z hz
    have hpos : 0 < 1 - Q z := by linarith
    change Q ⟨z.proj, _⟩ = _
    rw [hQsmul, inv_pow, Real.sq_sqrt hpos.le]
    field_simp
  have hQbwd : ∀ w, Q (bwd w) = Q w / (1 + Q w) := by
    intro w
    have hpos : 0 < 1 + Q w := by linarith [hQ0 w]
    change Q ⟨w.proj, _⟩ = _
    rw [hQsmul, inv_pow, Real.sq_sqrt hpos.le]
    field_simp
  have hleft : ∀ z, Q z < 1 → bwd (fwd z) = z := by
    intro z hz
    have hpos : 0 < 1 - Q z := by linarith
    have hone : 1 + Q (fwd z) = (1 - Q z)⁻¹ := by
      rw [hQfwd z hz]
      field_simp
      ring
    change (⟨z.proj, (Real.sqrt (1 + Q (fwd z)))⁻¹ • (Real.sqrt (1 - Q z))⁻¹ • z.snd⟩ :
      TotalSpace F V) = z
    rw [hone, Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne',
      one_smul]
  have hright : ∀ w, fwd (bwd w) = w := by
    intro w
    have hpos : 0 < 1 + Q w := by linarith [hQ0 w]
    have hone : 1 - Q (bwd w) = (1 + Q w)⁻¹ := by
      rw [hQbwd w]
      field_simp
      ring
    change (⟨w.proj, (Real.sqrt (1 - Q (bwd w)))⁻¹ • (Real.sqrt (1 + Q w))⁻¹ • w.snd⟩ :
      TotalSpace F V) = w
    rw [hone, Real.sqrt_inv, inv_inv, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hpos).ne',
      one_smul]
  have hmaps : ∀ w, Q (bwd w) < 1 := by
    intro w
    have hpos : 0 < 1 + Q w := by linarith [hQ0 w]
    rw [hQbwd w, div_lt_one hpos]
    linarith
  refine ⟨{ toFun := fwd
            invFun := bwd
            source := {z | Q z < 1}
            target := univ
            map_source' := fun _ _ => mem_univ _
            map_target' := fun w _ => hmaps w
            left_inv' := fun z hz => hleft z hz
            right_inv' := fun w _ => hright w
            open_source := hsource
            open_target := isOpen_univ
            contMDiffOn_toFun := contMDiffOn_totalSpace_smul_of_contMDiffOn hcoef₁
            contMDiffOn_invFun := contMDiffOn_totalSpace_smul_of_contMDiffOn hcoef₂ },
    rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end FiberScaling
end DifferentialGeometry.Geometry.Bundle.VectorBundle
