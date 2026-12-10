module

public import Mathlib.Analysis.Calculus.MeanValue
public import DifferentialGeometry.Analysis.Calculus.Trace
public import DifferentialGeometry.Analysis.InnerProductSpace.Trace
public import DifferentialGeometry.Analysis.ODE.InvariantSet.Basic
public import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorSpectrum

public section

noncomputable section

namespace DifferentialGeometry.Analysis.ODE
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem two_thirds_trace_sq_le_trace_curvatureOperatorReactionEndomorphism3
    (hdim : Module.finrank ℝ V = 3) (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric) :
    (2 / 3 : ℝ) * (LinearMap.trace ℝ V A) ^ 2 ≤
      LinearMap.trace ℝ V (DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorReactionEndomorphism3 A) := by
  rw [DifferentialGeometry.Geometry.Curvature.DimensionThree.trace_curvatureOperatorReactionEndomorphism3 hdim]
  have h := hA.trace_sq_le_finrank_mul_trace_comp
  rw [hdim] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

end DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis.ODE
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem trace_normalized_curvature_reaction_lower_bound
    (hdim : Module.finrank ℝ V = 3) (A : V →L[ℝ] V) (hA : A.toLinearMap.IsSymmetric) :
    LinearMap.trace ℝ V A.toLinearMap + (2 / 3 : ℝ) * (LinearMap.trace ℝ V A.toLinearMap) ^ 2 ≤
      LinearMap.trace ℝ V
        (A + (DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorReactionEndomorphism3 A.toLinearMap).toContinuousLinearMap).toLinearMap := by
  change _ ≤ LinearMap.trace ℝ V (A.toLinearMap + DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorReactionEndomorphism3 A.toLinearMap)
  rw [map_add]
  exact add_le_add_right
    (two_thirds_trace_sq_le_trace_curvatureOperatorReactionEndomorphism3 hdim A.toLinearMap hA) _

theorem neg_three_le_trace_of_normalized_curvature_reaction_ode
    (hdim : Module.finrank ℝ V = 3) {A : ℝ → V →L[ℝ] V} {a b : ℝ}
    (hA : ContinuousOn A (Set.Icc a b))
    (hsymm : ∀ t ∈ Set.Icc a b, (A t).toLinearMap.IsSymmetric)
    (hode : ∀ t ∈ Set.Ico a b, HasDerivWithinAt A
      (A t + (DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorReactionEndomorphism3 (A t).toLinearMap).toContinuousLinearMap)
      (Set.Icc a b) t)
    (hinit : -3 ≤ LinearMap.trace ℝ V (A a).toLinearMap) :
    ∀ t ∈ Set.Icc a b, -3 ≤ LinearMap.trace ℝ V (A t).toLinearMap := by
  let F : ℝ → ℝ := fun t => -LinearMap.trace ℝ V (A t).toLinearMap
  let F' : ℝ → ℝ := fun t =>
    -LinearMap.trace ℝ V
      (A t + (DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorReactionEndomorphism3 (A t).toLinearMap).toContinuousLinearMap).toLinearMap
  have hcont : ContinuousOn F (Set.Icc a b) := by
    let tr : (V →L[ℝ] V) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ V).comp
        (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] V) ≃ₗ[ℝ] (V →L[ℝ] V)).symm.toLinearMap)
    exact (tr.continuous.comp_continuousOn hA).neg
  have hderiv t (ht : t ∈ Set.Ico a b) : HasDerivWithinAt F (F' t) (Set.Icc a b) t :=
    (DifferentialGeometry.Analysis.hasDerivWithinAt_linearMap_trace (K := ℝ) (W := V)
      (hode t ht)).neg
  have hbarrier := image_le_of_deriv_right_lt_deriv_boundary
    (f := F) (f' := F') (a := a) (b := b) (B := fun _ => (3 : ℝ)) (B' := fun _ => 0)
    hcont (fun t ht => (hderiv t ht).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Set.Icc_subset_Icc_left ht.1)))
    (by dsimp only [F]; linarith)
    (fun x => hasDerivAt_const x (3 : ℝ))
    (by
      intro t ht hcontact
      have ht_trace : LinearMap.trace ℝ V (A t).toLinearMap = -3 := by
        dsimp only [F] at hcontact
        linarith
      have hb := trace_normalized_curvature_reaction_lower_bound hdim (A t)
        (hsymm t ⟨ht.1, ht.2.le⟩)
      rw [ht_trace] at hb
      norm_num only [neg_add_rev, neg_mul, mul_neg, neg_neg, neg_sq, OfNat.ofNat_ne_zero,
        Nat.cast_ofNat] at hb
      dsimp only [F']
      linarith)
  intro t ht
  have := hbarrier ht
  dsimp only [F] at this
  linarith

theorem isForwardInvariantForODE_neg_three_le_trace_normalized_curvature_reaction
    (hdim : Module.finrank ℝ V = 3) :
    DifferentialGeometry.Analysis.ODE.IsForwardInvariantForODE
      (fun (_ : ℝ) (A : selfAdjoint (V →L[ℝ] V)) => A + DifferentialGeometry.Geometry.Curvature.DimensionThree.curvatureOperatorReactionSelfAdjoint3 A)
      {A | -3 ≤ LinearMap.trace ℝ V (A : V →L[ℝ] V).toLinearMap} := by
  intro a b _ A hA hinit
  let inc : selfAdjoint (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
    { toLinearMap :=
        { toFun := fun B => B.val
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      cont := continuous_subtype_val }
  have hcont : ContinuousOn (fun t => inc (A t)) (Set.Icc a b) :=
    inc.continuous.comp_continuousOn hA.continuousOn
  have hsymm t (_ : t ∈ Set.Icc a b) : (inc (A t)).toLinearMap.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (A t).property
  have hderiv t (ht : t ∈ Set.Ico a b) :=
    inc.hasFDerivAt.comp_hasDerivWithinAt t (hA t ⟨ht.1, ht.2.le⟩)
  exact neg_three_le_trace_of_normalized_curvature_reaction_ode (V := V) hdim hcont hsymm hderiv hinit

end DifferentialGeometry.Analysis.ODE
