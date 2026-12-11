module

public import DifferentialGeometry.Geometry.Metric.Quotient
public import DifferentialGeometry.Topology.Manifold.OpenSubtype
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E H X M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [TopologicalSpace M] [ChartedSpace H M] [hM : IsManifold I ∞ M] [hT2M : T2Space M]

omit hM hT2M in
theorem metricFiberCompatible_of_foldPairs
    (g : SmoothRiemannianMetric I X)
    (N : TopologicalSpace.Opens X) (F : N → M) (hF : IsLocalDiffeomorph I I ∞ F)
    (hpair : ∀ y y' : N, F y = F y' → ∃ γ : X ≃ₘ⟮I, I⟯ X,
      DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g γ = g ∧ γ (y : X) = (y' : X) ∧
        ∃ U : TopologicalSpace.Opens X, (y : X) ∈ U ∧
          ∃ hUN : (U : Set X) ⊆ N, ∃ hmaps : Set.MapsTo γ (U : Set X) N,
            ∀ z : U, F ⟨γ (z : X), hmaps z.property⟩ =
              F ⟨(z : X), hUN z.property⟩) :
    metricFiberCompatible (g.restrictOpen N) F hF := by
  intro y y' hyy
  obtain ⟨γ, hmetric, hγ, U, hyU, hUN, hmaps, hdeck⟩ := hpair y y' hyy
  let u : U := ⟨(y : X), hyU⟩
  let Ψ : U → N := fun z => ⟨γ (z : X), hmaps z.property⟩
  let ι : U → N := TopologicalSpace.Opens.inclusion hUN
  have hΨ : ContMDiff I I ∞ Ψ := by
    apply (ContMDiff.subtypeVal_comp_iff N Ψ).1
    exact γ.contMDiff.comp (contMDiff_subtype_val (U := U))
  have hΨu : Ψ u = y' := Subtype.ext hγ
  have hιu : ι u = y := rfl
  have hΨder (v : TangentSpace I y) :
      mfderiv I I Ψ u v = mfderiv I I γ (y : X) v := by
    have hval := mfderiv_comp_apply u
      ((contMDiff_subtype_val (I := I) (n := ∞) (U := N)).mdifferentiableAt (by decide))
      (hΨ.mdifferentiableAt (by decide)) v
    have hamb := mfderiv_comp_apply u
      (γ.contMDiff.mdifferentiableAt (by decide))
      ((contMDiff_subtype_val (I := I) (n := ∞) (U := U)).mdifferentiableAt (by decide)) v
    erw [mfderiv_subtype_val_apply] at hval hamb
    exact hval.symm.trans hamb
  have hchain (v : TangentSpace I y) :
      mfderiv I I F y' (mfderiv I I γ (y : X) v) = mfderiv I I F y v := by
    have heq : F ∘ Ψ = F ∘ ι := funext hdeck
    have hleft := mfderiv_comp_apply u
      (hF.contMDiff.mdifferentiableAt (by decide))
      (hΨ.mdifferentiableAt (by decide)) v
    have hright := mfderiv_comp_apply u
      (hF.contMDiff.mdifferentiableAt (by decide))
      ((contMDiff_inclusion (I := I) (n := ∞) hUN).mdifferentiableAt (by decide)) v
    rw [heq] at hleft
    rw [hΨder, hΨu] at hleft
    erw [mfderiv_opens_incl] at hright
    change mfderiv I I (F ∘ ι) u v = mfderiv I I F y v at hright
    exact hleft.symm.trans hright
  let A := hF.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y
  let B := hF.mfderivToContinuousLinearEquiv (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) y'
  have hinv (v : E) : B.symm v = mfderiv I I γ (y : X) (A.symm v) := by
    apply B.injective
    erw [B.apply_symm_apply]
    change v = mfderiv I I F y' (mfderiv I I γ (y : X) (A.symm v))
    rw [hchain]
    exact (A.apply_symm_apply v).symm
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [cast_localPushInner_apply, localPushInner_apply]
  have hcast (a b : M) (hab : a = b) (D : E ≃L[ℝ] TangentSpace I a) :
      (hab ▸ D : E ≃L[ℝ] TangentSpace I b) = D := by
    cases hab
    rfl
  erw [hcast]
  change (g.restrictOpen N).inner y (A.symm v) (A.symm w) =
    (g.restrictOpen N).inner y' (B.symm v) (B.symm w)
  rw [SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner]
  erw [hinv, hinv]
  have hiso := DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner g γ (y : X) (A.symm v) (A.symm w)
  rw [hmetric, hγ] at hiso
  exact hiso

end DifferentialGeometry.Geometry
