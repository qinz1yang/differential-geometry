import Mathlib.LinearAlgebra.Eigenspace.Basic
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Analysis.Spectral.FiniteDimensional.EigenpairTransport

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
private theorem restrict_inner (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpen U).inner x v w = g.inner (x : M)
      (mfderiv I I (Subtype.val : U → M) x v) (mfderiv I I (Subtype.val : U → M) x w) := by
  rw [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]

theorem least_ricci_eigenpair_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (x : U) (μ : ℝ) (w : TangentSpace I x)
    (hunit : (g.restrictOpen U).inner x w w = 1)
    (heigen : ricciSharp (g.restrictOpen U) x w = μ • w)
    (hmin : ∀ z, (g.restrictOpen U).inner x z z = 1 →
      μ ≤ ricciTensor (g.restrictOpen U) x z z)
    (hsimple : Module.End.eigenspace
      (ricciSharp (g.restrictOpen U) x).toLinearMap μ =
        Submodule.span ℝ {w}) :
    let u := mfderiv I I (Subtype.val : U → M) x w
    g.inner (x : M) u u = 1 ∧ ricciSharp g (x : M) u = μ • u ∧
      (∀ z, g.inner (x : M) z z = 1 → μ ≤ ricciTensor g (x : M) z z) ∧
      Module.End.eigenspace (ricciSharp g (x : M)).toLinearMap μ = Submodule.span ℝ {u} := by
  let e0 : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (x : M) :=
    (ContinuousLinearEquiv.refl ℝ E).toLinearEquiv
  have he0 (z : TangentSpace I x) :
      e0 z = mfderiv I I (Subtype.val : U → M) x z := by
    rw [mfderiv_subtype_val]
    rfl
  let e : TangentSpace I (x : M) ≃ₗ[ℝ] TangentSpace I x := e0.symm
  have he : ∀ v w : TangentSpace I (x : M),
      ((g.restrictOpen U).inner x).toBilinForm (e v) (e w) =
        (g.inner (x : M)).toBilinForm v w := by
    intro v w
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [restrict_inner, ← he0 (e v), ← he0 (e w)]
    rw [e0.apply_symm_apply, e0.apply_symm_apply]
  have hB : ∀ v : TangentSpace I (x : M),
      ((ricciSharp (g.restrictOpen U) x).toLinearMap) (e v) =
        e ((1 : ℝ) • ((ricciSharp g (x : M)).toLinearMap) v) := by
    intro v
    have h := ricciSharp_restrictOpen g U x (e v)
    rw [← he0, ← he0] at h
    have h2 : e0 (e v) = v := by
      change e0 (e0.symm v) = v
      exact e0.apply_symm_apply v
    rw [h2] at h
    have h3 := congrArg e0.symm h
    rw [e0.symm_apply_apply] at h3
    simpa [e] using h3
  have h := leastEigenpair_map_linearIsometry_smul
    (V := TangentSpace I (x : M)) (W := TangentSpace I x)
    (A := (ricciSharp g (x : M)).toLinearMap) (c := 1) (by norm_num)
    e ((g.inner (x : M)).toBilinForm) ((g.restrictOpen U).inner x).toBilinForm he
    ((ricciSharp (g.restrictOpen U) x).toLinearMap) hB μ w (by simpa using hunit)
    heigen (by
      intro z hz
      change (g.restrictOpen U).inner x z z = 1 at hz
      change μ ≤ (g.restrictOpen U).inner x (ricciSharp (g.restrictOpen U) x z) z
      rw [inner_ricciSharp]
      exact hmin z hz) hsimple
  obtain ⟨hunit', heigen', hmin', hsimple'⟩ := h
  dsimp only
  have hw' : e.symm w = mfderiv I I (Subtype.val : U → M) x w := by
    change e0 w = mfderiv I I (Subtype.val : U → M) x w
    exact he0 w
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (g.inner (x : M)).toBilinForm (e.symm w) (e.symm w) = 1 at hunit'
    rwa [hw'] at hunit'
  · change ((ricciSharp g (x : M)).toLinearMap) (e.symm w) = (μ / 1) • e.symm w at heigen'
    rw [hw', div_one] at heigen'
    exact heigen'
  · intro z hz
    have hz' : ((g.inner (x : M)).toBilinForm) z z = 1 := by simpa using hz
    have hz'' := hmin' z hz'
    rw [div_one] at hz''
    change μ ≤ (g.inner (x : M)).toBilinForm ((ricciSharp g (x : M)).toLinearMap z) z at hz''
    change μ ≤ g.inner (x : M) (ricciSharp g (x : M) z) z at hz''
    rwa [inner_ricciSharp] at hz''
  · rw [div_one] at hsimple'
    rwa [hw'] at hsimple'

end DifferentialGeometry.Geometry.Curvature
