module

public import DifferentialGeometry.Analysis.ODE.Flow.Complete
public import DifferentialGeometry.Analysis.ODE.IntegralCurveNaturality

@[expose] public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.ODE

theorem curveAt_cutoffScalarField
    {a : ℝ} (ha : 0 < a) (v : ℝ → ℝ)
    (hv : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : ℝ => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)))
    (hcomplete : ∀ x : ℝ, ∃ γ : ℝ → ℝ, γ 0 = x ∧
      IsMIntegralCurve (I := 𝓘(ℝ, ℝ)) γ v)
    (hzero : ∀ x, 5 * a ≤ |x| → v x = 0)
    (hplateau : ∀ x, |x| ≤ 4 * a → v x = 1) :
    (∀ x, |x| < 5 * a → ∀ t, |curveAt v hcomplete x t| < 5 * a) ∧
    (∀ x, 5 * a ≤ |x| → ∀ t, curveAt v hcomplete x t = x) ∧
    (∀ t, |t| < 4 * a → curveAt v hcomplete 0 t = t) := by
  have hv1 : CMDiff 1 (fun x : ℝ => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    hv.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
  have hfixed : ∀ x, 5 * a ≤ |x| → ∀ t, curveAt v hcomplete x t = x := by
    intro x hx t
    exact curveAt_eq_self_of_eq_zero v hv1 hcomplete (hzero x hx) t
  refine ⟨?_, hfixed, ?_⟩
  · intro x hx t
    by_contra hnot
    have hout : 5 * a ≤ |curveAt v hcomplete x t| := le_of_not_gt hnot
    have hfix := hfixed (curveAt v hcomplete x t) hout (-t)
    have hback : curveAt v hcomplete (curveAt v hcomplete x t) (-t) = x := by
      have h := curveAt_add v hv1 hcomplete x t (-t)
      calc
        curveAt v hcomplete (curveAt v hcomplete x t) (-t) =
            curveAt v hcomplete x (t + -t) := h.symm
        _ = curveAt v hcomplete x 0 := by rw [add_neg_cancel]
        _ = x := curveAt_zero v hcomplete x
    have heq : curveAt v hcomplete x t = x := hfix.symm.trans hback
    rw [heq] at hout
    exact (not_le_of_gt hx) hout
  · intro t ht
    have hz : (0 : ℝ) ∈ Ioo (-(4 * a)) (4 * a) := by
      constructor <;> linarith
    have hcurve : IsMIntegralCurveOn (I := 𝓘(ℝ, ℝ)) (fun s : ℝ => s)
        v (Ioo (-(4 * a)) (4 * a)) := by
      apply isMIntegralCurveOn_iff_isIntegralCurveOn.mpr
      intro s hs
      have hb : |s| ≤ 4 * a := (abs_lt.mpr hs).le
      change HasDerivWithinAt (fun r : ℝ => r) (v s)
        (Ioo (-(4 * a)) (4 * a)) s
      rw [hplateau s hb]
      exact (hasDerivAt_id s).hasDerivWithinAt
    have htraj := curveAt_integralCurve v hcomplete (0 : ℝ)
    have htrajOn := htraj.isMIntegralCurveOn (Ioo (-(4 * a)) (4 * a))
    have hstart := curveAt_zero v hcomplete (0 : ℝ)
    have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hz hv1
      htrajOn hcurve hstart
    exact heq (abs_lt.mp ht)

theorem exists_flow_of_cutoff_scalarField
    (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hcs : HasCompactSupport f)
    (hzero : ∀ x, 5 * a ≤ |x| → f x = 0)
    (hplateau : ∀ x, |x| ≤ 4 * a → f x = 1) :
    ∃ φ : ℝ → ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ,
      (∀ x, |x| < 5 * a → ∀ t, |φ t x| < 5 * a) ∧
      (∀ x, 5 * a ≤ |x| → ∀ t, φ t x = x) ∧
      (∀ t, |t| < 4 * a → φ t 0 = t) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × ℝ => φ q.1 q.2) := by
  let v : (x : ℝ) → TangentSpace 𝓘(ℝ, ℝ) x := fun x => f x
  have hv : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun x : ℝ => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hf
  have hsupp : IsCompact (tsupport v) := hcs.isCompact
  let hcomplete := exists_globalIntegralCurve_of_compactSupport v hv hsupp
  have hprops := curveAt_cutoffScalarField ha v hv hcomplete hzero hplateau
  refine ⟨curveAtDiffeomorph v hv hcomplete, ?_, ?_, ?_, ?_⟩
  · intro x hx t
    simpa only [curveAtDiffeomorph_apply] using hprops.1 x hx t
  · intro x hx t
    simpa only [curveAtDiffeomorph_apply] using hprops.2.1 x hx t
  · intro t ht
    simpa only [curveAtDiffeomorph_apply] using hprops.2.2 t ht
  · exact contMDiff_curveAt v hv hcomplete

end DifferentialGeometry.Analysis.ODE
