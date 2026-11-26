module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Tactic.Linarith
public import DifferentialGeometry.Geometry.Metric.Basic

public section

noncomputable section

namespace DifferentialGeometry

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem contMDiff_scaleMetric_inner_section
    (c : Real) (g : SmoothRiemannianMetric I M) :
    ContMDiff I
      (I.prod 𝓘(Real, E →L[Real] E →L[Real] Real)) ∞
      (fun y : M =>
        TotalSpace.mk' (E →L[Real] E →L[Real] Real)
          (E := fun y : M =>
            TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real)
          y (c • g.inner y)) := by
  let _ : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstance
  simpa only [Pi.smul_apply] using
    (g.contMDiff.const_smul_section (I := I)
      (F := E →L[Real] E →L[Real] Real)
      (V := fun y : M =>
        TangentSpace I y →L[Real] TangentSpace I y →L[Real] Real)
      (a := c))

@[expose] def scaleMetric (c : Real) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) : SmoothRiemannianMetric I M where
  inner x := c • g.inner x
  symm x v w := by
    simp [smul_apply, smul_eq_mul, g.symm x v w]
  pos x v hv := by
    simpa [smul_apply, smul_eq_mul] using
      mul_pos hc (g.pos x v hv)
  isVonNBounded x := by
    by_cases hlarge : 1 <= c
    · refine (g.isVonNBounded x).subset ?_
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv ⊢
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hpos := g.pos x v hv0
        simp only [smul_apply, smul_eq_mul] at hv
        nlinarith
    · have hsmall : c < 1 := lt_of_not_ge hlarge
      let L : TangentSpace I x →L[Real] TangentSpace I x :=
        c⁻¹ • (1 : TangentSpace I x →L[Real] TangentSpace I x)
      refine ((g.isVonNBounded x).image L).subset ?_
      intro v hv
      simp only [Set.mem_ofPred_eq] at hv
      refine ⟨c • v, ?_, ?_⟩
      · simp only [Set.mem_ofPred_eq]
        simp only [smul_apply, smul_eq_mul] at hv
        have hscale :
            g.inner x (c • v) (c • v) =
              c * (c * g.inner x v v) := by
          simp [smul_eq_mul]
        rw [hscale]
        nlinarith
      · calc
          L (c • v) = c⁻¹ • (c • v) := by
            simp [L, smul_smul, mul_comm]
          _ = v := by
            rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc), one_smul]
  contMDiff := contMDiff_scaleMetric_inner_section (I := I) c g

theorem scaleMetric_congr (g : SmoothRiemannianMetric I M) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hcd : c = d) :
    scaleMetric c hc g = scaleMetric d hd g := by
  subst d
  rfl

end DifferentialGeometry
