module

public import Mathlib.Topology.Instances.Real.Lemmas
public import DifferentialGeometry.Geometry.Flow.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.CurveShortening.WindowGluing

public section

section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace CurveMap

theorem speed_continuous (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun x => c.lift x t)) :
    Continuous (fun x => c.speed g x t) := by
  have hone : Continuous (fun x : ℝ =>
      (TotalSpace.mk' ℝ x (1 : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ)) :=
    ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ => (1 : ℝ))).mpr
      (contDiff_const (n := 0))).continuous
  have hX : Continuous (fun x =>
      (TotalSpace.mk' E (c.lift x t) (c.X (I := I) x t) : TangentBundle I M)) :=
    (hc.continuous_tangentMap le_rfl).comp hone
  have hq : Continuous (fun x => (g t).inner (c.lift x t)
      (c.X (I := I) x t) (c.X (I := I) x t)) := by
    have hb : Continuous (fun x =>
        TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (c.lift x t)
          ((g t).inner (c.lift x t) (c.X (I := I) x t) (c.X (I := I) x t))) :=
      ((g t).contMDiff.continuous.comp hc.continuous).clm_bundle_apply₂
        (F₁ := E) (F₂ := E) hX hX
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx := hb.continuousAt (x := x)
    rw [FiberBundle.continuousAt_totalSpace] at hx
    exact hx.2
  exact Real.continuous_sqrt.comp hq

theorem exists_speed_bounds (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun x => c.lift x t))
    (hi : ∀ x, c.X (I := I) x t ≠ 0) :
    ∃ m b : ℝ, 0 < m ∧ 0 < b ∧ ∀ x : ℝ, m ≤ c.speed g x t ∧ c.speed g x t ≤ b := by
  have hs := c.speed_continuous g t hc
  have hp : Function.Periodic (fun x => c.speed g x t) 1 := fun x =>
    c.speed_add_period g t x (hc.mdifferentiableAt (by simp))
  have hK := hp.compact_of_continuous one_ne_zero hs
  obtain ⟨m, hm, hmb⟩ := hK.exists_forall_le' continuousOn_id (by
    rintro _ ⟨x, rfl⟩
    exact Real.sqrt_pos.2 ((g t).pos _ _ (hi x)))
  obtain ⟨b, hb⟩ := hK.bddAbove
  have hbpos : 0 < b := (Real.sqrt_pos.2 ((g t).pos _ _ (hi 0))).trans_le (hb (mem_range_self 0))
  exact ⟨m, b, hm, hbpos, fun x => ⟨hmb _ (mem_range_self x), hb (mem_range_self x)⟩⟩

theorem exists_inv_speed_sq_bounds (c : CurveMap M) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun x => c.lift x t))
    (hi : ∀ x, c.X (I := I) x t ≠ 0) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
      ∀ x : ℝ, a ≤ (c.speed g x t ^ 2)⁻¹ ∧ (c.speed g x t ^ 2)⁻¹ ≤ A := by
  obtain ⟨m, b, hm, hb, hbound⟩ := c.exists_speed_bounds g t hc hi
  refine ⟨(b ^ 2)⁻¹, (m ^ 2)⁻¹, by positivity, by positivity, ?_⟩
  intro x
  have hs := Real.sqrt_pos.2 ((g t).pos _ _ (hi x))
  constructor
  · exact (inv_le_inv₀ (sq_pos_of_pos hb) (sq_pos_of_pos hs)).2
      (pow_le_pow_left₀ hs.le (hbound x).2 2)
  · exact (inv_le_inv₀ (sq_pos_of_pos hs) (sq_pos_of_pos hm)).2
      (pow_le_pow_left₀ hm.le (hbound x).1 2)

end CurveMap

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end

end

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
variable {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval} {a b : ℝ}

namespace CurveMap

end CurveMap

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening

end
