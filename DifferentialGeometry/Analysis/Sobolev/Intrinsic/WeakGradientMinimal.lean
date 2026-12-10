module

public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Equivalence.ChartToIntrinsic.SmoothMembership

@[expose] public section

noncomputable section
set_option autoImplicit false

open Bundle Manifold MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Intrinsic


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem gradient_norm_le_weak_gradient_norm
    [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {u : M → ℝ} (hu_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ u)
    {G : ∀ x : M, TangentSpace I x}
    (hG_weak : Intrinsic.Lp.HasWeakRiemannianGradLp (I := I) (M := M) g u G)
    (hG_p1 : MemLp (fun x : M => Real.sqrt (g.inner x (G x) (G x))) 1
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g)) :
    (fun x : M => Real.sqrt
        (g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := I) g u x)
          (DifferentialGeometry.Geometry.Operator.gradFun
            (I := I) g u x))) ≤ᵐ[
        DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g]
      (fun x : M => Real.sqrt (g.inner x (G x) (G x))) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsFiniteMeasure
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) :=
    DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  set σ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    DifferentialGeometry.Geometry.Operator.gradG (I := I) g ⟨_, hu_smooth⟩ with hσ_def
  have hgradFun_weak :
      DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.HasWeakRiemannianGradLp
        (I := I) (M := M) g u
        (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u) :=
    DifferentialGeometry.Analysis.Sobolev.Equivalence.hasWeakRiemannianGradLp_gradFun (I := I) (M := M) g hu_smooth
  have hgrad_p_any : ∀ q : ℝ≥0∞, MemLp (fun x : M => Real.sqrt
        (g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x)
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x))) q
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) := by
    intro q
    exact DifferentialGeometry.Analysis.Sobolev.Equivalence.memLp_g_norm_gradFun_smooth (I := I) (M := M) g q hu_smooth
  have hgrad_p1 : MemLp (fun x : M => Real.sqrt
        (g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x)
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x))) 1
      (DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) :=
    hgrad_p_any 1
  have h_pair_zero :
      (fun x : M => g.inner x (G x) (σ x) -
        g.inner x
          (DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x)
          (σ x))
      =ᵐ[DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g]
      (fun _ => 0) :=
    Intrinsic.Lp.HasWeakRiemannianGradLp.pairing_diff_smooth_aeEq_zero
      (I := I) (M := M) hG_weak hgradFun_weak hG_p1 hgrad_p1 σ
  filter_upwards [h_pair_zero] with x hx
  have hσ_eq :
      (σ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x =
        DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x :=
    DifferentialGeometry.Geometry.Operator.grad_g_apply (I := I) g ⟨_, hu_smooth⟩ x
  rw [hσ_eq] at hx
  set v : TangentSpace I x := G x with hv_def
  set w : TangentSpace I x :=
    DifferentialGeometry.Geometry.Operator.gradFun (I := I) g u x with hw_def
  have h_inner_eq : g.inner x v w = g.inner x w w := by linarith
  have h_ww_nn : 0 ≤ g.inner x w w := by
    rcases eq_or_ne w 0 with hw0 | hw0
    · rw [hw0]
      have : g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0 := by
        have := (g.inner x).map_zero
        rw [this]; rfl
      rw [this]
    · exact (g.pos x w hw0).le
  have h_vv_nn : 0 ≤ g.inner x v v := by
    rcases eq_or_ne v 0 with hv0 | hv0
    · rw [hv0]
      have : g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0 := by
        have := (g.inner x).map_zero
        rw [this]; rfl
      rw [this]
    · exact (g.pos x v hv0).le
  have hquad : ∀ t : ℝ, 0 ≤ t * t * (g.inner x v v) + 2 * t * (g.inner x v w) +
      (g.inner x w w) := by
    intro t
    have hpos : 0 ≤ g.inner x (t • v + w) (t • v + w) := by
      rcases eq_or_ne (t • v + w) 0 with hz | hnz
      · rw [hz]
        have : g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x) = 0 := by
          have := (g.inner x).map_zero
          rw [this]; rfl
        rw [this]
      · exact (g.pos x _ hnz).le
    have h_expand :
        g.inner x (t • v + w) (t • v + w) =
          t * t * g.inner x v v + 2 * t * g.inner x v w + g.inner x w w := by
      have h1 : g.inner x (t • v + w) (t • v + w) =
          g.inner x (t • v) (t • v + w) + g.inner x w (t • v + w) := by
        have h := (g.inner x).map_add (t • v) w
        have h_eq : (g.inner x ((t • v) + w)) = (g.inner x (t • v)) + g.inner x w := by
          exact h
        rw [show g.inner x (t • v + w) (t • v + w) =
          ((g.inner x ((t • v) + w)) (t • v + w)) from rfl, h_eq]
        rfl
      have h2 : g.inner x (t • v) (t • v + w) =
          g.inner x (t • v) (t • v) + g.inner x (t • v) w :=
        (g.inner x (t • v)).map_add (t • v) w
      have h3 : g.inner x w (t • v + w) =
          g.inner x w (t • v) + g.inner x w w :=
        (g.inner x w).map_add (t • v) w
      have h_smul_l : g.inner x (t • v) (t • v) = t * g.inner x v (t • v) := by
        have h := (g.inner x).map_smul t v
        rw [show g.inner x (t • v) (t • v) = (g.inner x (t • v)) (t • v) from rfl,
          show (g.inner x (t • v)) = t • g.inner x v from h]
        simp [smul_eq_mul]
      have h_smul_r : g.inner x v (t • v) = t * g.inner x v v := by
        have h := (g.inner x v).map_smul t v
        rw [h]; simp [smul_eq_mul]
      have h_smul_lw : g.inner x (t • v) w = t * g.inner x v w := by
        have h := (g.inner x).map_smul t v
        rw [show g.inner x (t • v) w = (g.inner x (t • v)) w from rfl,
          show (g.inner x (t • v)) = t • g.inner x v from h]
        simp [smul_eq_mul]
      have h_smul_wlv : g.inner x w (t • v) = t * g.inner x w v := by
        have h := (g.inner x w).map_smul t v
        rw [h]; simp [smul_eq_mul]
      have h_symm : g.inner x w v = g.inner x v w := g.symm x w v
      rw [h1, h2, h3, h_smul_l, h_smul_r, h_smul_lw, h_smul_wlv, h_symm]
      ring
    rw [h_expand] at hpos
    exact hpos
  have hCS_sq : (g.inner x v w) ^ 2 ≤ g.inner x v v * g.inner x w w := by
    rcases lt_or_eq_of_le h_vv_nn with h_vv_pos | h_vv_zero
    · have h_vv_ne : g.inner x v v ≠ 0 := ne_of_gt h_vv_pos
      have h := hquad (-(g.inner x v w) / g.inner x v v)
      have hsimp : -(g.inner x v w) / g.inner x v v *
          (-(g.inner x v w) / g.inner x v v) * g.inner x v v +
          2 * (-(g.inner x v w) / g.inner x v v) * g.inner x v w +
          g.inner x w w =
          g.inner x w w - (g.inner x v w) ^ 2 / g.inner x v v := by
        field_simp; ring
      rw [hsimp] at h
      have hcsa : (g.inner x v w) ^ 2 / g.inner x v v ≤ g.inner x w w := by linarith
      have h1 : (g.inner x v w) ^ 2 = g.inner x v v * ((g.inner x v w) ^ 2 / g.inner x v v) :=
        by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_left hcsa h_vv_nn
    · have h_vv_eq : g.inner x v v = 0 := h_vv_zero.symm
      have hv_zero : v = 0 := by
        by_contra hne
        have hpos : 0 < g.inner x v v := g.pos x v hne
        rw [h_vv_eq] at hpos
        exact lt_irrefl 0 hpos
      have h_vw_zero : g.inner x v w = 0 := by
        rw [hv_zero]
        have : g.inner x (0 : TangentSpace I x) w = 0 := by
          have h := (g.inner x).map_zero
          rw [show g.inner x (0 : TangentSpace I x) w = (g.inner x 0) w from rfl, h]
          rfl
        exact this
      rw [h_vw_zero, h_vv_eq]
      simp
  have hkey : (g.inner x w w) ^ 2 ≤ g.inner x v v * g.inner x w w := by
    rw [← h_inner_eq] at hCS_sq ⊢
    exact hCS_sq
  change Real.sqrt (g.inner x w w) ≤ Real.sqrt (g.inner x v v)
  rcases lt_or_eq_of_le h_ww_nn with h_ww_pos | h_ww_zero
  · have h_div : g.inner x w w ≤ g.inner x v v := by
      have h_pow : (g.inner x w w) ^ 2 = g.inner x w w * g.inner x w w := by ring
      rw [h_pow] at hkey
      have h_swap : g.inner x v v * g.inner x w w =
          g.inner x w w * g.inner x v v := by ring
      rw [h_swap] at hkey
      exact le_of_mul_le_mul_left hkey h_ww_pos
    exact Real.sqrt_le_sqrt h_div
  · rw [← h_ww_zero, Real.sqrt_zero]
    exact Real.sqrt_nonneg _

end DifferentialGeometry.Analysis.Sobolev.Intrinsic
