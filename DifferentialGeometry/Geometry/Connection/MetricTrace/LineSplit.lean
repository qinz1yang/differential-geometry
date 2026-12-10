module

public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough
public import DifferentialGeometry.Analysis.InnerProductSpace.Trace

public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Geometry.Connection.MetricTrace

noncomputable section

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {Hm : Type*} [TopologicalSpace Hm]
variable {I : ModelWithCorners Real E Hm}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]

theorem trace_eq_line_add
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (Z : TangentSpace I x)
    (V : ι → TangentSpace I x)
    (H :
      TensorField.Tensor0SSpace
        (𝕜 := Real) (E := E) (H := Hm)
        (I := I) (M := M) 2 x)
    (hZ : 0 < g.inner x Z Z)
    (hperp : ∀ i, g.inner x Z (V i) = 0)
    (hLI : LinearIndependent Real V)
    (hcard :
      Fintype.card ι = Module.finrank Real E - 1) :
    let G : Matrix ι ι Real :=
      Matrix.of fun i j => g.inner x (V i) (V j)
    let A : Matrix ι ι Real :=
      Matrix.of fun i j =>
        H (vec2 (I := I) (V i) (V j))
    metricTracePair0SAt (I := I) g H
      =
        (g.inner x Z Z)⁻¹ *
          H (vec2 (I := I) Z Z)
        + Matrix.trace (G⁻¹ * A) := by
  classical
  dsimp only
  let b := (g.inner x).toBilinForm
  let Hb : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun a =>
        { toFun := fun c => H (vec2 (I := I) a c)
          map_add' := by
            intro c1 c2
            have h := H.map_update_add (vec2 (I := I) a 0) 1 c1 c2
            have h1 : Function.update (vec2 (I := I) a 0) 1 (c1 + c2) =
                vec2 (I := I) a (c1 + c2) := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            have h2 : Function.update (vec2 (I := I) a 0) 1 c1 =
                vec2 (I := I) a c1 := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            have h3 : Function.update (vec2 (I := I) a 0) 1 c2 =
                vec2 (I := I) a c2 := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            rw [h1, h2, h3] at h
            exact h
          map_smul' := by
            intro r c
            have h := H.map_update_smul (vec2 (I := I) a 0) 1 r c
            have h1 : Function.update (vec2 (I := I) a 0) 1 (r • c) =
                vec2 (I := I) a (r • c) := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            have h2 : Function.update (vec2 (I := I) a 0) 1 c =
                vec2 (I := I) a c := by
              funext i; fin_cases i <;> simp [vec2, Function.update]
            rw [h1, h2] at h
            exact h }
      map_add' := by
        intro a1 a2
        ext c
        have h := H.map_update_add (vec2 (I := I) 0 c) 0 a1 a2
        have h1 : Function.update (vec2 (I := I) 0 c) 0 (a1 + a2) =
            vec2 (I := I) (a1 + a2) c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        have h2 : Function.update (vec2 (I := I) 0 c) 0 a1 =
            vec2 (I := I) a1 c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        have h3 : Function.update (vec2 (I := I) 0 c) 0 a2 =
            vec2 (I := I) a2 c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        rw [h1, h2, h3] at h
        exact h
      map_smul' := by
        intro r a
        ext c
        have h := H.map_update_smul (vec2 (I := I) 0 c) 0 r a
        have h1 : Function.update (vec2 (I := I) 0 c) 0 (r • a) =
            vec2 (I := I) (r • a) c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        have h2 : Function.update (vec2 (I := I) 0 c) 0 a =
            vec2 (I := I) a c := by
          funext i; fin_cases i <;> simp [vec2, Function.update]
        rw [h1, h2] at h
        exact h }
  have hHbil : ∀ a c : TangentSpace I x, Hb a c = H (vec2 (I := I) a c) := by
    intro a c
    rfl
  have hZne : Z ≠ 0 := by
    intro h
    rw [h] at hZ
    simp at hZ
  have hb_nondegen : b.Nondegenerate := by
    constructor
    · intro y hy
      by_contra h
      exact (ne_of_gt (g.pos x y h)) (hy y)
    · intro y hy
      by_contra h
      exact (ne_of_gt (g.pos x y h)) (hy y)
  have hVle : Submodule.span ℝ (Set.range V) ≤
      LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {Z}) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change ∀ w ∈ Submodule.span ℝ {Z}, b w (V i) = 0
    intro w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨r, rfl⟩ := hw
    simp [b, hperp i]
  have hVdim : Module.finrank ℝ (Submodule.span ℝ (Set.range V)) =
      Module.finrank ℝ E - 1 := by
    rw [finrank_span_eq_card hLI, hcard]
  have hWdim : Module.finrank ℝ
      (LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {Z})) =
      Module.finrank ℝ E - 1 := by
    have hrank := LinearMap.BilinForm.finrank_orthogonal (B := b) hb_nondegen
      (Submodule.span ℝ {Z})
    rw [finrank_span_singleton hZne] at hrank
    change Module.finrank ℝ (b.orthogonal (Submodule.span ℝ {Z})) =
      Module.finrank ℝ E - 1 at hrank
    exact hrank
  have hspan : Submodule.span ℝ (Set.range V) =
      LinearMap.BilinForm.orthogonal b (Submodule.span ℝ {Z}) :=
    Submodule.eq_of_le_of_finrank_eq hVle (hVdim.trans hWdim.symm)
  obtain ⟨basis, hbasisON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  have htraceON : metricTracePair0SAt (I := I) g H =
      ∑ i, Hb (basis i) (basis i) := by
    rw [metricTracePair0SAt_eq_sum_basis (I := I) g basis
      (identityInvMetric (Idx := Fin (Module.finrank ℝ (TangentSpace I x))))
      (metricInverseInBasis_of_orthonormal (I := I) g basis hbasisON) H]
    simp [identityInvMetric, diagonalInvMetric, hHbil]
  have hgen := DifferentialGeometry.Analysis.InnerProductSpace.sum_apply_self_eq_line_add_orthogonalBasis
    (V := TangentSpace I x) (b := b) (fun a c => g.symm x a c)
    (fun v hv => g.pos x v hv) Z hZne V hLI hspan Hb basis hbasisON basis.span_eq
  rw [← htraceON] at hgen
  simpa [b, hHbil, ContinuousLinearMap.toBilinForm_apply] using hgen

end

end DifferentialGeometry.Geometry.Connection.MetricTrace
