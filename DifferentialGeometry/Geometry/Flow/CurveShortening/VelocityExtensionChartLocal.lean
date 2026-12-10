module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LocalExistence
public import DifferentialGeometry.Geometry.Flow.CurveShortening.LoopFamilyVelocityExtension
public import DifferentialGeometry.Analysis.Calculus.FDeriv.Prod
public import DifferentialGeometry.Geometry.Coordinates.ChartReading
public import DifferentialGeometry.Geometry.Manifold.MFDeriv.ChartReading

public section

noncomputable section

open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.CurveShortening

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
theorem injective_fderiv_chartGraph
    {γ : ℝ → ContinuousFreeLoop M} {a b t₀ x₀ : ℝ} {α : M}
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (hα : α = γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
    {gE : ℝ → ℝ → E} {W : Set (ℝ × ℝ)} (hWo : IsOpen W) (hW : (t₀, x₀) ∈ W)
    (hsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gE p.1 p.2) W)
    (hag : ∀ p ∈ W, p.1 ∈ Icc a b →
      γ p.1 (p.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) ∈ (chartAt H α).source ∧
      gE p.1 p.2 = extChartAt I α (γ p.1 (p.2 : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) :
    Injective (fderiv ℝ (fun p : ℝ × ℝ => (p.1, gE p.1 p.2)) (t₀, x₀)) := by
  subst hα
  have hsm_at : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) :=
    hsm.contDiffAt (hWo.mem_nhds hW)
  have hL : HasFDerivAt (fun p : ℝ × ℝ => gE p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀)) (t₀, x₀) :=
    (hsm_at.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨u, hu, v, hv, huv⟩ :=
    Filter.mem_prod_iff.mp (show W ∈ 𝓝 t₀ ×ˢ 𝓝 x₀ by
      rw [← nhds_prod_eq]; exact hWo.mem_nhds hW)
  have hWn : ∀ᶠ y in 𝓝 x₀, (t₀, y) ∈ W :=
    Filter.eventually_of_mem hv fun y hy => huv ⟨mem_of_mem_nhds hu, hy⟩
  have hslice : fderiv ℝ (fun y : ℝ => gE t₀ y) x₀ =
      (fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀)).comp
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) := by
    have hinr : HasFDerivAt (fun y : ℝ => (t₀, y))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) x₀ :=
      (hasFDerivAt_const t₀ x₀).prodMk (hasFDerivAt_id x₀)
    exact (hL.comp x₀ hinr).fderiv
  have hslice_one : fderiv ℝ (fun y : ℝ => gE t₀ y) x₀ 1 =
      fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) (0, 1) := by
    rw [hslice]
    simp [ContinuousLinearMap.prod_apply]
  have heq : (fun y : ℝ => gE t₀ y) =ᶠ[𝓝 x₀]
      (fun y : ℝ => extChartAt I (γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
        (γ t₀ (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))) := by
    filter_upwards [hWn] with y hy
    exact (hag (t₀, y) hy ht₀).2
  have hsrc : ∀ᶠ r : ℝ in 𝓝 x₀,
      γ t₀ (r : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)
        ∈ (chartAt H (γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))).source := by
    filter_upwards [hWn] with y hy
    exact (hag (t₀, y) hy ht₀).1
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I
      (fun y : ℝ => γ t₀ (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x₀ :=
    ((curveOfLoopFamily γ).smooth_slice hγ ht₀).mdifferentiableAt (by simp)
  have hval : fderiv ℝ (fun y : ℝ => gE t₀ y) x₀ 1 =
      trivToE (I := I) (γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
        (γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) ((curveOfLoopFamily γ).X x₀ t₀) := by
    rw [heq.fderiv_eq]
    exact DifferentialGeometry.Geometry.fderiv_chartReading_eq (I := I)
      (c := fun y : ℝ => γ t₀ (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))
      (γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)) x₀ (mem_chart_source H _) hsrc hd
  have hbase : γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle) ∈
      (trivializationAt E (TangentSpace I) (γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle))).baseSet :=
    by
    rw [TangentBundle.trivializationAt_baseSet]
    exact mem_chart_source H _
  have hne : fderiv ℝ (fun p : ℝ × ℝ => gE p.1 p.2) (t₀, x₀) (0, 1) ≠ 0 := by
    rw [← hslice_one, hval]
    intro h0
    have h1 := (trivializationAt E (TangentSpace (I)) ((γ t₀ (x₀ : DifferentialGeometry.Topology.Homotopy.LoopModel.Circle)))).symmL_continuousLinearMapAt (R := ℝ) hbase
      ((curveOfLoopFamily γ).X x₀ t₀)
    rw [h0, map_zero] at h1
    exact hi x₀ t₀ ht₀ h1.symm
  exact (DifferentialGeometry.Analysis.injective_fderiv_prod_mk_fst (g :=
    fun p : ℝ × ℝ => gE p.1 p.2)
    (hsm_at.differentiableAt (by simp))).mpr hne

end DifferentialGeometry.Geometry.Flow.CurveShortening
