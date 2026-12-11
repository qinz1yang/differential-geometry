module

public import Mathlib.Topology.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import DifferentialGeometry.Geometry.Metric.Basic
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.VectorBundle.Trivialization.OpNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Chart.Inner

public section

noncomputable section

open Bundle ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Sobolev.HebeyBlock


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] in
private lemma exists_W_and_constant_tangent
    (g : SmoothRiemannianMetric I M)
    (α y₀ : M)
    (h_y₀_α : y₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet) :
    letI cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
      g.toContinuousRiemannianMetric
    letI : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨cg.toRiemannianMetric⟩
    ∃ W : Set M, IsOpen W ∧ y₀ ∈ W ∧ ∃ N : ℝ, 0 < N ∧ ∀ b ∈ W,
      ‖(trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b‖ ≤ N := by
  classical
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨cg.toRiemannianMetric⟩
  obtain ⟨C₁, hC₁_pos, hC₁_ev⟩ :=
    eventually_norm_trivializationAt_lt E (fun b : M => TangentSpace I b) y₀
  set ccF : M → (E →L[ℝ] E) := fun b =>
    (trivializationAt E (TangentSpace I) y₀).coordChangeL ℝ
      (trivializationAt E (TangentSpace I) α) b with hccF_def
  have h_smooth :
      ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E) ∞ ccF
        ((trivializationAt E (TangentSpace I) y₀).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet) :=
    contMDiffOn_coordChangeL (n := (∞ : WithTop ℕ∞)) (IB := I)
      (F := E)
      (E := fun y : M => TangentSpace I y)
      (trivializationAt E (TangentSpace I) y₀)
      (trivializationAt E (TangentSpace I) α)
  have hy₀_y₀ : y₀ ∈ (trivializationAt E (TangentSpace I) y₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' y₀
  have hy₀_inter :
      y₀ ∈ (trivializationAt E (TangentSpace I) y₀).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet :=
    ⟨hy₀_y₀, h_y₀_α⟩
  have h_cont : ContinuousOn ccF
      ((trivializationAt E (TangentSpace I) y₀).baseSet ∩
      (trivializationAt E (TangentSpace I) α).baseSet) :=
    h_smooth.continuousOn
  have h_open_inter :
      IsOpen ((trivializationAt E (TangentSpace I) y₀).baseSet ∩
        (trivializationAt E (TangentSpace I) α).baseSet) :=
    (trivializationAt E (TangentSpace I) y₀).open_baseSet.inter
      (trivializationAt E (TangentSpace I) α).open_baseSet
  have h_cc_continuousAt : ContinuousAt ccF y₀ :=
    h_cont.continuousAt (h_open_inter.mem_nhds hy₀_inter)
  have h_norm_continuousAt : ContinuousAt (fun b => ‖ccF b‖) y₀ :=
    continuous_norm.continuousAt.comp h_cc_continuousAt
  set C₂ : ℝ := ‖ccF y₀‖ + 1 with hC₂_def
  have hC₂_pos : 0 < C₂ := by rw [hC₂_def]; positivity
  have h_cc_ev : ∀ᶠ b in 𝓝 y₀, ‖ccF b‖ < C₂ := by
    exact h_norm_continuousAt (Iio_mem_nhds (by rw [hC₂_def]; linarith))
  rcases (Filter.eventually_iff_exists_mem.mp hC₁_ev) with ⟨U₁, hU₁_nhd, hU₁_bound⟩
  rcases mem_nhds_iff.mp hU₁_nhd with ⟨V₁, hV₁_sub, hV₁_open, hV₁_mem⟩
  rcases (Filter.eventually_iff_exists_mem.mp h_cc_ev) with ⟨U₂, hU₂_nhd, hU₂_bound⟩
  rcases mem_nhds_iff.mp hU₂_nhd with ⟨V₂, hV₂_sub, hV₂_open, hV₂_mem⟩
  refine ⟨V₁ ∩ V₂ ∩ (trivializationAt E (TangentSpace I) y₀).baseSet ∩
    (trivializationAt E (TangentSpace I) α).baseSet,
    ((hV₁_open.inter hV₂_open).inter
      (trivializationAt E (TangentSpace I) y₀).open_baseSet).inter
      (trivializationAt E (TangentSpace I) α).open_baseSet,
    ⟨⟨⟨hV₁_mem, hV₂_mem⟩, hy₀_y₀⟩, h_y₀_α⟩, ?_⟩
  refine ⟨C₂ * C₁, by positivity, ?_⟩
  intro b hb
  obtain ⟨⟨⟨hb_V₁, hb_V₂⟩, hb_y₀⟩, hb_α⟩ := hb
  have h_clm_norm_le :
      ‖(trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ b‖ ≤ C₁ :=
    le_of_lt (hU₁_bound b (hV₁_sub hb_V₁))
  have h_cc_norm_le : ‖ccF b‖ ≤ C₂ :=
    le_of_lt (hU₂_bound b (hV₂_sub hb_V₂))
  set ey₀ := trivializationAt E (TangentSpace I) y₀ with hey₀_def
  set eα := trivializationAt E (TangentSpace I) α with heα_def
  have hboth : b ∈ ey₀.baseSet ∩ eα.baseSet := ⟨hb_y₀, hb_α⟩
  have h_cc_apply_eq (T : TangentSpace I b) :
      (ey₀.coordChangeL ℝ eα b : E →L[ℝ] E) (ey₀.continuousLinearMapAt ℝ b T) =
      eα.continuousLinearMapAt ℝ b
        (ey₀.symmL ℝ b (ey₀.continuousLinearMapAt ℝ b T)) := by
    change (ey₀.coordChangeL ℝ eα b) (ey₀.continuousLinearMapAt ℝ b T) = _
    rw [Trivialization.coordChangeL_apply _ _ hboth]
    rw [ey₀.symmL_apply hb_y₀]
    exact (Trivialization.continuousLinearMapAt_apply_of_mem Real eα hb_α _).symm
  have h_inv (T : TangentSpace I b) :
      ey₀.symmL ℝ b (ey₀.continuousLinearMapAt ℝ b T) = T :=
    Trivialization.symmL_continuousLinearMapAt (R := ℝ) ey₀ hb_y₀ T
  have h_pointwise (T : TangentSpace I b) :
      eα.continuousLinearMapAt ℝ b T =
      (ey₀.coordChangeL ℝ eα b : E →L[ℝ] E) (ey₀.continuousLinearMapAt ℝ b T) := by
    rw [h_cc_apply_eq, h_inv]
  have h_norm_T (T : TangentSpace I b) :
      ‖eα.continuousLinearMapAt ℝ b T‖ ≤ C₂ * C₁ * ‖T‖ := by
    rw [h_pointwise T]
    calc ‖(ey₀.coordChangeL ℝ eα b : E →L[ℝ] E) (ey₀.continuousLinearMapAt ℝ b T)‖
        ≤ ‖(ey₀.coordChangeL ℝ eα b : E →L[ℝ] E)‖ *
            ‖ey₀.continuousLinearMapAt ℝ b T‖ :=
          (ey₀.coordChangeL ℝ eα b : E →L[ℝ] E).le_opNorm _
      _ ≤ C₂ * (C₁ * ‖T‖) := by
          have h1 : ‖ey₀.continuousLinearMapAt ℝ b T‖ ≤ C₁ * ‖T‖ :=
            ((ey₀.continuousLinearMapAt ℝ b).le_opNorm T).trans
              (mul_le_mul_of_nonneg_right h_clm_norm_le (norm_nonneg _))
          exact mul_le_mul h_cc_norm_le h1 (norm_nonneg _) (le_of_lt hC₂_pos)
      _ = C₂ * C₁ * ‖T‖ := by ring
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) h_norm_T

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [FiniteDimensional ℝ E] in
theorem chartTriv_opNorm_isBounded_on_compact
    (g : SmoothRiemannianMetric I M) (α : M) {K : Set M} (hK : IsCompact K)
    (hK_base : K ⊆ (trivializationAt E (TangentSpace I) α).baseSet) :
    letI cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
      g.toContinuousRiemannianMetric
    letI : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨cg.toRiemannianMetric⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ K,
      ‖(trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b‖ ≤ C := by
  classical
  let cg : Bundle.ContinuousRiemannianMetric E (TangentSpace I : M → Type _) :=
    g.toContinuousRiemannianMetric
  let rb : Bundle.RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨cg.toRiemannianMetric⟩
  obtain ⟨C, hCpos, hC⟩ := Bundle.Trivialization.exists_opNorm_le_on_compact
    (F := E) (E := fun b : M => TangentSpace I b)
    (e := trivializationAt E (TangentSpace I) α) hK hK_base
  exact ⟨C, le_of_lt hCpos, fun b hb => (hC b hb).1⟩

end DifferentialGeometry.Analysis.Sobolev.HebeyBlock

end
