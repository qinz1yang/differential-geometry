module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.ODE.ExistUnique
public import DifferentialGeometry.Topology.Compactness.FiniteSubcover

@[expose] public section

namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

structure ChartLocalPicardData
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M) where
  T : ℝ
  T_pos : 0 < T
  r : ℝ
  r_pos : 0 < r
  flow : E → ℝ → E
  flow_spec : ∀ y ∈ Metric.closedBall (I ((chartAt H α) α)) r,
    flow y 0 = y ∧
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (flow y)
        ((X t ((chartAt H α).symm (I.symm (flow y t)))) : E)
        (Set.Icc (0 : ℝ) T) t

def ChartLocalPicardData.U
    {X : ℝ → ∀ x : M, TangentSpace I x} {α : M}
    (data : ChartLocalPicardData X α) : Set M :=
  (chartAt H α).source ∩
    ((chartAt H α) ⁻¹' (I ⁻¹' Metric.ball (I ((chartAt H α) α)) data.r))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma ChartLocalPicardData.isOpen_U
    {X : ℝ → ∀ x : M, TangentSpace I x} {α : M}
    (data : ChartLocalPicardData X α) : IsOpen data.U := by
  unfold ChartLocalPicardData.U
  have h₁ : IsOpen (chartAt H α).source := (chartAt H α).open_source
  have h₂ : IsOpen (I ⁻¹' Metric.ball (I ((chartAt H α) α)) data.r) :=
    Metric.isOpen_ball.preimage I.continuous_toFun
  have h₃ : ContinuousOn (chartAt H α) (chartAt H α).source :=
    (chartAt H α).continuousOn
  exact h₃.isOpen_inter_preimage h₁ h₂

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma ChartLocalPicardData.mem_U_self
    {X : ℝ → ∀ x : M, TangentSpace I x} {α : M}
    (data : ChartLocalPicardData X α) : α ∈ data.U := by
  unfold ChartLocalPicardData.U
  refine ⟨mem_chart_source H α, ?_⟩
  exact Metric.mem_ball_self data.r_pos

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem chart_local_picard_uniform_time
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α) :
    ∃ T : ℝ, 0 < T ∧
      ∃ S : Finset M, (⋃ α ∈ S, (hper α).U) = (Set.univ : Set M) ∧
        ∀ α ∈ S, T ≤ (hper α).T := by
  obtain ⟨S, hS, ε, hε, hεle⟩ :=
    DifferentialGeometry.Topology.exists_finset_uniform_positive_le_of_compact
      (K := (Set.univ : Set M)) isCompact_univ (fun α : M => (hper α).U)
      (fun α => (hper α).isOpen_U)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, (hper x).mem_U_self⟩)
      (fun α : M => (hper α).T) (fun α => (hper α).T_pos)
  refine ⟨ε, hε, S, ?_, hεle⟩
  exact Set.eq_univ_of_univ_subset hS

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem chart_local_picard_uniform_flow
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α) :
    ∃ T : ℝ, 0 < T ∧
      ∃ S : Finset M, (⋃ α ∈ S, (hper α).U) = (Set.univ : Set M) ∧
        ∃ flow : M → E → ℝ → E,
          ∀ α ∈ S,
            ∀ y ∈ Metric.closedBall (I ((chartAt H α) α)) (hper α).r,
              flow α y 0 = y ∧
              ∀ t ∈ Set.Icc (0 : ℝ) T,
                HasDerivWithinAt (flow α y)
                  ((X t ((chartAt H α).symm (I.symm (flow α y t)))) : E)
                  (Set.Icc (0 : ℝ) T) t := by
  obtain ⟨T, hT, S, hCover, hTle⟩ := chart_local_picard_uniform_time X hper
  refine ⟨T, hT, S, hCover, fun α => (hper α).flow, ?_⟩
  intro α hα y hy
  obtain ⟨hinit, hflow⟩ := (hper α).flow_spec y hy
  refine ⟨hinit, ?_⟩
  intro t ht
  have ht' : t ∈ Set.Icc (0 : ℝ) (hper α).T :=
    ⟨ht.1, ht.2.trans (hTle α hα)⟩
  have hderiv := hflow t ht'
  have hsub : Set.Icc (0 : ℝ) T ⊆ Set.Icc (0 : ℝ) (hper α).T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans (hTle α hα)⟩
  exact hderiv.mono hsub

end DifferentialGeometry.Analysis.ODE
