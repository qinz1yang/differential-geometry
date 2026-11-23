module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import DifferentialGeometry.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.UniformExistence
public import DifferentialGeometry.Topology.Compactness.UniformCover
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section

section

namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem compact_uniform_horizon_extraction
    (U : M → Set M) (S : M → ℝ) (P : ℝ → M → Prop)
    (hU_open : ∀ α : M, IsOpen (U α))
    (hU_mem : ∀ α : M, α ∈ U α)
    (hS_pos : ∀ α : M, 0 < S α)
    (hP : ∀ α : M, ∀ x ∈ U α, ∀ s ∈ Set.Ico (0 : ℝ) (S α), P s x) :
    ∃ T : ℝ, 0 < T ∧ ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, P s x := by
  obtain ⟨T, hT, hcov⟩ :=
    DifferentialGeometry.Topology.exists_pos_uniform_le_of_compact_open_cover
      U S hU_open hU_mem hS_pos
  refine ⟨T, hT, ?_⟩
  intro s hs x
  obtain ⟨α, hx, hTα⟩ := hcov x
  exact hP α x hx s ⟨hs.1, lt_of_lt_of_le hs.2 hTα⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem chart_cover_flow_bijective_two_sided_uniform_horizon
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (fun t x => -(X t x)) α)
    (Φ Ψ : ℝ → M → M)
    (hBijPerChart : ∀ α : M,
      ∃ S_α : ℝ, 0 < S_α ∧
        ∀ x ∈ (hper α).U ∩ (hperNeg α).U,
          ∀ s ∈ Set.Ico (0 : ℝ) S_α,
            Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x) :
    ∃ T : ℝ, 0 < T ∧
      (∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Ψ s (Φ s x) = x) ∧
      (∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Φ s (Ψ s x) = x) := by
  classical
  have hExtracted := compact_uniform_horizon_extraction
    (fun α => (hper α).U ∩ (hperNeg α).U)
    (fun α => (hBijPerChart α).choose)
    (fun s x => Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x)
    (fun α => (hper α).isOpen_U.inter (hperNeg α).isOpen_U)
    (fun α => ⟨(hper α).mem_U_self, (hperNeg α).mem_U_self⟩)
    (fun α => (hBijPerChart α).choose_spec.1)
    (fun α x hx s hs => (hBijPerChart α).choose_spec.2 x hx s hs)
  obtain ⟨T, hT_pos, hT_bij⟩ := hExtracted
  exact ⟨T, hT_pos, fun s hs x => (hT_bij s hs x).1, fun s hs x => (hT_bij s hs x).2⟩

end DifferentialGeometry.Analysis.ODE
end

section

namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem chart_local_picard_flow_selection
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α) :
    ∃ T : ℝ, 0 < T ∧
      ∃ S : Finset M, (⋃ α ∈ S, (hper α).U) = (Set.univ : Set M) ∧
        ∃ Φ : ℝ → M → M,
          (∀ x : M, Φ 0 x = x) ∧
          ∀ x : M, ∃ α ∈ S, x ∈ (hper α).U ∧
            T ≤ (hper α).T ∧
            ∀ s : ℝ,
              Φ s x = (chartAt H α).symm
                (I.symm ((hper α).flow (I ((chartAt H α) x)) s)) := by
  obtain ⟨S, hS, T, hT_pos, hTle⟩ :=
    DifferentialGeometry.Topology.exists_finset_uniform_positive_le_of_compact
      (K := (Set.univ : Set M)) isCompact_univ (fun α : M => (hper α).U)
      (fun α => (hper α).isOpen_U)
      (fun x _ => Set.mem_iUnion.mpr ⟨x, (hper x).mem_U_self⟩)
      (fun α : M => (hper α).T) (fun α => (hper α).T_pos)
  have hCoverEq : (⋃ α ∈ S, (hper α).U) = (Set.univ : Set M) :=
    Set.eq_univ_of_univ_subset hS
  have hMem : ∀ x : M, ∃ α ∈ S, x ∈ (hper α).U := by
    intro x
    have hx : x ∈ (⋃ α ∈ S, (hper α).U) := by
      rw [hCoverEq]; exact Set.mem_univ x
    rcases Set.mem_iUnion₂.mp hx with ⟨α, hαS, hxU⟩
    exact ⟨α, hαS, hxU⟩
  classical
  let αRep : M → M := fun x => (hMem x).choose
  have hαRep_S : ∀ x : M, αRep x ∈ S := fun x => (hMem x).choose_spec.1
  have hαRep_U : ∀ x : M, x ∈ (hper (αRep x)).U :=
    fun x => (hMem x).choose_spec.2
  have hxChart_closedBall :
      ∀ x : M, I ((chartAt H (αRep x)) x) ∈
        Metric.closedBall (I ((chartAt H (αRep x)) (αRep x))) (hper (αRep x)).r := by
    intro x
    have hxU := hαRep_U x
    have hball : I ((chartAt H (αRep x)) x) ∈
        Metric.ball (I ((chartAt H (αRep x)) (αRep x))) (hper (αRep x)).r := by
      have : (chartAt H (αRep x)) x ∈
          I ⁻¹' Metric.ball (I ((chartAt H (αRep x)) (αRep x))) (hper (αRep x)).r := by
        unfold ChartLocalPicardData.U at hxU
        exact hxU.2
      exact this
    exact Metric.ball_subset_closedBall hball
  have hxChart_source : ∀ x : M, x ∈ (chartAt H (αRep x)).source := by
    intro x
    have hxU := hαRep_U x
    unfold ChartLocalPicardData.U at hxU
    exact hxU.1
  let Φ : ℝ → M → M := fun s x =>
    (chartAt H (αRep x)).symm
      (I.symm ((hper (αRep x)).flow (I ((chartAt H (αRep x)) x)) s))
  have hΦ_initial : ∀ x : M, Φ 0 x = x := by
    intro x
    obtain ⟨hinit, _⟩ :=
      (hper (αRep x)).flow_spec (I ((chartAt H (αRep x)) x)) (hxChart_closedBall x)
    change (chartAt H (αRep x)).symm
        (I.symm ((hper (αRep x)).flow (I ((chartAt H (αRep x)) x)) 0)) = x
    rw [hinit]
    have hI_left : I.symm (I ((chartAt H (αRep x)) x)) = (chartAt H (αRep x)) x :=
      I.left_inv ((chartAt H (αRep x)) x)
    rw [hI_left]
    exact (chartAt H (αRep x)).left_inv (hxChart_source x)
  refine ⟨T, hT_pos, S, hCoverEq, Φ, hΦ_initial, ?_⟩
  intro x
  refine ⟨αRep x, hαRep_S x, hαRep_U x, hTle (αRep x) (hαRep_S x), ?_⟩
  intro s
  rfl

end DifferentialGeometry.Analysis.ODE
end

section

namespace DifferentialGeometry.Analysis.ODE

open Bundle IsManifold
open scoped Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_glue_smooth_of_chart_local_smooth
    (f : M → M)
    (h : ∀ x : M, ContMDiffAt I I ∞ f x) :
    ContMDiff I I ∞ f := h

theorem chart_cover_stitch_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → M)
    (h : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ContMDiffAt I I ∞ f y) :
    ContMDiff I I ∞ f := by
  intro x
  obtain ⟨U, _hUopen, hxU, hU⟩ := h x
  exact hU x hxU

theorem manifold_contMDiffAt_of_chart_smooth_flow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [I.Boundaryless]
    (α : M) (T : ℝ)
    (flow : E → ℝ → E)
    (ρ : ℝ)
    (hflow_smooth : ContDiffOn ℝ ∞ (Function.uncurry flow)
      ((Metric.ball (I ((chartAt H α) α)) ρ) ×ˢ Set.Ioo (0 : ℝ) T))
    (Φ : ℝ → M → M)
    (hΦ_eq : ∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ x ∈ (chartAt H α).source,
      I ((chartAt H α) x) ∈ Metric.ball (I ((chartAt H α) α)) ρ →
      Φ s x = (chartAt H α).symm
        (I.symm (flow (I ((chartAt H α) x)) s)))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T)
    {x : M} (hx_source : x ∈ (chartAt H α).source)
    (hx_ball : I ((chartAt H α) x) ∈
      Metric.ball (I ((chartAt H α) α)) ρ)
    (hflow_in_target :
      I.symm (flow (I ((chartAt H α) x)) t) ∈ (chartAt H α).target) :
    ContMDiffAt I I ∞ (Φ t) x := by
  let Ψ : M → M := fun y => (chartAt H α).symm
    (I.symm (flow (I ((chartAt H α) y)) t))
  let U : Set M := (chartAt H α).source ∩
    (fun y : M => I ((chartAt H α) y)) ⁻¹'
      Metric.ball (I ((chartAt H α) α)) ρ
  have hUopen : IsOpen U := by
    refine ContinuousOn.isOpen_inter_preimage ?_
      (chartAt H α).open_source Metric.isOpen_ball
    exact I.continuous.comp_continuousOn (chartAt H α).continuousOn
  have hxU : x ∈ U := ⟨hx_source, hx_ball⟩
  have hUnhds : U ∈ 𝓝 x := hUopen.mem_nhds hxU
  have hEqOn : Set.EqOn (Φ t) Ψ U := by
    intro y hy
    obtain ⟨hy_source, hy_ball⟩ := hy
    exact hΦ_eq t ht y hy_source hy_ball
  have hEqEv : Φ t =ᶠ[𝓝 x] Ψ := Filter.eventuallyEq_of_mem hUnhds hEqOn
  have h_chart : ContMDiffAt I I ∞ (chartAt H α) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas α) hx_source
  have h_I : ContMDiffAt I 𝓘(ℝ, E) ∞ I ((chartAt H α) x) :=
    I.contMDiff.contMDiffAt
  have h_I_chart : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun y : M => I ((chartAt H α) y)) x :=
    h_I.comp x h_chart
  have h_flow_y : ContDiffAt ℝ ∞ (fun y : E => flow y t)
      (I ((chartAt H α) x)) := by
    have hmem : ((I ((chartAt H α) x), t) : E × ℝ) ∈
        (Metric.ball (I ((chartAt H α) α)) ρ) ×ˢ Set.Ioo (0 : ℝ) T :=
      ⟨hx_ball, ht⟩
    have hSopen : IsOpen
        ((Metric.ball (I ((chartAt H α) α)) ρ) ×ˢ Set.Ioo (0 : ℝ) T) :=
      Metric.isOpen_ball.prod isOpen_Ioo
    have h_uncurry_at : ContDiffAt ℝ ∞ (Function.uncurry flow)
        (I ((chartAt H α) x), t) :=
      hflow_smooth.contDiffAt (hSopen.mem_nhds hmem)
    have h_mk : ContDiffAt ℝ ∞ (fun y : E => (y, t))
        (I ((chartAt H α) x)) :=
      (contDiff_prodMk_left t).contDiffAt
    have h_comp : ContDiffAt ℝ ∞
        ((Function.uncurry flow) ∘ (fun y : E => (y, t)))
        (I ((chartAt H α) x)) :=
      ContDiffAt.comp (I ((chartAt H α) x)) h_uncurry_at h_mk
    exact h_comp
  have h_flow_y_M : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : E => flow y t)
      (I ((chartAt H α) x)) := h_flow_y.contMDiffAt
  have h_I_symm : ContMDiff 𝓘(ℝ, E) I ∞ (I.symm : E → H) := by
    rw [← contMDiffOn_univ, ← I.range_eq_univ]
    exact I.contMDiffOn_symm
  have h_chart_symm : ContMDiffAt I I ∞ (chartAt H α).symm
      (I.symm (flow (I ((chartAt H α) x)) t)) :=
    (contMDiffOn_chart_symm (I := I) (x := α)).contMDiffAt
      ((chartAt H α).open_target.mem_nhds hflow_in_target)
  have h_step1 : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun y : M => flow (I ((chartAt H α) y)) t) x :=
    h_flow_y_M.comp x h_I_chart
  have h_step2 : ContMDiffAt I I ∞
      (fun y : M => I.symm (flow (I ((chartAt H α) y)) t)) x :=
    h_I_symm.contMDiffAt.comp x h_step1
  have hΨ_smooth : ContMDiffAt I I ∞ Ψ x := h_chart_symm.comp x h_step2
  exact hΨ_smooth.congr_of_eventuallyEq hEqEv

end DifferentialGeometry.Analysis.ODE
end

section

namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
theorem time_dependent_vf_flow_smooth_in_space
    (T : ℝ) (Φ : ℝ → M → M)
    (hLocal : ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
      ContDiffOn ℝ ∞ (Function.uncurry flow)
        (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ y ∈ (chartAt H x).source,
        I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
        Φ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T,
        I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target)) :
    ∀ t : ℝ, 0 < t → t < T → ContMDiff I I ∞ (Φ t) := by
  intro t ht_pos ht_lt
  apply chart_glue_smooth_of_chart_local_smooth
  intro x
  obtain ⟨ρ, hρ_pos, flow, hflow_smooth, hΦ_eq, hflow_target⟩ := hLocal x
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht_pos, ht_lt⟩
  exact manifold_contMDiffAt_of_chart_smooth_flow
    (α := x) (T := T)
    (flow := flow) (ρ := ρ)
    (hflow_smooth := hflow_smooth) (Φ := Φ) (hΦ_eq := hΦ_eq)
    (ht := ht_mem)
    (hx_source := mem_chart_source H x)
    (hx_ball := Metric.mem_ball_self hρ_pos)
    (hflow_in_target := hflow_target t ht_mem)

end DifferentialGeometry.Analysis.ODE
end

open scoped Manifold Topology ContDiff

theorem time_dependent_vf_globalflow_diffeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {T : ℝ}
    {Φ Ψ : ℝ → M → M}
    (hΦ_smooth : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Φ t))
    (hΨ_smooth : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Ψ t))
    (hΨΦ : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Ψ s (Φ s x) = x)
    (hΦΨ : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Φ s (Ψ s x) = x) :
    ∀ t, 0 < t → t < T →
      ∃ d : Diffeomorph I I M M ∞,
        (∀ x, d x = Φ t x) ∧ (∀ x, d.symm x = Ψ t x) := by
  intro t ht htT
  have hmem : t ∈ Set.Ico (0 : ℝ) T := Set.mem_Ico.mpr ⟨le_of_lt ht, htT⟩
  let e : M ≃ M :=
    { toFun := Φ t
      invFun := Ψ t
      left_inv := fun x => hΨΦ t hmem x
      right_inv := fun x => hΦΨ t hmem x }
  exact ⟨⟨e, hΦ_smooth t ht htT, hΨ_smooth t ht htT⟩, fun x => rfl, fun x => rfl⟩

namespace DifferentialGeometry.Analysis.ODE

open Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ChartLocalPicardData.flow_initial_value
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    (hper : ChartLocalPicardData X α)
    (x : M) (hx : x ∈ hper.U) :
    (chartAt H α).symm (I.symm (hper.flow (I ((chartAt H α) x)) 0)) = x := by
  have hx_source : x ∈ (chartAt H α).source := by
    unfold ChartLocalPicardData.U at hx; exact hx.1
  have hx_closedBall : I ((chartAt H α) x) ∈
      Metric.closedBall (I ((chartAt H α) α)) hper.r := by
    unfold ChartLocalPicardData.U at hx
    exact Metric.ball_subset_closedBall hx.2
  obtain ⟨hinit, _⟩ := hper.flow_spec (I ((chartAt H α) x)) hx_closedBall
  rw [hinit, I.left_inv]
  exact (chartAt H α).left_inv hx_source

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem chart_coord_roundtrip
    (α x : M) (hx : x ∈ (chartAt H α).source) :
    (chartAt H α).symm (I.symm (I ((chartAt H α) x))) = x := by
  rw [I.left_inv]
  exact (chartAt H α).left_inv hx

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem ChartLocalPicardData.chart_coord_mem_closedBall
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    (hper : ChartLocalPicardData X α)
    (x : M) (hx : x ∈ hper.U) :
    I ((chartAt H α) x) ∈ Metric.closedBall (I ((chartAt H α) α)) hper.r := by
  unfold ChartLocalPicardData.U at hx
  exact Metric.ball_subset_closedBall hx.2

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem time_dependent_vf_flow_diffeomorph_on_closed_manifold
    (X : ℝ → ∀ x : M, TangentSpace I x)
    (hper : ∀ α : M, ChartLocalPicardData X α)
    (hperNeg : ∀ α : M, ChartLocalPicardData (fun t x => -(X t x)) α)
    (hLocalFwd : ∀ (Φ : ℝ → M → M) (T : ℝ), 0 < T →
      (∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
        ∀ s : ℝ, Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
        ContDiffOn ℝ ∞ (Function.uncurry flow)
          (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ y ∈ (chartAt H x).source,
          I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
          Φ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target))
    (hLocalRev : ∀ (Ψ : ℝ → M → M) (T : ℝ), 0 < T →
      (∀ x : M, ∃ α : M, x ∈ (hperNeg α).U ∧
        ∀ s : ℝ, Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ x : M, ∃ (ρ : ℝ) (_ : 0 < ρ) (flow : E → ℝ → E),
        ContDiffOn ℝ ∞ (Function.uncurry flow)
          (Metric.ball (I ((chartAt H x) x)) ρ ×ˢ Set.Ioo 0 T) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) T, ∀ y ∈ (chartAt H x).source,
          I ((chartAt H x) y) ∈ Metric.ball (I ((chartAt H x) x)) ρ →
          Ψ s y = (chartAt H x).symm (I.symm (flow (I ((chartAt H x) y)) s))) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) T,
          I.symm (flow (I ((chartAt H x) x)) t) ∈ (chartAt H x).target))
    (hBijPerChart : ∀ (Φ Ψ : ℝ → M → M),
      (∀ x, Φ 0 x = x) → (∀ x, Ψ 0 x = x) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Φ s x = (chartAt H α).symm
          (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) →
      (∀ x : M, ∃ α : M, ∀ s : ℝ,
        Ψ s x = (chartAt H α).symm
          (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s))) →
      ∀ α : M,
        ∃ S_α : ℝ, 0 < S_α ∧
          ∀ x ∈ (hper α).U ∩ (hperNeg α).U,
            ∀ s ∈ Set.Ico (0 : ℝ) S_α,
              Ψ s (Φ s x) = x ∧ Φ s (Ψ s x) = x) :
    ∃ T : ℝ, 0 < T ∧
      ∃ (Φ : ℝ → M → M),
        (∀ x, Φ 0 x = x) ∧
        (∀ x : M, ∃ α : M, ∀ s : ℝ,
          Φ s x = (chartAt H α).symm
            (I.symm ((hper α).flow (I ((chartAt H α) x)) s))) ∧
        ∀ t, 0 < t → t < T →
          ∃ d : Diffeomorph I I M M ∞, ∀ x, d x = Φ t x := by
  obtain ⟨T_fwd, hT_fwd_pos, _S_fwd, _hCover_fwd, Φ, hΦ_initial, hΦ_repr⟩ :=
    chart_local_picard_flow_selection X hper
  have hΦ_repr' : ∀ x : M, ∃ α : M, x ∈ (hper α).U ∧
      ∀ s : ℝ, Φ s x = (chartAt H α).symm
        (I.symm ((hper α).flow (I ((chartAt H α) x)) s)) := by
    intro x
    obtain ⟨α, _hαS, hxU, _hTle, hrepr⟩ := hΦ_repr x
    exact ⟨α, hxU, hrepr⟩
  have hΦ_repr_simple : ∀ x : M, ∃ α : M, ∀ s : ℝ,
      Φ s x = (chartAt H α).symm
        (I.symm ((hper α).flow (I ((chartAt H α) x)) s)) := by
    intro x; obtain ⟨α, _, hrepr⟩ := hΦ_repr' x; exact ⟨α, hrepr⟩
  obtain ⟨T_rev, hT_rev_pos, _S_rev, _hCover_rev, Ψ, hΨ_initial, hΨ_repr⟩ :=
    chart_local_picard_flow_selection (fun t x => -(X t x)) hperNeg
  have hΨ_repr' : ∀ x : M, ∃ α : M, x ∈ (hperNeg α).U ∧
      ∀ s : ℝ, Ψ s x = (chartAt H α).symm
        (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s)) := by
    intro x
    obtain ⟨α, _hαS, hxU, _hTle, hrepr⟩ := hΨ_repr x
    exact ⟨α, hxU, hrepr⟩
  have hΨ_repr_simple : ∀ x : M, ∃ α : M, ∀ s : ℝ,
      Ψ s x = (chartAt H α).symm
        (I.symm ((hperNeg α).flow (I ((chartAt H α) x)) s)) := by
    intro x; obtain ⟨α, _, hrepr⟩ := hΨ_repr' x; exact ⟨α, hrepr⟩
  have hLocalFwd_data := hLocalFwd Φ T_fwd hT_fwd_pos hΦ_repr'
  have hΦ_smooth : ∀ t : ℝ, 0 < t → t < T_fwd → ContMDiff I I ∞ (Φ t) :=
    time_dependent_vf_flow_smooth_in_space T_fwd Φ hLocalFwd_data
  have hLocalRev_data := hLocalRev Ψ T_rev hT_rev_pos hΨ_repr'
  have hΨ_smooth : ∀ t : ℝ, 0 < t → t < T_rev → ContMDiff I I ∞ (Ψ t) :=
    time_dependent_vf_flow_smooth_in_space
      T_rev Ψ hLocalRev_data
  have hBij := hBijPerChart Φ Ψ hΦ_initial hΨ_initial hΦ_repr_simple hΨ_repr_simple
  obtain ⟨T_bij, hT_bij_pos, hΨΦ_eq, hΦΨ_eq⟩ :=
    chart_cover_flow_bijective_two_sided_uniform_horizon
      X hper hperNeg Φ Ψ hBij
  set T : ℝ := min (min T_fwd T_rev) T_bij with hT_def
  have hT_pos : 0 < T := lt_min (lt_min hT_fwd_pos hT_rev_pos) hT_bij_pos
  have hΦ_smooth_T : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Φ t) := by
    intro t ht htT
    exact hΦ_smooth t ht (lt_of_lt_of_le htT (le_trans (min_le_left _ _)
      (min_le_left _ _)))
  have hΨ_smooth_T : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Ψ t) := by
    intro t ht htT
    exact hΨ_smooth t ht (lt_of_lt_of_le htT (le_trans (min_le_left _ _)
      (min_le_right _ _)))
  have hΨΦ : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Ψ s (Φ s x) = x := by
    intro s hs x
    exact hΨΦ_eq s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩ x
  have hΦΨ : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Φ s (Ψ s x) = x := by
    intro s hs x
    exact hΦΨ_eq s ⟨hs.1, lt_of_lt_of_le hs.2 (min_le_right _ _)⟩ x
  have hDiffeo := time_dependent_vf_globalflow_diffeomorph
    (I := I) hΦ_smooth_T hΨ_smooth_T hΨΦ hΦΨ
  refine ⟨T, hT_pos, Φ, hΦ_initial, hΦ_repr_simple, ?_⟩
  intro t ht htT
  obtain ⟨d, hd_fwd, _⟩ := hDiffeo t ht htT
  exact ⟨d, hd_fwd⟩

end DifferentialGeometry.Analysis.ODE
