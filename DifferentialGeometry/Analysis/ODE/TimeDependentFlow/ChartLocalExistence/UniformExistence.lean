module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Analysis.ODE.ExistUnique
public import DifferentialGeometry.Topology.Compactness.FiniteSubcover
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.ODE.Gronwall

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

noncomputable def ChartLocalPicardData.U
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

namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem time_dependent_vf_chart_local_picard_with_lipschitz
    (X : ℝ → ∀ x : M, TangentSpace I x) (α : M)
    (hCont :
      ContinuousOn (Function.uncurry (fun t x => X t x)) (Set.univ : Set (ℝ × M)))
    (hLip : ∃ L K r : ℝ, 0 < L ∧ 0 < r ∧ 0 ≤ K ∧
      ∀ t ∈ Set.Icc (0 : ℝ) L,
        LipschitzOnWith (Real.toNNReal K)
          (fun y : E => (X t ((chartAt H α).symm (I.symm y)) : E))
          (Metric.ball (I ((chartAt H α) α)) r)) :
    ∃ T : ℝ, 0 < T ∧ ∃ r' : ℝ, 0 < r' ∧
      ∃ flow : E → ℝ → E,
        (∀ y ∈ Metric.closedBall (I ((chartAt H α) α)) r',
          flow y 0 = y ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            HasDerivWithinAt (flow y)
              ((X t ((chartAt H α).symm (I.symm (flow y t)))) : E)
              (Set.Icc (0 : ℝ) T) t) := by
  obtain ⟨L, K, r, hL, hr, hK, hLipt⟩ := hLip
  set f : ℝ → E → E :=
    fun t y => (X t ((chartAt H α).symm (I.symm y)) : E) with hf_def
  set x₀ : E := I ((chartAt H α) α) with hx₀_def
  have hCont_at_centre : ContinuousOn (fun t : ℝ => f t x₀) (Set.Icc 0 L) := by
    have hsymm₁ : I.symm x₀ = (chartAt H α) α := by
      simp [hx₀_def]
    have hsymm₂ : (chartAt H α).symm (I.symm x₀) = α := by
      rw [hsymm₁]
      exact (chartAt H α).left_inv (mem_chart_source H α)
    have hrw : (fun t : ℝ => f t x₀) = fun t : ℝ => (X t α : E) := by
      funext t
      change X t ((chartAt H α).symm (I.symm x₀)) = X t α
      rw [hsymm₂]
    rw [hrw]
    have hCont' : Continuous (fun t : ℝ => X t α) := by
      have hpair : Continuous (fun t : ℝ => ((t, α) : ℝ × M)) := by fun_prop
      have hCont'' : Continuous (Function.uncurry fun t x => X t x) :=
        continuousOn_univ.mp hCont
      exact hCont''.comp hpair
    exact hCont'.continuousOn.mono (Set.subset_univ _)
  have hcompactL : IsCompact (Set.Icc (0 : ℝ) L) := isCompact_Icc
  have hnonemptyL : (Set.Icc (0 : ℝ) L).Nonempty := ⟨0, by simp [hL.le]⟩
  obtain ⟨Mctr, hMctr⟩ :
      ∃ Mctr : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) L, ‖f t x₀‖ ≤ Mctr := by
    have hbdd : Bornology.IsBounded ((fun t : ℝ => ‖f t x₀‖) '' Set.Icc 0 L) :=
      (hcompactL.image_of_continuousOn (hCont_at_centre.norm)).isBounded
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall 0
    refine ⟨C, fun t ht => ?_⟩
    have := hC (Set.mem_image_of_mem _ ht)
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using this
  set a : ℝ := r / 2 with ha_def
  have ha_pos : 0 < a := by rw [ha_def]; linarith
  set r' : ℝ := r / 4 with hr'_def
  have hr'_pos : 0 < r' := by rw [hr'_def]; linarith
  have hr'_lt_a : r' < a := by rw [hr'_def, ha_def]; linarith
  set Lbound : ℝ := max Mctr 0 + K * a + 1 with hLbound_def
  have hLbound_pos : 0 < Lbound := by
    have hKa : 0 ≤ K * a := mul_nonneg hK ha_pos.le
    have hM0 : 0 ≤ max Mctr 0 := le_max_right _ _
    rw [hLbound_def]; linarith
  set T : ℝ := min L ((a - r') / (Lbound + 1)) with hT_def
  have hT_pos : 0 < T := by
    have hLb1 : 0 < Lbound + 1 := by linarith
    have hdiff : 0 < a - r' := by linarith
    have hdiv : 0 < (a - r') / (Lbound + 1) := by positivity
    rw [hT_def]
    exact lt_min hL hdiv
  have hT_le_L : T ≤ L := min_le_left _ _
  set aN : NNReal := Real.toNNReal a
  set rN : NNReal := Real.toNNReal r'
  set LboundN : NNReal := Real.toNNReal Lbound
  set Kn : NNReal := Real.toNNReal K
  have haN : (aN : ℝ) = a := Real.coe_toNNReal _ ha_pos.le
  have hrN : (rN : ℝ) = r' := Real.coe_toNNReal _ hr'_pos.le
  have hLboundN : (LboundN : ℝ) = Lbound := Real.coe_toNNReal _ hLbound_pos.le
  have hLipt_closed :
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        LipschitzOnWith Kn (f t) (Metric.closedBall x₀ aN) := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans hT_le_L⟩
    have hLip_open : LipschitzOnWith Kn (f t) (Metric.ball x₀ r) :=
      hLipt t ht'
    refine hLip_open.mono (fun y hy => ?_)
    have hy_le : dist y x₀ ≤ a := by
      rw [Metric.mem_closedBall, haN] at hy
      exact hy
    have ha_lt_r : a < r := by rw [ha_def]; linarith
    exact Metric.mem_ball.mpr (lt_of_le_of_lt hy_le ha_lt_r)
  have hnorm_le :
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ Metric.closedBall x₀ aN,
        ‖f t y‖ ≤ Lbound := by
    intro t ht y hy
    have ht' : t ∈ Set.Icc (0 : ℝ) L := ⟨ht.1, ht.2.trans hT_le_L⟩
    have hy_open : y ∈ Metric.ball x₀ r := by
      have hy_le : dist y x₀ ≤ a := by
        rw [Metric.mem_closedBall, haN] at hy
        exact hy
      have ha_lt_r : a < r := by rw [ha_def]; linarith
      exact Metric.mem_ball.mpr (lt_of_le_of_lt hy_le ha_lt_r)
    have h_x₀_open : x₀ ∈ Metric.ball x₀ r := Metric.mem_ball_self hr
    have hLip := (hLipt t ht').dist_le_mul y hy_open x₀ h_x₀_open
    have hdist : dist y x₀ ≤ a := by
      rw [Metric.mem_closedBall, haN] at hy
      exact hy
    have hMctr_t : ‖f t x₀‖ ≤ max Mctr 0 :=
      le_trans (hMctr t ht') (le_max_left _ _)
    have hKKn_eq : (Kn : ℝ) = K := Real.coe_toNNReal _ hK
    calc ‖f t y‖
        ≤ ‖f t y - f t x₀‖ + ‖f t x₀‖ := norm_le_norm_sub_add _ _
      _ = dist (f t y) (f t x₀) + ‖f t x₀‖ := by rw [dist_eq_norm]
      _ ≤ (Kn : ℝ) * dist y x₀ + ‖f t x₀‖ := by
          gcongr
      _ ≤ K * a + max Mctr 0 := by
          rw [hKKn_eq]; gcongr
      _ ≤ Lbound := by rw [hLbound_def]; linarith
  have hcont_closed :
      ∀ y ∈ Metric.closedBall x₀ aN,
        ContinuousOn (fun t : ℝ => f t y) (Set.Icc 0 T) := by
    intro y _
    set z : M := (chartAt H α).symm (I.symm y) with hz_def
    have hrw : (fun t : ℝ => f t y) = fun t : ℝ => (X t z : E) := by
      funext t; rfl
    rw [hrw]
    have hCont' : Continuous (fun t : ℝ => X t z) := by
      have hpair : Continuous (fun t : ℝ => ((t, z) : ℝ × M)) := by fun_prop
      have hCont'' : Continuous (Function.uncurry fun t x => X t x) :=
        continuousOn_univ.mp hCont
      exact hCont''.comp hpair
    exact hCont'.continuousOn.mono (Set.subset_univ _)
  have hT0 : (0 : ℝ) ≤ T := hT_pos.le
  set t₀_set : Set.Icc (0 : ℝ) T := ⟨0, by simp [hT0]⟩
  have hmul_max :
      (LboundN : ℝ) * max (T - (t₀_set : ℝ)) ((t₀_set : ℝ) - 0) ≤ aN - rN := by
    have hLb1 : (0 : ℝ) < Lbound + 1 := by linarith
    have hT_le : T ≤ (a - r') / (Lbound + 1) := min_le_right _ _
    have hdiff : 0 ≤ a - r' := by linarith
    have hcore : Lbound * T ≤ a - r' := by
      calc Lbound * T
          ≤ Lbound * ((a - r') / (Lbound + 1)) := by
              have hLb_nn : 0 ≤ Lbound := hLbound_pos.le
              exact mul_le_mul_of_nonneg_left hT_le hLb_nn
        _ = (Lbound / (Lbound + 1)) * (a - r') := by ring
        _ ≤ 1 * (a - r') := by
              apply mul_le_mul_of_nonneg_right _ hdiff
              rw [div_le_one hLb1]; linarith
        _ = a - r' := one_mul _
    have ht₀_val : (t₀_set : ℝ) = 0 := rfl
    have hmax_eq : max (T - (t₀_set : ℝ)) ((t₀_set : ℝ) - 0) = T := by
      rw [ht₀_val]; simp [hT0]
    rw [hmax_eq]
    have : (aN - rN : ℝ) = a - r' := by
      push_cast [haN, hrN]; ring
    calc (LboundN : ℝ) * T = Lbound * T := by rw [hLboundN]
      _ ≤ a - r' := hcore
      _ = ((aN : ℝ) - (rN : ℝ)) := by rw [this]
  have hPL :
      IsPicardLindelof f (tmin := 0) (tmax := T) t₀_set x₀ aN rN LboundN Kn := by
    refine
      { lipschitzOnWith := ?_
        continuousOn := ?_
        norm_le := ?_
        mul_max_le := ?_ }
    · intro t ht; exact hLipt_closed t ht
    · intro y hy; exact hcont_closed y hy
    · intro t ht y hy
      have hLb := hnorm_le t ht y hy
      have : (LboundN : ℝ) = Lbound := hLboundN
      rw [this]; exact hLb
    · exact hmul_max
  obtain ⟨flow, hflow⟩ :=
    hPL.exists_forall_mem_closedBall_eq_forall_mem_Icc_hasDerivWithinAt
  refine ⟨T, hT_pos, r', hr'_pos, flow, ?_⟩
  intro y hy
  have hy' : y ∈ Metric.closedBall x₀ rN := by
    rw [Metric.mem_closedBall] at hy ⊢
    rw [hrN]; exact hy
  obtain ⟨h_initial, h_flow⟩ := hflow y hy'
  refine ⟨?_, ?_⟩
  · have : flow y (t₀_set : ℝ) = y := h_initial
    simpa [t₀_set] using this
  · intro t ht
    have hd := h_flow t ht
    exact hd
end DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Analysis.ODE

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_alpha_coord_gronwall_uniqueness
    (X : ℝ → ∀ x : M, TangentSpace I x) (α₁ : M)
    (T r r' : ℝ) (K : NNReal) (hr_lt_r' : r < r')
    (u v : ℝ → E)
    (hLip : ∀ t ∈ Set.Ico (0 : ℝ) T,
      LipschitzOnWith K
        (fun y : E => (X t ((chartAt H α₁).symm (I.symm y)) : E))
        (Metric.ball (I ((chartAt H α₁) α₁)) r'))
    (hu_cont : ContinuousOn u (Set.Icc (0 : ℝ) T))
    (hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) T))
    (hu_ode : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt u
        ((X t ((chartAt H α₁).symm (I.symm (u t)))) : E)
        (Set.Ici t) t)
    (hv_ode : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt v
        ((X t ((chartAt H α₁).symm (I.symm (v t)))) : E)
        (Set.Ici t) t)
    (hu_ball : ∀ t ∈ Set.Ico (0 : ℝ) T,
      u t ∈ Metric.closedBall (I ((chartAt H α₁) α₁)) r)
    (hv_ball : ∀ t ∈ Set.Ico (0 : ℝ) T,
      v t ∈ Metric.closedBall (I ((chartAt H α₁) α₁)) r)
    (heq0 : u 0 = v 0) :
    Set.EqOn u v (Set.Icc (0 : ℝ) T) := by
  set f : ℝ → E → E :=
    fun t y => (X t ((chartAt H α₁).symm (I.symm y)) : E) with hf_def
  set s : ℝ → Set E := fun _ => Metric.ball (I ((chartAt H α₁) α₁)) r' with hs_def
  have hv_lip : ∀ t ∈ Set.Ico (0 : ℝ) T, LipschitzOnWith K (f t) (s t) := by
    intro t ht
    exact hLip t ht
  have hf_u : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt u (f t (u t)) (Set.Ici t) t := by
    intro t ht
    exact hu_ode t ht
  have hf_v : ∀ t ∈ Set.Ico (0 : ℝ) T,
      HasDerivWithinAt v (f t (v t)) (Set.Ici t) t := by
    intro t ht
    exact hv_ode t ht
  have hus : ∀ t ∈ Set.Ico (0 : ℝ) T, u t ∈ s t := by
    intro t ht
    have h := hu_ball t ht
    rw [Metric.mem_closedBall] at h
    rw [hs_def]
    exact Metric.mem_ball.mpr (lt_of_le_of_lt h hr_lt_r')
  have hvs : ∀ t ∈ Set.Ico (0 : ℝ) T, v t ∈ s t := by
    intro t ht
    have h := hv_ball t ht
    rw [Metric.mem_closedBall] at h
    rw [hs_def]
    exact Metric.mem_ball.mpr (lt_of_le_of_lt h hr_lt_r')
  exact ODE_solution_unique_of_mem_Icc_right
    (v := f) (s := s) (K := K)
    hv_lip hu_cont hf_u hus hv_cont hf_v hvs heq0

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_cover_flow_unique_on_overlap_chart_alpha_coord
    (X : ℝ → ∀ x : M, TangentSpace I x) (α₁ α₂ : M)
    (hper₁ : ChartLocalPicardData X α₁) (hper₂ : ChartLocalPicardData X α₂)
    (S r r' : ℝ) (K : NNReal) (hr_lt_r' : r < r')
    (hS_le₁ : S ≤ hper₁.T)
    (x : M) (hx₁ : x ∈ hper₁.U) (hx₂ : x ∈ hper₂.U)
    (hLip : ∀ t ∈ Set.Ico (0 : ℝ) S,
      LipschitzOnWith K
        (fun y : E => (X t ((chartAt H α₁).symm (I.symm y)) : E))
        (Metric.ball (I ((chartAt H α₁) α₁)) r'))
    (hu1_ball : ∀ t ∈ Set.Ico (0 : ℝ) S,
      (hper₁).flow (I ((chartAt H α₁) x)) t ∈
        Metric.closedBall (I ((chartAt H α₁) α₁)) r)
    (hu2_ball : ∀ t ∈ Set.Ico (0 : ℝ) S,
      I ((chartAt H α₁) ((chartAt H α₂).symm
        (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))) ∈
        Metric.closedBall (I ((chartAt H α₁) α₁)) r)
    (hu2_cont : ContinuousOn
      (fun t : ℝ => I ((chartAt H α₁) ((chartAt H α₂).symm
        (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))))
      (Set.Icc (0 : ℝ) S))
    (hu2_ode : ∀ t ∈ Set.Ico (0 : ℝ) S,
      HasDerivWithinAt
        (fun s : ℝ => I ((chartAt H α₁) ((chartAt H α₂).symm
          (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))))
        ((X t ((chartAt H α₁).symm (I.symm
          (I ((chartAt H α₁) ((chartAt H α₂).symm
            (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))))))) : E)
        (Set.Ici t) t)
    (hx_α₂_pullback_eq_x :
      (chartAt H α₂).symm (I.symm (I ((chartAt H α₂) x))) = x)
    (hα₂_in_α₁_source : ∀ s ∈ Set.Icc (0 : ℝ) S,
      (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
        ∈ (chartAt H α₁).source) :
    ∀ s ∈ Set.Icc (0 : ℝ) S,
      (chartAt H α₁).symm (I.symm ((hper₁).flow (I ((chartAt H α₁) x)) s))
        = (chartAt H α₂).symm
          (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)) := by
  classical
  set u₁ : ℝ → E := fun s => (hper₁).flow (I ((chartAt H α₁) x)) s with hu₁_def
  set u₂ : ℝ → E := fun s => I ((chartAt H α₁) ((chartAt H α₂).symm
    (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))) with hu₂_def
  have hxChart₁_closedBall_r₁ : I ((chartAt H α₁) x) ∈
      Metric.closedBall (I ((chartAt H α₁) α₁)) hper₁.r := by
    unfold ChartLocalPicardData.U at hx₁
    have h : (chartAt H α₁) x ∈
        I ⁻¹' Metric.ball (I ((chartAt H α₁) α₁)) hper₁.r := hx₁.2
    exact Metric.ball_subset_closedBall h
  obtain ⟨hflow₁_initial, hu₁_ode_full⟩ :=
    (hper₁).flow_spec (I ((chartAt H α₁) x)) hxChart₁_closedBall_r₁
  have hu₁_initial : u₁ 0 = I ((chartAt H α₁) x) := hflow₁_initial
  have hxChart₂_closedBall_r₂ : I ((chartAt H α₂) x) ∈
      Metric.closedBall (I ((chartAt H α₂) α₂)) hper₂.r := by
    unfold ChartLocalPicardData.U at hx₂
    have h : (chartAt H α₂) x ∈
        I ⁻¹' Metric.ball (I ((chartAt H α₂) α₂)) hper₂.r := hx₂.2
    exact Metric.ball_subset_closedBall h
  obtain ⟨hflow₂_initial, _⟩ :=
    (hper₂).flow_spec (I ((chartAt H α₂) x)) hxChart₂_closedBall_r₂
  have hu₂_initial : u₂ 0 = I ((chartAt H α₁) x) := by
    change I ((chartAt H α₁) ((chartAt H α₂).symm
      (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) 0)))) = I ((chartAt H α₁) x)
    rw [hflow₂_initial, hx_α₂_pullback_eq_x]
  have heq0 : u₁ 0 = u₂ 0 := by rw [hu₁_initial, hu₂_initial]
  have hu₁_cont_full : ContinuousOn u₁ (Set.Icc (0 : ℝ) hper₁.T) := by
    intro t ht
    have hderiv := hu₁_ode_full t ht
    exact hderiv.continuousWithinAt
  have hu₁_cont : ContinuousOn u₁ (Set.Icc (0 : ℝ) S) :=
    hu₁_cont_full.mono (Set.Icc_subset_Icc le_rfl hS_le₁)
  have hu₁_ode : ∀ t ∈ Set.Ico (0 : ℝ) S,
      HasDerivWithinAt u₁
        ((X t ((chartAt H α₁).symm (I.symm (u₁ t)))) : E)
        (Set.Ici t) t := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) hper₁.T :=
      ⟨ht.1, ht.2.le.trans hS_le₁⟩
    have hderiv := hu₁_ode_full t ht'
    have hderiv_inter : HasDerivWithinAt u₁
        ((X t ((chartAt H α₁).symm (I.symm (u₁ t)))) : E)
        (Set.Ici t ∩ Set.Icc 0 hper₁.T) t :=
      hderiv.mono Set.inter_subset_right
    have ht_lt : t < hper₁.T := lt_of_lt_of_le ht.2 hS_le₁
    have ht_ge : (0 : ℝ) ≤ t := ht.1
    have h_nhdsWithin :
        Set.Ici t ∩ Set.Icc 0 hper₁.T ∈ nhdsWithin t (Set.Ici t) := by
      have h_subset : Set.Ico t hper₁.T ⊆ Set.Ici t ∩ Set.Icc 0 hper₁.T := by
        intro s hs
        refine ⟨hs.1, ?_⟩
        refine ⟨le_trans ht_ge hs.1, hs.2.le⟩
      have h_mem_open : Set.Ico t hper₁.T ∈ nhdsWithin t (Set.Ici t) := by
        rw [mem_nhdsWithin]
        refine ⟨Set.Iio hper₁.T, isOpen_Iio, ht_lt, ?_⟩
        intro s hs
        exact ⟨hs.2, hs.1⟩
      exact Filter.mem_of_superset h_mem_open h_subset
    exact hderiv_inter.mono_of_mem_nhdsWithin h_nhdsWithin
  have hEqOn : Set.EqOn u₁ u₂ (Set.Icc (0 : ℝ) S) :=
    chart_alpha_coord_gronwall_uniqueness (M := M) (I := I) (E := E)
      X α₁ S r r' K hr_lt_r' u₁ u₂
      hLip hu₁_cont hu2_cont hu₁_ode hu2_ode hu1_ball hu2_ball heq0
  intro s hs
  have hEq := hEqOn hs
  have hEq' : (hper₁).flow (I ((chartAt H α₁) x)) s
      = I ((chartAt H α₁) ((chartAt H α₂).symm
        (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))) := by
    have := hEq
    rw [hu₁_def, hu₂_def] at this
    exact this
  change (chartAt H α₁).symm (I.symm ((hper₁).flow (I ((chartAt H α₁) x)) s))
    = (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
  rw [hEq']
  rw [I.left_inv]
  have hmem : (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
      ∈ (chartAt H α₁).source := hα₂_in_α₁_source s hs
  exact (chartAt H α₁).left_inv hmem

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_overlap_alpha_in_alpha_source_short_time
    (X : ℝ → ∀ x : M, TangentSpace I x) (α₁ α₂ : M)
    (hper₂ : ChartLocalPicardData X α₂)
    (x : M) (hx₁ : x ∈ (chartAt H α₁).source) (hx₂ : x ∈ hper₂.U) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ S₀ ≤ hper₂.T ∧
      ∀ s ∈ Set.Icc (0 : ℝ) S₀,
        (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
          ∈ (chartAt H α₁).source := by
  classical
  set y₂ : E := I ((chartAt H α₂) x) with hy₂_def
  have hx₂_source : x ∈ (chartAt H α₂).source := by
    unfold ChartLocalPicardData.U at hx₂
    exact hx₂.1
  have hy₂_closedBall : y₂ ∈
      Metric.closedBall (I ((chartAt H α₂) α₂)) hper₂.r := by
    unfold ChartLocalPicardData.U at hx₂
    have h : (chartAt H α₂) x ∈
        I ⁻¹' Metric.ball (I ((chartAt H α₂) α₂)) hper₂.r := hx₂.2
    exact Metric.ball_subset_closedBall h
  set u₂ : ℝ → E := fun s => (hper₂).flow y₂ s with hu₂_def
  obtain ⟨hflow₂_initial, hflow₂_ode⟩ := (hper₂).flow_spec y₂ hy₂_closedBall
  have hu₂_initial : u₂ 0 = y₂ := hflow₂_initial
  have hu₂_cont : ContinuousOn u₂ (Set.Icc (0 : ℝ) hper₂.T) := by
    intro t ht
    exact (hflow₂_ode t ht).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) hper₂.T :=
    ⟨le_rfl, (hper₂).T_pos.le⟩
  have hu₂_cont0 : ContinuousWithinAt u₂ (Set.Icc (0 : ℝ) hper₂.T) 0 :=
    hu₂_cont 0 h0_mem
  have hIsymm_cont : Continuous (I.symm : E → H) := I.continuous_invFun
  have hIsymm_at0 : I.symm (u₂ 0) = (chartAt H α₂) x := by
    rw [hu₂_initial, hy₂_def, I.left_inv]
  have hChart2_target : (chartAt H α₂) x ∈ (chartAt H α₂).target :=
    (chartAt H α₂).map_source hx₂_source
  have hChart2_target_open : IsOpen (chartAt H α₂).target :=
    (chartAt H α₂).open_target
  set γ₂ : ℝ → M := fun s =>
    (chartAt H α₂).symm (I.symm (u₂ s)) with hγ₂_def
  have hγ₂_initial : γ₂ 0 = x := by
    change (chartAt H α₂).symm (I.symm (u₂ 0)) = x
    rw [hIsymm_at0]
    exact (chartAt H α₂).left_inv hx₂_source
  have hγ₂_cont0 : ContinuousWithinAt γ₂ (Set.Icc (0 : ℝ) hper₂.T) 0 := by
    have h1 : ContinuousWithinAt (fun s => I.symm (u₂ s))
        (Set.Icc (0 : ℝ) hper₂.T) 0 := by
      exact hIsymm_cont.continuousAt.comp_continuousWithinAt hu₂_cont0
    have h_at0_target : (fun s => I.symm (u₂ s)) 0 ∈ (chartAt H α₂).target := by
      change I.symm (u₂ 0) ∈ (chartAt H α₂).target
      rw [hIsymm_at0]; exact hChart2_target
    have h_chart2symm_cont : ContinuousAt (chartAt H α₂).symm (I.symm (u₂ 0)) := by
      rw [hIsymm_at0]
      exact ((chartAt H α₂).continuousAt_symm hChart2_target)
    have hcomp : ContinuousWithinAt
        ((chartAt H α₂).symm ∘ (fun s => I.symm (u₂ s)))
        (Set.Icc (0 : ℝ) hper₂.T) 0 :=
      ContinuousAt.comp_continuousWithinAt
        (g := (chartAt H α₂).symm)
        (f := fun s => I.symm (u₂ s))
        h_chart2symm_cont h1
    exact hcomp
  have hChart1_source_open : IsOpen (chartAt H α₁).source :=
    (chartAt H α₁).open_source
  have hγ₂_initial_mem : γ₂ 0 ∈ (chartAt H α₁).source := by
    rw [hγ₂_initial]; exact hx₁
  have hpreim : γ₂ ⁻¹' (chartAt H α₁).source ∈
      nhdsWithin (0 : ℝ) (Set.Icc (0 : ℝ) hper₂.T) := by
    apply hγ₂_cont0
    exact hChart1_source_open.mem_nhds hγ₂_initial_mem
  rw [mem_nhdsWithin] at hpreim
  obtain ⟨V, hV_open, hV_mem, hV_subset⟩ := hpreim
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hV_open 0 hV_mem
  set S₀ : ℝ := min (ε / 2) hper₂.T with hS₀_def
  have hS₀_pos : 0 < S₀ := by
    apply lt_min
    · linarith
    · exact (hper₂).T_pos
  have hS₀_le_T : S₀ ≤ hper₂.T := min_le_right _ _
  have hS₀_lt_ε : S₀ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨S₀, hS₀_pos, hS₀_le_T, ?_⟩
  intro s hs
  have hs_in_Icc : s ∈ Set.Icc (0 : ℝ) hper₂.T :=
    ⟨hs.1, hs.2.trans hS₀_le_T⟩
  have hs_in_ε : s ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 hS₀_lt_ε
  have hs_in_V : s ∈ V := hε_ball hs_in_ε
  have : s ∈ γ₂ ⁻¹' (chartAt H α₁).source := hV_subset ⟨hs_in_V, hs_in_Icc⟩
  exact this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem chart_overlap_chart_alpha_coord_ode
    (X : ℝ → ∀ x : M, TangentSpace I x) (α₁ α₂ : M)
    (hper₂ : ChartLocalPicardData X α₂)
    (S : ℝ) (hS_le₂ : S ≤ hper₂.T)
    (x : M) (hx₂ : x ∈ hper₂.U)
    (hcompat : ∀ t ∈ Set.Ico (0 : ℝ) S,
      ∃ L : E →L[ℝ] E,
        HasFDerivAt
          (fun y : E =>
            I ((chartAt H α₁) ((chartAt H α₂).symm (I.symm y))))
          L
          ((hper₂).flow (I ((chartAt H α₂) x)) t) ∧
        L (X t ((chartAt H α₂).symm
            (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t))) : E)
          = (X t ((chartAt H α₂).symm
            (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t))) : E))
    (hα₂_in_α₁_source : ∀ s ∈ Set.Ico (0 : ℝ) S,
      (chartAt H α₂).symm (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s))
        ∈ (chartAt H α₁).source) :
    ∀ t ∈ Set.Ico (0 : ℝ) S,
      HasDerivWithinAt
        (fun s : ℝ => I ((chartAt H α₁) ((chartAt H α₂).symm
          (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))))
        ((X t ((chartAt H α₁).symm (I.symm
          (I ((chartAt H α₁) ((chartAt H α₂).symm
            (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))))))) : E)
        (Set.Ici t) t := by
  classical
  set y₂ : E := I ((chartAt H α₂) x) with hy₂_def
  set u₂ : ℝ → E := fun s => (hper₂).flow y₂ s with hu₂_def
  set g : E → E := fun y =>
    I ((chartAt H α₁) ((chartAt H α₂).symm (I.symm y))) with hg_def
  have hy₂_closedBall : y₂ ∈
      Metric.closedBall (I ((chartAt H α₂) α₂)) hper₂.r := by
    unfold ChartLocalPicardData.U at hx₂
    have h : (chartAt H α₂) x ∈
        I ⁻¹' Metric.ball (I ((chartAt H α₂) α₂)) hper₂.r := hx₂.2
    exact Metric.ball_subset_closedBall h
  obtain ⟨_hflow₂_initial, hflow₂_ode⟩ := (hper₂).flow_spec y₂ hy₂_closedBall
  intro t ht
  have ht_T : t ∈ Set.Icc (0 : ℝ) hper₂.T :=
    ⟨ht.1, ht.2.le.trans hS_le₂⟩
  have hu₂_deriv : HasDerivWithinAt u₂
      ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E)
      (Set.Icc (0 : ℝ) hper₂.T) t :=
    hflow₂_ode t ht_T
  have ht_lt_T : t < hper₂.T := lt_of_lt_of_le ht.2 hS_le₂
  have ht_ge : (0 : ℝ) ≤ t := ht.1
  have h_nhdsWithin_T :
      Set.Ici t ∩ Set.Icc 0 hper₂.T ∈ nhdsWithin t (Set.Ici t) := by
    have h_subset : Set.Ico t hper₂.T ⊆ Set.Ici t ∩ Set.Icc 0 hper₂.T := by
      intro s hs
      refine ⟨hs.1, ?_⟩
      refine ⟨le_trans ht_ge hs.1, hs.2.le⟩
    have h_mem_open : Set.Ico t hper₂.T ∈ nhdsWithin t (Set.Ici t) := by
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio hper₂.T, isOpen_Iio, ht_lt_T, ?_⟩
      intro s hs
      exact ⟨hs.2, hs.1⟩
    exact Filter.mem_of_superset h_mem_open h_subset
  have hu₂_deriv_inter : HasDerivWithinAt u₂
      ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E)
      (Set.Ici t ∩ Set.Icc 0 hper₂.T) t :=
    hu₂_deriv.mono Set.inter_subset_right
  have hu₂_deriv_Ici : HasDerivWithinAt u₂
      ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E)
      (Set.Ici t) t :=
    hu₂_deriv_inter.mono_of_mem_nhdsWithin h_nhdsWithin_T
  obtain ⟨L_t, hL_t_deriv, hL_t_fix⟩ := hcompat t ht
  have h_chain : HasDerivWithinAt (g ∘ u₂)
      (L_t ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E))
      (Set.Ici t) t := by
    have : HasDerivWithinAt (g ∘ u₂)
        (L_t ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E))
        (Set.Ici t) t := hL_t_deriv.comp_hasDerivWithinAt t hu₂_deriv_Ici
    exact this
  have h_chain' : HasDerivWithinAt (g ∘ u₂)
      ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E)
      (Set.Ici t) t := by
    rw [hL_t_fix] at h_chain
    exact h_chain
  have hI_li : I.symm (I ((chartAt H α₁) ((chartAt H α₂).symm (I.symm (u₂ t)))))
      = (chartAt H α₁) ((chartAt H α₂).symm (I.symm (u₂ t))) :=
    I.left_inv _
  have hChart1_li : (chartAt H α₁).symm
      ((chartAt H α₁) ((chartAt H α₂).symm (I.symm (u₂ t))))
      = (chartAt H α₂).symm (I.symm (u₂ t)) :=
    (chartAt H α₁).left_inv (hα₂_in_α₁_source t ht)
  have h_rhs_eq :
      ((X t ((chartAt H α₁).symm (I.symm
        (I ((chartAt H α₁) ((chartAt H α₂).symm
          (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) t)))))))) : E)
      = ((X t ((chartAt H α₂).symm (I.symm (u₂ t)))) : E) := by
    have : (chartAt H α₁).symm (I.symm
        (I ((chartAt H α₁) ((chartAt H α₂).symm (I.symm (u₂ t))))))
        = (chartAt H α₂).symm (I.symm (u₂ t)) := by
      rw [hI_li, hChart1_li]
    rw [hu₂_def]
    rw [this]
  have h_lhs_eq :
      (fun s : ℝ => I ((chartAt H α₁) ((chartAt H α₂).symm
        (I.symm ((hper₂).flow (I ((chartAt H α₂) x)) s)))))
      = g ∘ u₂ := by
    funext s
    rfl
  rw [h_lhs_eq, h_rhs_eq]
  exact h_chain'

end DifferentialGeometry.Analysis.ODE
