module

public import Mathlib.Topology.Order.IntermediateValue
public import DifferentialGeometry.Topology.Manifold.LocalExtrema
public import DifferentialGeometry.Topology.Order.LocalExtrema
public import DifferentialGeometry.Topology.Manifold.OneManifold.GraphAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology

variable {E HM : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

theorem mem_closure_pos_of_nonzero_mfderiv [I.Boundaryless] {h : M → ℝ} {x : M}
    (hh : mfderiv I 𝓘(ℝ, ℝ) h x ≠ 0) : x ∈ closure {y | h x < h y} := by
  by_contra hx
  have hmax : IsLocalMax h x := by
    by_contra hnot
    exact hx (not_isLocalMax_iff_mem_closure_gt.mp hnot)
  have h0 := hmax.mvfderiv_eq_zero (I := I) (BoundarylessManifold.isInteriorPoint (I := I))
  apply hh
  ext v
  have := congrArg (fun L => L v) h0
  change mvfderiv I h x v = 0 at this
  unfold mvfderiv at this
  exact this

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.Ehresmann

open DifferentialGeometry.Topology

section ArcEndChart

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Type*} {Bs : Set H}

theorem exists_arc_end_chart (At : GraphAtlas1 ι Bs) (R : ι → Set H)
    (hRo : ∀ i, IsOpen (R i)) (hRc : Bs ⊆ ⋃ i, R i)
    (hRp : ∀ i, R i ∩ Bs ⊆ At.param i '' At.dom i)
    {γ : ℝ → H} (hγc : ContinuousOn γ (Icc 0 1)) (hinj : InjOn γ (Icc 0 1))
    {T : Set H} (hT : γ '' Icc 0 1 ⊆ T) (hTB : T ⊆ Bs)
    (hiso : ∃ N : Set H, IsOpen N ∧ γ 0 ∈ N ∧ T ∩ N ⊆ γ '' Icc 0 1)
    {E' : Set H} (hE' : IsClosed E') (hyE : γ 0 ∉ E') :
    ∃ (i : ι) (σ ε : ℝ) (V : Set H), (σ = 1 ∨ σ = -1) ∧ 0 < ε ∧
      Icc (At.coord i (γ 0) - ε) (At.coord i (γ 0) + ε) ⊆ At.dom i ∧ IsOpen V ∧
      V ∩ Bs = At.param i '' Ioo (At.coord i (γ 0) - ε) (At.coord i (γ 0) + ε) ∧
      V ∩ Bs ⊆ R i ∧ V ∩ E' = ∅ ∧ γ 0 ∈ V ∧
      ∀ b ∈ Ioo (At.coord i (γ 0) - ε) (At.coord i (γ 0) + ε),
        (At.param i b ∈ T ↔ 0 ≤ σ * (b - At.coord i (γ 0))) := by
  have hy0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hyT : γ 0 ∈ T := hT ⟨0, hy0, rfl⟩
  have hyB : γ 0 ∈ Bs := hTB hyT
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hRc hyB)
  obtain ⟨a₀, ha₀, hya⟩ := hRp i ⟨hi, hyB⟩
  have hκy : At.coord i (γ 0) = a₀ := by
    rw [← hya]
    exact At.coord_param i a₀ ha₀
  obtain ⟨Vi, hVi, hViB⟩ := At.piece_relOpen i
  have hyVi : γ 0 ∈ Vi := by
    have : γ 0 ∈ Vi ∩ Bs := by
      rw [hViB]
      exact ⟨a₀, ha₀, hya⟩
    exact this.1
  obtain ⟨N, hN, hyN, hTN⟩ := hiso
  set W₁ : Set H := Vi ∩ R i ∩ N with hW₁
  have hW₁o : IsOpen W₁ := (hVi.inter (hRo i)).inter hN
  have hyW₁ : γ 0 ∈ W₁ := ⟨⟨hyVi, hi⟩, hyN⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW₁o _ hyW₁
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hγc 0 hy0) r hr
  set δ₀ : ℝ := min (δ / 2) (1 / 2) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  have hδ₀1 : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hsub : Icc 0 δ₀ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
  have hW : ∀ t ∈ Icc 0 δ₀, γ t ∈ W₁ := by
    intro t ht
    apply hball
    rw [Metric.mem_ball]
    refine hδc (hsub ht) ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2, min_le_left (δ / 2) (1 / 2)]
  set κ := At.coord i with hκ
  set a : ℝ → ℝ := fun t => κ (γ t) with ha
  have hpar : ∀ t ∈ Icc 0 δ₀, γ t = At.param i (a t) ∧ a t ∈ At.dom i := by
    intro t ht
    have hγt : γ t ∈ Vi ∩ Bs := ⟨(hW t ht).1.1, hTB (hT ⟨t, hsub ht, rfl⟩)⟩
    obtain ⟨b, hb, hbt⟩ : γ t ∈ At.param i '' At.dom i := hViB ▸ hγt
    have hab : a t = b := by
      change κ (γ t) = b
      rw [← hbt]
      exact At.coord_param i b hb
    rw [hab]
    exact ⟨hbt.symm, hb⟩
  have hac : ContinuousOn a (Icc 0 δ₀) := κ.continuous.comp_continuousOn (hγc.mono hsub)
  have hainj : InjOn a (Icc 0 δ₀) := by
    intro t ht t' ht' h
    apply hinj (hsub ht) (hsub ht')
    rw [(hpar t ht).1, (hpar t' ht').1, h]
  have hκ0 : a 0 = a₀ := hκy
  obtain ⟨σ, hσ, hmono⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      StrictMonoOn (fun t => σ * (a t - a₀)) (Icc 0 δ₀) := by
    rcases hac.strictMonoOn_of_injOn_Icc' hδ₀pos.le hainj with h | h
    · refine ⟨1, Or.inl rfl, fun s hs t ht hst => ?_⟩
      have := h hs ht hst
      simpa using this
    · refine ⟨-1, Or.inr rfl, fun s hs t ht hst => ?_⟩
      have := h hs ht hst
      simp only [neg_mul, one_mul, neg_lt_neg_iff]
      linarith
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσabs : ∀ x : ℝ, |σ * x| = |x| := by
    intro x
    rcases hσ with h | h <;> rw [h] <;> simp
  set c : ℝ → ℝ := fun t => σ * (a t - a₀) with hc
  have hc0 : c 0 = 0 := by simp [hc, hκ0]
  have hcδ : 0 < c δ₀ := by
    have := hmono (left_mem_Icc.mpr hδ₀pos.le) (right_mem_Icc.mpr hδ₀pos.le) hδ₀pos
    rwa [hc0] at this
  have hcc : ContinuousOn c (Icc 0 δ₀) :=
    (continuousOn_const.mul (hac.sub continuousOn_const))
  have hivt := intermediate_value_Icc hδ₀pos.le hcc
  set W₃ : Set H := E'ᶜ ∩ (γ '' Icc δ₀ 1)ᶜ ∩ N ∩ R i with hW₃
  have hcmp : IsCompact (γ '' Icc δ₀ 1) :=
    isCompact_Icc.image_of_continuousOn (hγc.mono (Icc_subset_Icc_left hδ₀pos.le))
  have hW₃o : IsOpen W₃ :=
    ((hE'.isOpen_compl.inter hcmp.isClosed.isOpen_compl).inter hN).inter (hRo i)
  have hyW₃ : γ 0 ∈ W₃ := by
    refine ⟨⟨⟨hyE, ?_⟩, hyN⟩, hi⟩
    rintro ⟨t, ht, hty⟩
    have := hinj ⟨hδ₀pos.le.trans ht.1, ht.2⟩ hy0 hty
    linarith [ht.1]
  have hdomo := At.isOpen_dom i
  have hcont : ContinuousAt (At.param i) a₀ :=
    (At.continuousOn_param i).continuousAt (hdomo.mem_nhds ha₀)
  have hev : ∀ᶠ b in 𝓝 a₀, At.param i b ∈ W₃ ∧ b ∈ At.dom i :=
    (hcont.eventually (hW₃o.mem_nhds (by rw [hya]; exact hyW₃))).and (hdomo.mem_nhds ha₀)
  obtain ⟨ε₂, hε₂, hε₂h⟩ := Metric.eventually_nhds_iff.mp hev
  set ε : ℝ := min (ε₂ / 2) (c δ₀) with hε
  have hεpos : 0 < ε := lt_min (by linarith) hcδ
  have hεc : ε ≤ c δ₀ := min_le_right _ _
  have hεε₂ : ε ≤ ε₂ / 2 := min_le_left _ _
  have hIcc : Icc (a₀ - ε) (a₀ + ε) ⊆ At.dom i := by
    intro b hb
    refine (hε₂h ?_).2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  have hIoo : Ioo (a₀ - ε) (a₀ + ε) ⊆ At.dom i := Ioo_subset_Icc_self.trans hIcc
  have hparW : ∀ b ∈ Ioo (a₀ - ε) (a₀ + ε), At.param i b ∈ W₃ := by
    intro b hb
    refine (hε₂h ?_).1
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hb.1, hb.2]
  obtain ⟨V₀, hV₀, hV₀B⟩ := At.image_relOpen isOpen_Ioo hIoo
  have hIooa : a₀ ∈ Ioo (a₀ - ε) (a₀ + ε) := ⟨by linarith, by linarith⟩
  have hκy' : At.coord i (γ 0) = a₀ := hκy
  refine ⟨i, σ, ε, V₀ ∩ W₃, hσ, hεpos, ?_, hV₀.inter hW₃o, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [hκy']
  · exact hIcc
  · rw [inter_assoc, inter_comm W₃, ← inter_assoc, hV₀B]
    ext z
    constructor
    · exact fun hz => hz.1
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, hparW b hb⟩
  · intro z hz
    exact hz.1.2.2
  · exact eq_empty_iff_forall_notMem.mpr fun z hz => hz.1.2.1.1.1 hz.2
  · have : At.param i a₀ ∈ V₀ ∩ Bs := by
      rw [hV₀B]
      exact ⟨a₀, hIooa, rfl⟩
    rw [hya] at this
    exact ⟨this.1, hyW₃⟩
  · intro b hb
    have hbd := hIoo hb
    have hκb : κ (At.param i b) = b := At.coord_param i b hbd
    constructor
    · intro hbT
      have hzW := hparW b hb
      obtain ⟨t, ht, hzt⟩ := hTN ⟨hbT, hzW.1.2⟩
      have htδ : t ≤ δ₀ := by
        by_contra hlt
        exact hzW.1.1.2 ⟨t, ⟨(lt_of_not_ge hlt).le, ht.2⟩, hzt⟩
      have htI : t ∈ Icc 0 δ₀ := ⟨ht.1, htδ⟩
      have hbt : b = a t := by
        change b = κ (γ t)
        rw [hzt, hκb]
      have h0 := hmono.monotoneOn (left_mem_Icc.mpr hδ₀pos.le) htI htI.1
      change c 0 ≤ c t at h0
      rw [hc0] at h0
      change 0 ≤ σ * (a t - a₀) at h0
      rw [← hbt] at h0
      exact h0
    · intro hb0
      have hlt : σ * (b - a₀) ≤ ε := by
        have := hσabs (b - a₀)
        have h2 : |b - a₀| < ε := abs_lt.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
        rw [← this] at h2
        exact (le_abs_self _).trans h2.le
      have hmem : σ * (b - a₀) ∈ Icc (c 0) (c δ₀) := ⟨by rw [hc0]; exact hb0, hlt.trans hεc⟩
      obtain ⟨t, ht, hct⟩ := hivt hmem
      have hat : a t = b := by
        have : σ * (a t - a₀) = σ * (b - a₀) := hct
        have := mul_left_cancel₀ hσ0 this
        linarith
      have hγt : γ t = At.param i b := by
        rw [(hpar t ht).1, hat]
      exact hT ⟨t, hsub ht, hγt⟩

end ArcEndChart

end DifferentialGeometry.Topology.Ehresmann
