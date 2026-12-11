module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.FiniteLocalApproximation
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.HittingTime
public import DifferentialGeometry.Geometry.Comparison.FiniteSoul.BandProduct

public section

section LipschitzHittingTime

set_option autoImplicit false

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {X : Type*} [MetricSpace X] {Φ : ℝ → X → X} {η : X → ℝ} {U : Set X} {a b κ : ℝ}

theorem eq_iff_eq_hittingTime (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    {x : X} (hx : η x ∈ Icc a b) {s : ℝ} (hs : s ∈ Icc a b) {t : ℝ}
    (htU : ∀ u ∈ uIcc 0 t, Φ u x ∈ U) : η (Φ t x) = s ↔ t = Topology.Flow.FlowBand.hittingTime Φ η x s := by
  constructor
  · intro hts
    exact (hittingTime_eq_of_forall_mem hΦ hΦ0 hΦadd hη hU hκ hbandU hrate hx hs htU hts).symm
  · rintro rfl
    exact (hittingTime_spec hΦ hΦ0 hΦadd hη hU hκ hbandU hrate hx hs).1

theorem locallyLipschitzOn_hittingTime (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    (hηL : LocallyLipschitz η) (hΦL : LocallyLipschitz (fun p : ℝ × X => Φ p.1 p.2)) :
    LocallyLipschitzOn ((η ⁻¹' Icc a b) ×ˢ Icc a b)
      (fun p : X × ℝ => Topology.Flow.FlowBand.hittingTime Φ η p.1 p.2) := by
  rintro ⟨x₀, s₀⟩ ⟨hx₀, hs₀⟩
  set S := (η ⁻¹' Icc a b) ×ˢ Icc a b with hS
  set τ := fun p : X × ℝ => Topology.Flow.FlowBand.hittingTime Φ η p.1 p.2 with hτ
  set t₀ := Topology.Flow.FlowBand.hittingTime Φ η x₀ s₀ with ht₀
  obtain ⟨-, h2⟩ := hittingTime_spec hΦ hΦ0 hΦadd hη hU hκ hbandU hrate hx₀ hs₀
  rw [← ht₀] at h2
  have hW : IsOpen {u : ℝ | Φ u x₀ ∈ U} :=
    hU.preimage (hΦ.comp (continuous_id.prodMk continuous_const))
  obtain ⟨δ, hδ, hδW⟩ := exists_pos_Icc_sub_add_subset hW
    (fun u hu => hbandU (uIcc_subset_Icc hx₀ hs₀ (h2 u hu))) (min_le_max : min 0 t₀ ≤ max 0 t₀)
  set Hδ := Icc (min 0 t₀ - δ) (max 0 t₀ + δ) with hHδ
  have htube : ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Hδ, Φ u x ∈ U := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => ?_
    have hc : Continuous (fun z : X × ℝ => Φ z.2 z.1) := hΦ.comp (continuous_snd.prodMk continuous_fst)
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hδW hu))
  obtain ⟨Lη, Nη, hNη, hLη⟩ := hηL (Φ t₀ x₀)
  obtain ⟨LΦ, NΦ, hNΦ, hLΦ⟩ := hΦL (t₀, x₀)
  have hbox : NΦ ∩ (fun p : ℝ × X => Φ p.1 p.2) ⁻¹' Nη ∈ 𝓝 ((t₀, x₀) : ℝ × X) :=
    inter_mem hNΦ (hΦ.continuousAt.preimage_mem_nhds hNη)
  obtain ⟨ρ, hρ, hρbox⟩ := Metric.mem_nhds_iff.mp hbox
  set ε' := min ρ δ / 2 with hε'
  have hε'pos : 0 < ε' := by positivity
  have hε'ρ : ε' < ρ := by have := min_le_left ρ δ; linarith
  have hε'δ : ε' < δ := by have := min_le_right ρ δ; linarith
  have hτc := continuousOn_hittingTime hΦ hΦ0 hΦadd hη hU hκ hbandU hrate (x₀, s₀) ⟨hx₀, hs₀⟩
  have hτnear : ∀ᶠ p in 𝓝[S] ((x₀, s₀) : X × ℝ), τ p ∈ Ioo (t₀ - ε') (t₀ + ε') :=
    hτc (Ioo_mem_nhds (by linarith) (by linarith))
  have hxnear : ∀ᶠ p in 𝓝[S] ((x₀, s₀) : X × ℝ), p.1 ∈ ball x₀ ρ ∧ ∀ u ∈ Hδ, Φ u p.1 ∈ U :=
    nhdsWithin_le_nhds ((continuous_fst.tendsto ((x₀, s₀) : X × ℝ)).eventually
      ((show ∀ᶠ x in 𝓝 x₀, x ∈ ball x₀ ρ from ball_mem_nhds x₀ hρ).and htube))
  set N : Set (X × ℝ) := {p | p ∈ S ∧ τ p ∈ Ioo (t₀ - ε') (t₀ + ε') ∧
    p.1 ∈ ball x₀ ρ ∧ ∀ u ∈ Hδ, Φ u p.1 ∈ U} with hN
  have hNmem : N ∈ 𝓝[S] ((x₀, s₀) : X × ℝ) :=
    ((show ∀ᶠ p in 𝓝[S] ((x₀, s₀) : X × ℝ), p ∈ S from self_mem_nhdsWithin).and
      (hτnear.and hxnear)).mono fun p hp => ⟨hp.1, hp.2.1, hp.2.2⟩
  set K : ℝ≥0 := ⟨κ⁻¹ * (1 + Lη * LΦ), by positivity⟩ with hK
  refine ⟨K, N, hNmem, LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_⟩
  obtain ⟨⟨hpx, hps⟩, hpτ, hpρ, -⟩ := hp
  obtain ⟨⟨hqx, hqs⟩, hqτ, hqρ, hqU⟩ := hq
  set t := τ p with htdef
  set t' := τ q with ht'def
  have hpt : η (Φ t p.1) = p.2 := (hittingTime_spec hΦ hΦ0 hΦadd hη hU hκ hbandU hrate hpx hps).1
  have hqt : η (Φ t' q.1) = q.2 := (hittingTime_spec hΦ hΦ0 hΦadd hη hU hκ hbandU hrate hqx hqs).1
  have hmemH : ∀ u, u ∈ Ioo (t₀ - ε') (t₀ + ε') → u ∈ Hδ := fun u hu =>
    ⟨by have := min_le_right 0 t₀; linarith [hu.1], by have := le_max_right 0 t₀; linarith [hu.2]⟩
  have hseg : ∀ u ∈ uIcc t t', Φ u q.1 ∈ U := fun u hu =>
    hqU u (by
      rcases le_total t t' with h | h
      · rw [uIcc_of_le h] at hu
        exact ⟨(hmemH t hpτ).1.trans hu.1, hu.2.trans (hmemH t' hqτ).2⟩
      · rw [uIcc_of_ge h] at hu
        exact ⟨(hmemH t' hqτ).1.trans hu.1, hu.2.trans (hmemH t hpτ).2⟩)
  have hrate' : κ * |t - t'| ≤ |q.2 - η (Φ t q.1)| := by
    rcases le_total t t' with h | h
    · have hr := add_mul_le_of_forall_mem_Icc hΦadd hrate h
        (fun u hu => hseg u (by rw [uIcc_of_le h]; exact hu))
      rw [hqt] at hr
      rw [abs_of_nonpos (by linarith), abs_of_nonneg (by nlinarith)]
      linarith
    · have hr := add_mul_le_of_forall_mem_Icc hΦadd hrate h
        (fun u hu => hseg u (by rw [uIcc_of_ge h]; exact hu))
      rw [hqt] at hr
      rw [abs_of_nonneg (by linarith), abs_of_nonpos (by nlinarith)]
      linarith
  have hboxp : ((t, p.1) : ℝ × X) ∈ NΦ ∩ (fun p : ℝ × X => Φ p.1 p.2) ⁻¹' Nη := hρbox (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨by rw [abs_lt]; constructor <;> linarith [hpτ.1, hpτ.2], hpρ⟩)
  have hboxq : ((t, q.1) : ℝ × X) ∈ NΦ ∩ (fun p : ℝ × X => Φ p.1 p.2) ⁻¹' Nη := hρbox (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨by rw [abs_lt]; constructor <;> linarith [hpτ.1, hpτ.2], hqρ⟩)
  have hΦd : dist (Φ t p.1) (Φ t q.1) ≤ LΦ * dist p.1 q.1 := by
    have := hLΦ.dist_le_mul _ hboxp.1 _ hboxq.1
    simpa [Prod.dist_eq] using this
  have hηd : |η (Φ t p.1) - η (Φ t q.1)| ≤ Lη * (LΦ * dist p.1 q.1) := by
    have := hLη.dist_le_mul _ hboxp.2 _ hboxq.2
    rw [Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left hΦd Lη.coe_nonneg)
  have hd1 : dist p.1 q.1 ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hd2 : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
  have hsum : |q.2 - η (Φ t q.1)| ≤ |p.2 - q.2| + Lη * (LΦ * dist p.1 q.1) := by
    have e : q.2 - η (Φ t q.1) = (q.2 - p.2) + (η (Φ t p.1) - η (Φ t q.1)) := by
      rw [hpt]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm q.2 p.2]
    linarith
  rw [Real.dist_eq]
  change |t - t'| ≤ κ⁻¹ * (1 + Lη * LΦ) * dist p q
  have hLL : 0 ≤ (Lη : ℝ) * LΦ := by positivity
  rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hκ]
  have : |p.2 - q.2| + Lη * (LΦ * dist p.1 q.1) ≤ (1 + Lη * LΦ) * dist p q := by
    have h3 : (Lη : ℝ) * (LΦ * dist p.1 q.1) ≤ Lη * LΦ * dist p q := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hd1 hLL
    linarith
  linarith

theorem locallyLipschitz_hittingTime_comp (hΦ : Continuous (fun p : ℝ × X => Φ p.1 p.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hη : Continuous η) (hU : IsOpen U) (hκ : 0 < κ) (hbandU : η ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) → η x + κ * t ≤ η (Φ t x))
    (hηL : LocallyLipschitz η) (hΦL : LocallyLipschitz (fun p : ℝ × X => Φ p.1 p.2))
    {W : Type*} [MetricSpace W] {σ : W → X} (hσ : LocallyLipschitz σ)
    (hσband : ∀ w, η (σ w) ∈ Icc a b) {s : ℝ} (hs : s ∈ Icc a b) :
    LocallyLipschitz (fun w => Topology.Flow.FlowBand.hittingTime Φ η (σ w) s) := by
  intro w₀
  obtain ⟨K, N, hN, hKN⟩ := locallyLipschitzOn_hittingTime hΦ hΦ0 hΦadd hη hU hκ hbandU hrate
    hηL hΦL (show ((σ w₀, s) : X × ℝ) ∈ (η ⁻¹' Icc a b) ×ˢ Icc a b from ⟨hσband w₀, hs⟩)
  obtain ⟨Kσ, Nσ, hNσ, hKσ⟩ := hσ w₀
  have hσc : ContinuousAt σ w₀ := by
    obtain ⟨V, hVsub, hVo, hw₀V⟩ := _root_.mem_nhds_iff.mp hNσ
    exact ((hKσ.mono hVsub).continuousOn).continuousAt (hVo.mem_nhds hw₀V)
  have hmap : Tendsto (fun w => ((σ w, s) : X × ℝ)) (𝓝 w₀)
      (𝓝[(η ⁻¹' Icc a b) ×ˢ Icc a b] ((σ w₀, s) : X × ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hσc.prodMk continuousAt_const).tendsto,
      Eventually.of_forall fun w => ⟨hσband w, hs⟩⟩
  refine ⟨K * Kσ, Nσ ∩ (fun w => ((σ w, s) : X × ℝ)) ⁻¹' N, inter_mem hNσ (hmap hN),
    LipschitzOnWith.of_dist_le_mul fun w hw w' hw' => ?_⟩
  have h1 := hKN.dist_le_mul _ hw.2 _ hw'.2
  have h2 := hKσ.dist_le_mul _ hw.1 _ hw'.1
  have h3 : dist ((σ w, s) : X × ℝ) (σ w', s) = dist (σ w) (σ w') := by
    simp [Prod.dist_eq]
  rw [h3] at h1
  calc dist (Topology.Flow.FlowBand.hittingTime Φ η (σ w) s) (Topology.Flow.FlowBand.hittingTime Φ η (σ w') s) ≤ K * dist (σ w) (σ w') := h1
    _ ≤ K * (Kσ * dist w w') := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
    _ = ↑(K * Kσ) * dist w w' := by push_cast; ring

end DifferentialGeometry.Geometry.Comparison.FiniteSoul

end
end LipschitzHittingTime

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry.Comparison.FiniteSoul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

variable {r : ℕ∞}

theorem locallyLipschitz_of_contMDiff_prod_finite [NeZero (Module.finrank ℝ E)] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {F : ℝ × M → M} (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 F) : LocallyLipschitz F := by
  rintro ⟨t₀, x₀⟩
  set y₀ := F (t₀, x₀) with hy₀
  set φ := extChartAt I x₀ with hφ
  set ψ := extChartAt I y₀ with hψ
  set χ := extChartAt (𝓘(ℝ, ℝ).prod I) ((t₀, x₀) : ℝ × M) with hχ
  have hχapp : ∀ q : ℝ × M, χ q = (q.1, φ q.2) := by
    intro q
    rw [hχ, extChartAt_prod]
    simp [hφ]
  have hχsrc : ∀ q : ℝ × M, q.2 ∈ φ.source → q ∈ χ.source := by
    intro q hq
    rw [hχ, extChartAt_prod]
    exact ⟨by simp, hq⟩
  have hFat := hF (t₀, x₀)
  rw [contMDiffAt_iff] at hFat
  have hG : ContDiffAt ℝ 1 (ψ ∘ F ∘ χ.symm) (χ (t₀, x₀)) := by
    have h2 := hFat.2
    rwa [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h2
  obtain ⟨K₁, T, hT, hlip⟩ := hG.exists_lipschitzOnWith
  obtain ⟨c₀, hc₀, hc₀N⟩ :=
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_mul_norm_le_finiteMetricSeminormAt g x₀
  obtain ⟨r₀, hr₀, hr₀src, hchart⟩ :=
    g.exists_ball_finiteSeminormAt_chart_sub_le hr hnorm x₀
      (κ := 2) one_lt_two
  obtain ⟨ρ, hρ, hρtgt, hsymm⟩ :=
    DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.exists_ball_dist_chart_symm_le_finite g hnorm y₀
      (κ := 2) one_lt_two
  set C₂ := Real.sqrt ‖DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.finiteMetricFormAt g y₀‖ with hC₂
  have hFc : ContinuousAt F (t₀, x₀) := hFat.1
  have hψc : ContinuousAt (fun q => ψ (F q)) (t₀, x₀) :=
    (continuousAt_extChartAt y₀).comp hFc
  have hN1 : χ ⁻¹' T ∈ 𝓝 ((t₀, x₀) : ℝ × M) := (continuousAt_extChartAt _).preimage_mem_nhds hT
  have hN2 : (fun q => ψ (F q)) ⁻¹' ball (ψ y₀) ρ ∈ 𝓝 ((t₀, x₀) : ℝ × M) :=
    hψc.preimage_mem_nhds (ball_mem_nhds _ hρ)
  have hN3 : F ⁻¹' ψ.source ∈ 𝓝 ((t₀, x₀) : ℝ × M) :=
    hFc.preimage_mem_nhds (extChartAt_source_mem_nhds y₀)
  have hN4 : Prod.snd ⁻¹' ball x₀ r₀ ∈ 𝓝 ((t₀, x₀) : ℝ × M) :=
    continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr₀)
  set K : ℝ≥0 := ⟨2 * C₂ * K₁ * max 1 (2 / c₀), by positivity⟩ with hK
  refine ⟨K, _, inter_mem (inter_mem hN1 hN2) (inter_mem hN3 hN4),
    LipschitzOnWith.of_dist_le_mul fun q hq q' hq' => ?_⟩
  obtain ⟨⟨hq1, hq2⟩, hq3, hq4⟩ := hq
  obtain ⟨⟨hq1', hq2'⟩, hq3', hq4'⟩ := hq'
  have hqs : q.2 ∈ φ.source := by rw [hφ, extChartAt_source]; exact hr₀src hq4
  have hqs' : q'.2 ∈ φ.source := by rw [hφ, extChartAt_source]; exact hr₀src hq4'
  have hGq : (ψ ∘ F ∘ χ.symm) (χ q) = ψ (F q) := by
    simp only [Function.comp_apply, χ.left_inv (hχsrc q hqs)]
  have hGq' : (ψ ∘ F ∘ χ.symm) (χ q') = ψ (F q') := by
    simp only [Function.comp_apply, χ.left_inv (hχsrc q' hqs')]
  have e1 : dist (F q) (F q') ≤ 2 * C₂ * ‖ψ (F q) - ψ (F q')‖ := by
    have h := hsymm _ hq2 _ hq2'
    rw [ψ.left_inv hq3, ψ.left_inv hq3'] at h
    refine h.trans ?_
    have := DifferentialGeometry.Geometry.Comparison.DistanceSmoothing.finiteMetricSeminormAt_le_mul_norm g y₀
      (ψ (F q) - ψ (F q'))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have e2 : ‖ψ (F q) - ψ (F q')‖ ≤ K₁ * ‖χ q - χ q'‖ := by
    have h := hlip.dist_le_mul _ hq1 _ hq1'
    rw [hGq, hGq', dist_eq_norm, dist_eq_norm] at h
    exact h
  have e3 : ‖χ q - χ q'‖ ≤ max 1 (2 / c₀) * dist q q' := by
    rw [hχapp, hχapp, Prod.norm_def, Prod.dist_eq]
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    have hφd : ‖φ q.2 - φ q'.2‖ ≤ 2 / c₀ * dist q.2 q'.2 := by
      have h := hchart q'.2 hq4' q.2 hq4
      have h' := (hc₀N (φ q.2 - φ q'.2)).trans h
      rw [dist_comm] at h'
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      linarith
    have hm1 : |q.1 - q'.1| ≤ max 1 (2 / c₀) * max (dist q.1 q'.1) (dist q.2 q'.2) := by
      rw [← Real.dist_eq]
      calc dist q.1 q'.1 ≤ max (dist q.1 q'.1) (dist q.2 q'.2) := le_max_left _ _
        _ = 1 * max (dist q.1 q'.1) (dist q.2 q'.2) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hm2 : ‖φ q.2 - φ q'.2‖ ≤ max 1 (2 / c₀) * max (dist q.1 q'.1) (dist q.2 q'.2) :=
      hφd.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg (by positivity))
    exact max_le hm1 hm2
  calc dist (F q) (F q') ≤ 2 * C₂ * ‖ψ (F q) - ψ (F q')‖ := e1
    _ ≤ 2 * C₂ * (K₁ * ‖χ q - χ q'‖) := mul_le_mul_of_nonneg_left e2 (by positivity)
    _ ≤ 2 * C₂ * (K₁ * (max 1 (2 / c₀) * dist q q')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 K₁.coe_nonneg) (by positivity)
    _ = K * dist q q' := by
        rw [hK]; change _ = (2 * C₂ * K₁ * max 1 (2 / c₀)) * dist q q'; ring

theorem locallyLipschitzOn_infDist_hittingTime [NeZero (Module.finrank ℝ E)] [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    (S : Set M) {Φ : ℝ → M → M} (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun q : ℝ × M => Φ q.1 q.2))
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)) {U : Set M}
    (hU : IsOpen U) {a b κ : ℝ} (hκ : 0 < κ) (hbandU : (fun x => infDist x S) ⁻¹' Icc a b ⊆ U)
    (hrate : ∀ x t, 0 ≤ t → (∀ s ∈ Icc 0 t, Φ s x ∈ U) →
      infDist x S + κ * t ≤ infDist (Φ t x) S) :
    LocallyLipschitzOn (((fun x => infDist x S) ⁻¹' Icc a b) ×ˢ Icc a b)
      (fun p : M × ℝ => Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2) :=
  locallyLipschitzOn_hittingTime hΦ.continuous hΦ0 hΦadd (continuous_infDist_pt S) hU hκ hbandU
    hrate (lipschitz_infDist_pt S).locallyLipschitz
    (locallyLipschitz_of_contMDiff_prod_finite g hr hnorm hΦ)

theorem exists_outward_band_field_lipschitz [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]
    [CompleteSpace M]
    (g : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : M → Type _))
    (hr : 2 ≤ r)
    (hnorm : ∀ (x : M) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x w w)))
    {S A : Set M} (hS : IsClosed S) (hSne : S.Nonempty) (hA : IsClosed A) {a b c : ℝ}
    (ha : 0 < a) (hc : c ∈ Icc a b) (hbandA : (fun x => infDist x S) ⁻¹' Icc a b ⊆ A)
    (w : (x : M) → TangentSpace I x) (hwunit : ∀ x ∈ A, g.inner x (w x) (w x) = 1)
    (hwout : ∀ x ∈ A, ∀ u ∈ g.finiteMinimizingDirectionsTo S x, g.inner x (w x) u < -(7 / 8)) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      (∀ x, g.inner x (V x) (V x) < 2 ^ 2) ∧
      ∃ Φ : ℝ → M → M,
        (∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s => Φ s x) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (V (Φ t x)))) ∧
        LocallyLipschitzOn (((fun x => infDist x S) ⁻¹' Icc a b) ×ˢ Icc a b)
          (fun p : M × ℝ => Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2) ∧
        (∀ {W : Type*} [MetricSpace W] {σ : W → M}, LocallyLipschitz σ →
          (∀ w, infDist (σ w) S ∈ Icc a b) → ∀ s ∈ Icc a b,
            LocallyLipschitz (fun w => Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) (σ w) s)) ∧
        ∃ e : ({x : M // infDist x S = c} × Icc a b) ≃ₜ {x : M // infDist x S ∈ Icc a b},
          ∀ p, (e p : M) = Φ (Topology.Flow.FlowBand.hittingTime Φ (fun x => infDist x S) p.1 p.2) p.1 := by
  obtain ⟨V, hV, hVR, O, hO, hAO, -, Φ, hΦ, hΦ0, hΦadd, hder, hrate, -, -, e, he1, -⟩ :=
    exists_outward_band_field g hr hnorm hS hSne hA ha hc hbandA w hwunit hwout
  have hbandU : (fun x => infDist x S) ⁻¹' Icc a b ⊆ O ∩ Sᶜ := fun x hx =>
    ⟨hAO (hbandA hx), fun hxS => by
      have h0 : infDist x S = 0 := infDist_zero_of_mem hxS
      have : a ≤ infDist x S := hx.1
      linarith⟩
  have hΦ1 : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun q : ℝ × M => Φ q.1 q.2) :=
    hΦ.of_le (by exact_mod_cast le_top)
  have hUo : IsOpen (O ∩ Sᶜ) := hO.inter hS.isOpen_compl
  refine ⟨V, hV, hVR, Φ, hder,
    locallyLipschitzOn_infDist_hittingTime g hr hnorm S hΦ1 hΦ0 hΦadd hUo (by norm_num) hbandU hrate,
    fun hσ hσband s hs => locallyLipschitz_hittingTime_comp hΦ.continuous hΦ0 hΦadd
      (continuous_infDist_pt S) hUo (by norm_num) hbandU hrate
      (lipschitz_infDist_pt S).locallyLipschitz
      (locallyLipschitz_of_contMDiff_prod_finite g hr hnorm hΦ1) hσ hσband hs,
    e, he1⟩

end DifferentialGeometry.Geometry.Comparison.FiniteSoul
