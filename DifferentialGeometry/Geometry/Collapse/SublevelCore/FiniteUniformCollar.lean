import DifferentialGeometry.Geometry.Comparison.FiniteMetric.MinimizingDirections
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.Finite.ChartMetric
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.ChartMetric

/-!
# A uniform model collar from strict point-directions for a finite-order metric (LC49′, B6)

Finite-order twin of LC49 (`exists_uniform_collar_of_strict_point_directions_of_radius`,
SublevelCore/UniformCollar.lean), for the limit metric `G` of class `C^{r+1}` (`2 ≤ r`) of LFR14 /
LC50′, with the direction sets `G.finiteMinimizingDirectionsTo {n} q` (CM3). Lane F8-NEW2, task 4.

* `exists_subseq_tendsto_unit_finite`: `G`-unit vectors over a compact set have a subsequence
  converging in `TN` to a `G`-unit vector (one trivialization at the limit base point and the chart
  comparison `eventually_finite_chart_metric_comparison`).
* `exists_uniform_collar_of_strict_point_directions_finite` (**B6 = LC49′**): strict negativity
  of `G(V, v)` on a compact `C₀ ⊆ B(n, R) ∖ {n}` against every limit minimizing direction to `n`
  gives a margin `-2α`, a bound `B` and an open collar `U ⊇ C₀` with compact closure in
  `(B(n, R) ∖ {n}) ∩ O`.
* `exists_uniform_collar_of_frontier_finite`: the LC51 shape (`C₀ = ∂D`,
  `B̄(n, 1/2) ⊆ int D`, `D ⊆ B(n, 2)`, radius `3`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Bundle Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- **Unit compactness for a finite-order metric.** `G`-unit vectors over a compact set of base
points have a subsequence converging in `TN`; the limit lies over the set and is `G`-unit. -/
theorem exists_subseq_tendsto_unit_finite {m : ℕ∞ω}
    (G : ContMDiffRiemannianMetric I m E (TangentSpace I : N → Type _))
    {C : Set N} (hC : IsCompact C) (x : ℕ → N) (hx : ∀ k, x k ∈ C)
    (u : ∀ k, TangentSpace I (x k)) (hu : ∀ k, G.inner (x k) (u k) (u k) = 1) :
    ∃ v : TangentBundle I N, v.proj ∈ C ∧ G.inner v.proj v.snd v.snd = 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k => (⟨x (φ k), u (φ k)⟩ : TangentBundle I N)) atTop (𝓝 v) := by
  obtain ⟨b, hbC, σ₁, hσ₁, hx₁⟩ := hC.tendsto_subseq hx
  set T := trivializationAt E (TangentSpace I) b with hT
  have hev : ∀ᶠ k in atTop, x (σ₁ k) ∈ (chartAt H b).source ∧ ∀ w : E,
      G.inner b w w ≤ 2 * G.inner (x (σ₁ k)) (T.symmL ℝ (x (σ₁ k)) w) (T.symmL ℝ (x (σ₁ k)) w) := by
    filter_upwards [hx₁ (eventually_finite_chart_metric_comparison G b (κ := 2) (by norm_num))]
      with k hk
    exact ⟨hk.1, fun w => (hk.2 w).1⟩
  set w : ℕ → E := fun k => T.continuousLinearMapAt ℝ (x (σ₁ k)) (u (σ₁ k)) with hw
  have hsymm : ∀ k, x (σ₁ k) ∈ (chartAt H b).source →
      T.symmL ℝ (x (σ₁ k)) (w k) = u (σ₁ k) := by
    intro k hk
    have hk' : x (σ₁ k) ∈ T.baseSet := by
      rw [hT, TangentBundle.trivializationAt_baseSet]
      exact hk
    exact T.symmL_continuousLinearMapAt (R := ℝ) hk' (u (σ₁ k))
  obtain ⟨c, hc, hcN⟩ := exists_mul_norm_le_finiteMetricSeminormAt G b
  have hbound : ∀ᶠ k in atTop, w k ∈ closedBall (0 : E) (Real.sqrt 2 / c) := by
    filter_upwards [hev] with k hk
    have h1 := hk.2 (w k)
    rw [hsymm k hk.1, hu] at h1
    have h3 : finiteMetricSeminormAt G b (w k) ≤ Real.sqrt 2 := by
      rw [finiteMetricSeminormAt_apply]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 := hcN (w k)
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
    linarith
  obtain ⟨w₀, -, σ₂, hσ₂, hw₂⟩ :=
    (isCompact_closedBall (0 : E) (Real.sqrt 2 / c)).tendsto_subseq' hbound.frequently
  have hσ₂t := hσ₂.tendsto_atTop
  have hpair : Tendsto (fun k => (x (σ₁ (σ₂ k)), w (σ₂ k))) atTop (𝓝 (b, w₀)) :=
    (hx₁.comp hσ₂t).prodMk_nhds hw₂
  have hcont := (continuousOn_trivializationAt_symm (I := I) b).continuousAt (x := (b, w₀))
    (prod_mem_nhds ((chartAt H b).open_source.mem_nhds (mem_chart_source H b)) univ_mem)
  have hlim := hcont.tendsto.comp hpair
  have hconv : Tendsto (fun k => (⟨x (σ₁ (σ₂ k)), u (σ₁ (σ₂ k))⟩ : TangentBundle I N)) atTop
      (𝓝 (⟨b, T.symmL ℝ b w₀⟩ : TangentBundle I N)) := by
    refine hlim.congr' ?_
    filter_upwards [hσ₂t.eventually hev] with k hk
    exact congrArg (TotalSpace.mk (x (σ₁ (σ₂ k)))) (hsymm (σ₂ k) hk.1)
  refine ⟨⟨b, T.symmL ℝ b w₀⟩, hbC, ?_, σ₁ ∘ σ₂, hσ₁.comp hσ₂, hconv⟩
  have hinner : Continuous (fun q : TangentBundle I N => G.inner q.proj q.snd q.snd) :=
    continuousOn_univ.mp (continuousOn_finiteInner_of_bundle (g := G)
      (b := fun q : TangentBundle I N => q.proj) (v := fun q => q.snd) (w := fun q => q.snd)
      continuousOn_id continuousOn_id)
  exact tendsto_nhds_unique ((hinner.tendsto _).comp hconv)
    (tendsto_const_nhds.congr fun k => (hu _).symm)

private theorem exists_uniform_negative_cthickening_of_subseq
    {X Z : Type*} [MetricSpace X] [TopologicalSpace Z]
    {C O : Set X} (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O)
    {base : Z → X} (hbase : Continuous base) {A : Set Z} {f : Z → ℝ}
    (hf : ContinuousOn f (base ⁻¹' O)) (hneg : ∀ z ∈ A, base z ∈ C → f z < 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubseq : ∀ z : ℕ → Z, (∀ k, base (z k) ∈ cthickening δ C) → (∀ k, z k ∈ A) →
      ∃ p ∈ A, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 p)) :
    ∃ α : ℝ, 0 < α ∧ ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧
      ∀ z ∈ A, base z ∈ cthickening δ' C → f z ≤ -(2 * α) := by
  classical
  by_contra hcon
  have hseq : ∀ k : ℕ, ∃ z : Z, base z ∈ cthickening (δ / ((k : ℝ) + 2)) C ∧
      z ∈ A ∧ -(2 * (1 / ((k : ℝ) + 1))) < f z := by
    intro k
    have hk2 : (1 : ℝ) < (k : ℝ) + 2 :=
      lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
        (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k))
    by_contra hk
    apply hcon
    refine ⟨1 / ((k : ℝ) + 1),
      one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) zero_lt_one),
      δ / ((k : ℝ) + 2), div_pos hδ (zero_lt_one.trans hk2),
      div_lt_self hδ hk2, ?_⟩
    intro z hz hzC
    by_contra hbad
    exact hk ⟨z, hzC, hz, lt_of_not_ge hbad⟩
  obtain ⟨z, hz⟩ := Classical.axiomOfChoice hseq
  have hzK : ∀ k, base (z k) ∈ cthickening δ C := fun k =>
    cthickening_mono (div_le_self hδ.le
      ((by norm_num : (1 : ℝ) ≤ 2).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k)))) C (hz k).1
  obtain ⟨p, hpA, φ, hφ, hlim⟩ := hsubseq z hzK (fun k => (hz k).2.1)
  have hφt := hφ.tendsto_atTop
  have hplim : Tendsto (fun k => base (z (φ k))) atTop (𝓝 (base p)) :=
    (hbase.tendsto p).comp hlim
  have hδlim : Tendsto (fun k : ℕ => δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hpC : base p ∈ C := by
    rw [← hC.closure_eq, closure_eq_iInter_cthickening]
    refine mem_iInter₂.mpr fun ε hε => ?_
    apply isClosed_cthickening.mem_of_tendsto hplim
    filter_upwards [(hδlim.comp hφt).eventually (ge_mem_nhds hε)] with k hk
    exact cthickening_mono hk C (hz (φ k)).1
  have hlimf : Tendsto (fun k => f (z (φ k))) atTop (𝓝 (f p)) :=
    (hf.continuousAt ((hO.preimage hbase).mem_nhds (hCO hpC))).tendsto.comp hlim
  have hlow : Tendsto (fun k => -(2 * (1 / ((φ k : ℝ) + 1)))) atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2).neg.comp hφt
    rw [mul_zero, neg_zero] at h
    exact h
  have h0 : 0 ≤ f p :=
    le_of_tendsto_of_tendsto' hlow hlimf fun k => (hz (φ k)).2.2.le
  exact absurd (hneg p hpA hpC) (not_lt.mpr h0)

variable [I.Boundaryless] [ProperSpace N]
  [RiemannianBundle (fun x : N => TangentSpace I x)] [IsRiemannianManifold I N]

/-- **B6 = LC49′ (finite-order limit metric).** A strict pairing of `V` with every limit minimizing
direction toward `n`, along a compact `C₀ ⊆ B(n, R) ∖ {n}`, gives a uniform margin `-2α`, a norm
bound `B` and an open collar `U` with compact closure inside `(B(n, R) ∖ {n}) ∩ O`. -/
theorem exists_uniform_collar_of_strict_point_directions_finite {r : ℕ∞} (hr : 2 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (n : N) {R : ℝ} {C₀ O : Set N} (hC₀ : IsCompact C₀) (hC₀n : C₀ ⊆ ball n R \ {n})
    (hO : IsOpen O) (hC₀O : C₀ ⊆ O) (V : (y : N) → TangentSpace I y)
    (hV : ContinuousOn (fun y => (⟨y, V y⟩ : TangentBundle I N)) O)
    (hneg : ∀ q ∈ C₀, ∀ v ∈ G.finiteMinimizingDirectionsTo {n} q, G.inner q (V q) v < 0) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∃ U : Set N, IsOpen U ∧ C₀ ⊆ U ∧ IsCompact (closure U) ∧
      closure U ⊆ (ball n R \ {n}) ∩ O ∧
      ∀ q ∈ closure U, G.inner q (V q) (V q) ≤ B ^ 2 ∧
        ∀ v ∈ G.finiteMinimizingDirectionsTo {n} q, G.inner q (V q) v ≤ -(2 * α) := by
  classical
  set W : Set N := (ball n R \ {n}) ∩ O with hWdef
  have hWopen : IsOpen W := (isOpen_ball.sdiff isClosed_singleton).inter hO
  have hC₀W : C₀ ⊆ W := fun q hq => ⟨hC₀n hq, hC₀O hq⟩
  obtain ⟨δ, hδ, hδW⟩ := hC₀.exists_cthickening_subset_open hWopen hC₀W
  have hK : IsCompact (cthickening δ C₀) := hC₀.cthickening
  have hKO : cthickening δ C₀ ⊆ O := fun q hq => (hδW hq).2
  have hnormK : ContinuousOn (fun q => G.inner q (V q) (V q)) (cthickening δ C₀) :=
    (continuousOn_finiteInner_of_bundle (g := G) (b := id) hV hV).mono hKO
  obtain ⟨Cb, hCb⟩ := hK.bddAbove_image hnormK
  set B : ℝ := max Cb 0 + 1 with hBdef
  have hB1 : 1 ≤ B := by
    rw [hBdef]
    exact le_add_of_nonneg_left (le_max_right Cb 0)
  have hproj := FiberBundle.continuous_proj E (TangentSpace I : N → Type _)
  have hpairCont : ContinuousOn
      (fun z : TangentBundle I N => G.inner z.proj (V z.proj) z.snd)
      (TotalSpace.proj ⁻¹' O) :=
    continuousOn_finiteInner_of_bundle (g := G) (b := fun z : TangentBundle I N => z.proj)
      (v := fun z => V z.proj) (w := fun z => z.snd)
      (hV.comp hproj.continuousOn fun _ hz => hz) continuousOn_id
  have hmargin : ∃ α : ℝ, 0 < α ∧ ∃ δ' : ℝ, 0 < δ' ∧ δ' < δ ∧
      ∀ q ∈ cthickening δ' C₀, ∀ v ∈ G.finiteMinimizingDirectionsTo {n} q,
        G.inner q (V q) v ≤ -(2 * α) := by
    have hm := exists_uniform_negative_cthickening_of_subseq
      (A := {z : TangentBundle I N | z.snd ∈ G.finiteMinimizingDirectionsTo {n} z.proj})
      hC₀.isClosed hO hC₀O hproj hpairCont
      (fun z hz hzC => hneg z.proj hzC z.snd hz) hδ
      (fun z hzK hz => ?_)
    · obtain ⟨α, hα, δ', hδ', hδ'δ, hm⟩ := hm
      exact ⟨α, hα, δ', hδ', hδ'δ, fun q hq v hv => hm ⟨q, v⟩ hv hq⟩
    · obtain ⟨p, -, -, φ, hφ, hlim⟩ := exists_subseq_tendsto_unit_finite G hK
        (fun k => (z k).proj) hzK (fun k => (z k).snd) (fun k => (hz k).1)
      refine ⟨p, ?_, φ, hφ, hlim⟩
      exact Bundle.ContMDiffRiemannianMetric.mem_finiteMinimizingDirectionsTo_of_tendsto
        G hr hGnorm isClosed_singleton (p := fun k => z (φ k))
        (fun k => hz (φ k)) hlim
  obtain ⟨α, hα, δ', hδ', hδ'δ, hmarg⟩ := hmargin
  have hclU : closure (thickening δ' C₀) ⊆ cthickening δ' C₀ :=
    closure_thickening_subset_cthickening δ' C₀
  have hδ'K : cthickening δ' C₀ ⊆ cthickening δ C₀ := cthickening_mono hδ'δ.le C₀
  refine ⟨α, B, hα, zero_lt_one.trans_le hB1, thickening δ' C₀, isOpen_thickening,
    self_subset_thickening hδ' C₀, hK.of_isClosed_subset isClosed_closure (hclU.trans hδ'K),
    fun q hq => hδW (hδ'K (hclU hq)), fun q hq => ⟨?_, hmarg q (hclU hq)⟩⟩
  have hle : G.inner q (V q) (V q) ≤ Cb := hCb ⟨q, hδ'K (hclU hq), rfl⟩
  have hCB : Cb < B := by
    calc
      Cb ≤ max Cb 0 := le_max_left _ _
      _ < max Cb 0 + 1 := lt_add_of_pos_right _ zero_lt_one
      _ = B := hBdef.symm
  exact hle.trans (hCB.le.trans (by
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left hB1 (zero_le_one.trans hB1)))

/-- **LC49′ in LC51's shape.** For a compact model core `D` with `B̄(n, 1/2) ⊆ int D` and
`D ⊆ B(n, 2)`, strict negativity on `∂D` gives the collar around `∂D` inside `B(n, 3) ∖ {n}`. -/
theorem exists_uniform_collar_of_frontier_finite {r : ℕ∞} (hr : 2 ≤ r)
    (G : ContMDiffRiemannianMetric I ((r : ℕ∞ω) + 1) E (TangentSpace I : N → Type _))
    (hGnorm : ∀ (x : N) (w : TangentSpace I x), ‖w‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x w w)))
    (n : N) {D : Set N} (hDc : IsCompact D) (hin : closedBall n (1 / 2) ⊆ interior D)
    (hout : D ⊆ ball n 2) {O : Set N} (hO : IsOpen O) (hDO : frontier D ⊆ O)
    (V : (x : N) → TangentSpace I x)
    (hV : ContinuousOn (fun x => (⟨x, V x⟩ : TangentBundle I N)) O)
    (hneg : ∀ x ∈ frontier D, ∀ v ∈ G.finiteMinimizingDirectionsTo {n} x,
      G.inner x (V x) v < 0) :
    ∃ α B : ℝ, 0 < α ∧ 0 < B ∧ ∃ U : Set N, IsOpen U ∧ frontier D ⊆ U ∧
      IsCompact (closure U) ∧ closure U ⊆ (ball n 3 \ {n}) ∩ O ∧
      ∀ q ∈ closure U, G.inner q (V q) (V q) ≤ B ^ 2 ∧
        ∀ v ∈ G.finiteMinimizingDirectionsTo {n} q, G.inner q (V q) v ≤ -(2 * α) := by
  have hfrD : frontier D ⊆ D := hDc.isClosed.frontier_subset
  have hnD : n ∉ frontier D := fun h =>
    h.2 (hin (mem_closedBall_self (by norm_num)))
  have hC₀n : frontier D ⊆ ball n 3 \ {n} := fun x hx =>
    ⟨ball_subset_ball (by norm_num) (hout (hfrD hx)),
      fun h => hnD (by rw [mem_singleton_iff] at h; rwa [← h])⟩
  exact exists_uniform_collar_of_strict_point_directions_finite hr G hGnorm n
    (hDc.of_isClosed_subset isClosed_frontier hfrD) hC₀n hO hDO V hV hneg

end DifferentialGeometry.Geometry.Collapse
