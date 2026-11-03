module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.Compact

@[expose] public section

open Set Filter
open scoped Topology NNReal

theorem tendstoUniformlyOn_Icc_of_dense_tendsto_and_lipschitz
    {X : Type*} [MetricSpace X] {f : ℕ → ℝ → X} {g : ℝ → X} {E : Set ℝ} {β ψ : ℝ}
    (K : ℝ≥0) (hE : E ⊆ Set.Icc β ψ)
    (hdense : ∀ t ∈ Set.Icc β ψ, t ∈ closure E)
    (hLip : ∀ k, LipschitzOnWith K (f k) (Set.Icc β ψ))
    (hgLip : LipschitzOnWith K g (Set.Icc β ψ))
    (hconv : ∀ t ∈ E, Tendsto (fun k => f k t) atTop (𝓝 (g t))) :
    TendstoUniformlyOn f g atTop (Set.Icc β ψ) := by
  intro V hV
  rcases Metric.mem_uniformity_dist.mp hV with ⟨ε, hε, hVε⟩
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set δ : ℝ := ε / (4 * ((K : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hcover : Set.Icc β ψ ⊆ ⋃ e : {e : ℝ // e ∈ E}, Metric.ball (e : ℝ) δ := by
    intro t ht
    obtain ⟨e, he, hte⟩ := Metric.mem_closure_iff.mp (hdense t ht) δ hδpos
    refine mem_iUnion.mpr ⟨⟨e, he⟩, ?_⟩
    simpa only [Metric.mem_ball, dist_comm] using hte
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover
    (fun e : {e : ℝ // e ∈ E} => Metric.ball (e : ℝ) δ)
    (fun _ => Metric.isOpen_ball) hcover
  have hev : ∀ᶠ k in atTop, ∀ e ∈ F, dist (f k (e : ℝ)) (g (e : ℝ)) < ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro e _
    exact (Metric.tendsto_nhds.mp (hconv (e : ℝ) e.2)) (ε / 3) (by positivity)
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp hev
  refine eventually_atTop.mpr ⟨k0, fun k hk t ht => ?_⟩
  obtain ⟨e, heF, hte⟩ := mem_iUnion₂.mp (hF ht)
  have hte' : dist t (e : ℝ) < δ := by
    simpa only [Metric.mem_ball] using hte
  have heIcc : (e : ℝ) ∈ Set.Icc β ψ := hE e.2
  have h1 : dist (f k t) (f k (e : ℝ)) ≤ (K : ℝ) * dist t (e : ℝ) :=
    (hLip k).dist_le_mul t ht (e : ℝ) heIcc
  have h2 : dist (f k (e : ℝ)) (g (e : ℝ)) < ε / 3 := hk0 k hk e heF
  have h3 : dist (g (e : ℝ)) (g t) ≤ (K : ℝ) * dist (e : ℝ) t :=
    hgLip.dist_le_mul (e : ℝ) heIcc t ht
  have hdt : dist (e : ℝ) t = dist t (e : ℝ) := dist_comm _ _
  have h4 : dist (f k t) (g t) ≤
      (K : ℝ) * dist t (e : ℝ) + ε / 3 + (K : ℝ) * dist (e : ℝ) t := by
    calc
      dist (f k t) (g t) ≤ dist (f k t) (f k (e : ℝ)) + dist (f k (e : ℝ)) (g t) :=
        dist_triangle _ _ _
      _ ≤ dist (f k t) (f k (e : ℝ)) +
          (dist (f k (e : ℝ)) (g (e : ℝ)) + dist (g (e : ℝ)) (g t)) := by
        gcongr
        exact dist_triangle _ _ _
      _ ≤ _ := by linarith
  have hKδ : (K : ℝ) * δ < ε / 4 := by
    rw [hδ]
    have hKnn : (0 : ℝ) ≤ K := K.coe_nonneg
    field_simp
    nlinarith
  have hbound : (K : ℝ) * dist t (e : ℝ) + ε / 3 + (K : ℝ) * dist (e : ℝ) t < ε := by
    rw [hdt]
    have hKnn : (0 : ℝ) ≤ K := K.coe_nonneg
    nlinarith [hte'.le, hKδ, hKnn, hε]
  exact hVε (by
    rw [dist_comm]
    exact lt_of_le_of_lt h4 hbound)

theorem cauchySeq_of_tendsto_on_dense_of_lipschitz
    {X : Type*} [PseudoMetricSpace X] {u : ℕ → ℝ → X} {L : ℝ} {beta psiT : ℝ}
    (hL : 0 ≤ L)
    (hu : ∀ k s, s ∈ Set.Icc beta psiT → ∀ t ∈ Set.Icc beta psiT,
      dist (u k s) (u k t) ≤ L * |s - t|)
    (e : ℕ → ℝ) (he : ∀ n, e n ∈ Set.Icc beta psiT)
    (hdense : ∀ t ∈ Set.Icc beta psiT, ∀ delta, 0 < delta → ∃ n, |t - e n| < delta)
    (hnet : ∀ n, ∃ x, Tendsto (fun k => u k (e n)) atTop (𝓝 x)) :
    ∀ t ∈ Set.Icc beta psiT, CauchySeq (fun k => u k t) := by
  intro t ht
  rw [cauchySeq_iff]
  intro V hV
  rcases Metric.mem_uniformity_dist.mp hV with ⟨ε, hε, hVε⟩
  have hL1 : (0 : ℝ) < L + 1 := by linarith
  set δ : ℝ := ε / (4 * (L + 1)) with hδ
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  obtain ⟨n, hn⟩ := hdense t ht δ hδpos
  obtain ⟨x, hx⟩ := hnet n
  have hev : ∀ᶠ k in atTop, dist (u k (e n)) x < ε / 4 :=
    (Metric.tendsto_nhds.mp hx) (ε / 4) (by positivity)
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp hev
  refine ⟨k0, fun m hm l hl => ?_⟩
  have h1 : dist (u m t) (u m (e n)) ≤ L * |t - e n| := hu m t ht (e n) (he n)
  have h2 : dist (u m (e n)) x < ε / 4 := hk0 m hm
  have h3 : dist x (u l (e n)) < ε / 4 := by
    rw [dist_comm]
    exact hk0 l hl
  have h4 : dist (u l (e n)) (u l t) ≤ L * |e n - t| := hu l (e n) (he n) t ht
  have h5 : dist (u m t) (u l t) ≤
      L * |t - e n| + ε / 4 + ε / 4 + L * |e n - t| := by
    calc
      dist (u m t) (u l t) ≤ dist (u m t) (u m (e n)) + dist (u m (e n)) (u l t) :=
        dist_triangle _ _ _
      _ ≤ dist (u m t) (u m (e n)) +
          (dist (u m (e n)) x + dist x (u l t)) := by
        gcongr
        exact dist_triangle _ _ _
      _ ≤ dist (u m t) (u m (e n)) +
          (dist (u m (e n)) x + (dist x (u l (e n)) + dist (u l (e n)) (u l t))) := by
        gcongr
        exact dist_triangle _ _ _
      _ ≤ _ := by linarith
  have habs : |e n - t| = |t - e n| := abs_sub_comm _ _
  have hLδ : L * δ < ε / 4 := by
    rw [hδ]
    field_simp
    nlinarith
  have hbound : L * |t - e n| + ε / 4 + ε / 4 + L * |e n - t| < ε := by
    rw [habs]
    have hδle : L * |t - e n| ≤ L * δ := mul_le_mul_of_nonneg_left hn.le hL
    nlinarith [hδle, hLδ]
  exact hVε (lt_of_le_of_lt h5 hbound)
