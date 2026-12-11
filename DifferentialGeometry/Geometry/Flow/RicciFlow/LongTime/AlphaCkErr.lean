module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PartialPullbackComposition
public import DifferentialGeometry.Geometry.Hyperbolic.CkMetricLocalDiffeomorph
public import DifferentialGeometry.Geometry.Metric.Convergence.ReferenceChange
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.Asymptotics.DiagonalSelection
public import DifferentialGeometry.Geometry.Hyperbolic.IsotopyBall
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExteriorDiskFlow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

public section
section


set_option autoImplicit false

noncomputable section

open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hcomp (H : FiniteVolumeHyperbolicModel.{u}) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
        [IsManifold (𝓡 3) ∞ N] (g' : SmoothRiemannianMetric (𝓡 3) N) (c : ℝ)
        (f : H.Carrier → N) (E : H.Carrier → H.Carrier) (R : ℝ),
        ContMDiff (𝓡 3) (𝓡 3) ∞ E →
        Set.InjOn E (riemannianBallOf H.metric H.basepoint R) →
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ f (E '' riemannianBallOf H.metric H.basepoint R) →
        (∀ i : ℕ, i ≤ k → ∀ p ∈ riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H H.metric 1 E i p ≤ δ) →
        (∀ i : ℕ, i ≤ k → ∀ q ∈ E '' riemannianBallOf H.metric H.basepoint R,
          Geometry.Hyperbolic.ckErr H g' c f i q ≤ δ) →
        ∀ p ∈ riemannianBallOf H.metric H.basepoint R, Geometry.Hyperbolic.ckErr H g' c (f ∘ E) k p < ε := by
  obtain ⟨δa, hδa, habs⟩ := Geometry.Metric.Convergence.ckComp_abstract (E := EuclideanSpace ℝ (Fin 3)) (I := 𝓡 3) k
    (half_pos hε)
  refine ⟨min δa (1 / 2), lt_min hδa (by norm_num), ?_⟩
  intro N _ _ _ g' c f E R hEs hinjE hf hE hF p hp
  let U : TopologicalSpace.Opens H.Carrier :=
    ⟨riemannianBallOf H.metric H.basepoint R, Geometry.Metric.isOpen_riemannianBallOf H.metric H.basepoint R⟩
  have h0 : ∀ y ∈ (U : Set H.Carrier), Geometry.Hyperbolic.ckErr H H.metric 1 E 0 y < 1 := fun y hy =>
    lt_of_le_of_lt ((hE 0 (Nat.zero_le k) y hy).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨Φ, hsrc, hΦE, hmf⟩ := exists_partialDiffeomorph_of_ckErr0 H E hEs U hinjE h0
  subst hΦE
  have hU : (U : Set H.Carrier) ⊆ Φ.source := hsrc.symm.subset
  have hlt : ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Geometry.Hyperbolic.ckErr H g' c f 0 y < 1 := by
    intro y hy
    exact lt_of_le_of_lt ((hF 0 (Nat.zero_le k) y hy).trans (min_le_right _ _))
      (by norm_num)
  have hc : 0 < c := (ckErr0_immersion H g' c f (Φ p) (hlt (Φ p) ⟨p, hp, rfl⟩)).1
  have hinj : ∀ y ∈ (Φ : H.Carrier → H.Carrier) '' (U : Set H.Carrier),
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f y) :=
    fun y hy => (ckErr0_immersion H g' c f y (hlt y hy)).2
  have habs' : ∀ A gHat gBase : SmoothRiemannianMetric (𝓡 3) U,
      (∀ x : U, ∀ q : ℕ, q ≤ k →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q gHat gBase gBase x ≤
          min δa (1 / 2)) →
      (∀ x : U, ∀ q : ℕ, q ≤ k →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q A gHat gHat x ≤
          min δa (1 / 2)) →
      ∀ x : U, ∀ q : ℕ, q ≤ k →
        DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm (I := 𝓡 3) q A gBase gBase x ≤ ε / 2 :=
    fun A gHat gBase h1 h2 x q hq =>
      habs (N := U) isOpen_univ A gHat gBase
        (fun y _ r hr => (h1 y r hr).trans (min_le_left _ _))
        (fun y _ r hr => (h2 y r hr).trans (min_le_left _ _)) x (mem_univ x) q hq
  have := ckErr_comp_bridge H g' c hc f Φ U hU hmf hf hinj habs' hE hF k le_rfl p hp
  linarith

end DifferentialGeometry.RicciFlow.LongTime
end
end

open DifferentialGeometry.Analysis.Asymptotics DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem isotopy_image_ball (H : FiniteVolumeHyperbolicModel.{u}) (E : ℕ → ℝ × H.Carrier → H.Carrier)
    (ρ : ℕ → ℝ) (hEb : ∀ j μ, Function.Bijective (fun p => E j (μ, p)))
    (hsupp : ∀ j μ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * ρ j) → E j (μ, p) = p)
    (j : ℕ) (μ : ℝ) {R r : ℝ} (hρr : 4 * ρ j ≤ r) (hRr : R ≤ r) :
    (fun x => E j (μ, x)) '' riemannianBallOf H.metric H.basepoint R ⊆
      riemannianBallOf H.metric H.basepoint r := by
  rintro q ⟨x, hx, rfl⟩
  exact isotopy_mem_ball H (E j) (fun μ => (hEb j μ).1) (hsupp j) μ hρr
    (riemannianBallOf_mono _ _ hRr hx)

theorem smoothed_ckErr_threshold {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u}) {T : ℝ} (K : ℕ)
    (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      H.Carrier → (postStage F.observation t).Carrier)
    (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ)
    (hηt : Tendsto η atTop (𝓝 0)) (hρ : Tendsto ρ atTop atTop) (hν : Tendsto ν atTop atTop)
    (hEb : ∀ j μ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun p => E j (μ, p)) ∧
      Function.Bijective (fun p => E j (μ, p)))
    (hsupp : ∀ j μ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * ρ j) → E j (μ, p) = p)
    (hEclose : ∀ j, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, k ≤ ν j →
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        Geometry.Hyperbolic.ckErr H H.metric 1 (fun x => E j (μ, x)) k p ≤ η j)
    (hacc : ∀ j t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
      ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) k p < η j)
    (m : ℕ) (hm : 1 ≤ m) :
    ∃ J : ℕ, ∀ j, J ≤ j → ∀ μ ∈ Icc (0 : ℝ) 1,
      ∀ t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
      ∀ k : ℕ, k ≤ max K m → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * m),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (fun x => f j t ht (E j (μ, x))) k p <
          1 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < 1 / (m : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  have hQ : ∀ k : ℕ, ∀ᶠ j in atTop, ∀ μ ∈ Icc (0 : ℝ) 1,
      ∀ t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * m),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (fun x => f j t ht (E j (μ, x))) k p <
          1 / (m : ℝ) := by
    intro k
    obtain ⟨δ, hδ, hδc⟩ := hcomp H k hmpos
    filter_upwards [hηt.eventually (eventually_le_nhds hδ),
      hν.eventually (eventually_ge_atTop k),
      hρ.eventually (eventually_ge_atTop (2 * (m : ℝ)))] with j hηδ hνj hρj μ hμ t ht p hp
    have hball : ∀ q ∈ riemannianBallOf H.metric H.basepoint (2 * m),
        q ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j) := fun q hq =>
      riemannianBallOf_mono _ _ (by linarith) hq
    have hρ0 : (0 : ℝ) ≤ ρ j := by
      have : (0 : ℝ) ≤ 2 * m := by positivity
      linarith
    have himg : ∀ q ∈ (fun x => E j (μ, x)) '' riemannianBallOf H.metric H.basepoint (2 * m),
        q ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j) :=
      fun q hq => isotopy_image_ball H E ρ (fun j μ => (hEb j μ).2) hsupp j μ
        (by linarith) (by linarith) hq
    have hinjE : Set.InjOn (fun x => E j (μ, x)) (riemannianBallOf H.metric H.basepoint (2 * m)) :=
      (hEb j μ).2.1.injOn
    have hfs : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f j t ht)
        ((fun x => E j (μ, x)) '' riemannianBallOf H.metric H.basepoint (2 * m)) :=
      (hacc j t ht).1.mono himg
    exact hδc (postMetric F.observation t) t⁻¹ (f j t ht) (fun x => E j (μ, x)) (2 * m) (hEb j μ).1
      hinjE hfs
      (fun i hi q hq => (hEclose j μ hμ i (hi.trans hνj) q (hball q hq)).trans hηδ)
      (fun i hi q hq => ((hacc j t ht).2 i (hi.trans hνj) q (himg q hq)).le.trans hηδ) p hp
  obtain ⟨J, hJ⟩ := eventually_atTop.1
    ((Filter.eventually_all_finset (Finset.range (max K m + 1))).2 (fun k _ => hQ k))
  exact ⟨J, fun j hj μ hμ t ht k hk p hp =>
    hJ j hj k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) μ hμ t ht p hp⟩

theorem exists_alpha_ckErr {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (H : FiniteVolumeHyperbolicModel.{u}) {T : ℝ} (hT : 0 < T) (K : ℕ) (B : ℝ)
    (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      H.Carrier → (postStage F.observation t).Carrier)
    (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ)
    (hηt : Tendsto η atTop (𝓝 0)) (hρ : Tendsto ρ atTop atTop) (hν : Tendsto ν atTop atTop)
    (hEb : ∀ j μ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun p => E j (μ, p)) ∧
      Function.Bijective (fun p => E j (μ, p)))
    (hsupp : ∀ j μ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * ρ j) → E j (μ, p) = p)
    (hEclose : ∀ j, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, k ≤ ν j →
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        Geometry.Hyperbolic.ckErr H H.metric 1 (fun x => E j (μ, x)) k p ≤ η j)
    (hacc : ∀ j t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
      ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) k p < η j)
    :
    ∃ (start : ℝ) (α : ℝ → ℝ), T ≤ start ∧ (∀ t, 0 < α t) ∧ AntitoneOn α (Ici start) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T' : ℝ, ∀ t, T' ≤ t → α t < ε) ∧
      (∀ t, start ≤ t → 4 * B * η (dyadicIndex T t) < α t) ∧
      ∀ t, start ≤ t → ∀ μ ∈ Icc (0 : ℝ) 1,
        ∀ ht : t ∈ Icc (dyadicTime T (dyadicIndex T t))
          (dyadicTime T (dyadicIndex T t + 1)),
        ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹),
            Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹
              (fun x => f (dyadicIndex T t) t ht (E (dyadicIndex T t) (μ, x))) k p < α t := by
  classical
  have hth := smoothed_ckErr_threshold F H K f E η ρ ν hηt hρ hν hEb hsupp hEclose hacc
  obtain ⟨start, α, hstart, hpos, hanti, hdec, hkey⟩ := exists_diagonal_alpha hT
    (fun m j => 1 ≤ m → (4 * B * η j < 1 / (m : ℝ) ∧
      ∀ μ ∈ Icc (0 : ℝ) 1, ∀ t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
        ∀ k : ℕ, k ≤ max K m → ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * m),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (fun x => f j t ht (E j (μ, x))) k p <
            1 / (m : ℝ)))
    (fun m => by
      by_cases hm : 1 ≤ m
      · obtain ⟨J, hJ⟩ := hth m hm
        have hmpos : (0 : ℝ) < 1 / (m : ℝ) := by
          have : (0 : ℝ) < m := by exact_mod_cast hm
          positivity
        obtain ⟨J2, hJ2⟩ := eventually_atTop.1
          ((hηt.const_mul (4 * B)).eventually (eventually_lt_nhds (a := (4 * B) * 0) (b := 1 / (m : ℝ))
            (by simpa using hmpos)))
        exact ⟨max J J2, fun j hj _ => ⟨hJ2 j ((le_max_right _ _).trans hj),
          hJ j ((le_max_left _ _).trans hj)⟩⟩
      · exact ⟨0, fun j _ h => absurd h hm⟩)
  refine ⟨start, α, hstart, hpos, hanti, hdec, ?_, ?_⟩
  · intro t ht
    obtain ⟨m, hm, hαm, hP⟩ := hkey t ht
    rw [hαm]; exact (hP hm).1
  · intro t ht μ hμ hw k hk p hp
    obtain ⟨m, hm, hαm, hP⟩ := hkey t ht
    have hinv : (α t)⁻¹ = (m : ℝ) := by rw [hαm]; simp
    have hceil : ⌈(α t)⁻¹⌉₊ = m := by rw [hinv]; exact Nat.ceil_natCast m
    rw [hceil] at hk
    rw [hinv] at hp
    rw [hαm]
    exact (hP hm).2 μ hμ t hw k hk p hp

end DifferentialGeometry.RicciFlow.LongTime
