module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AlphaCkErr
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PatchWiringTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceInBall
public import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmoothedEmbedding

@[expose] public section

open DifferentialGeometry.Analysis.Asymptotics DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section
open Set Filter Topology DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open Manifold DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem singleModelExplicit {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (K : ℕ) (H : FiniteVolumeHyperbolicModel.{u}) (wstar a : ℝ) {T : ℝ} (hT : 0 < T)
    (f : (j : ℕ) → (t : ℝ) → t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      H.Carrier → (postStage F.observation t).Carrier)
    (E : ℕ → ℝ × H.Carrier → H.Carrier) (η ρ : ℕ → ℝ) (ν : ℕ → ℕ)
    (hη : ∀ j, 0 ≤ η j) (hηt : Tendsto η atTop (𝓝 0)) (hρm : Monotone ρ)
    (hρ : Tendsto ρ atTop atTop) (hρpos : ∀ j, 0 < ρ j) (hν : Tendsto ν atTop atTop)
    (hE : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (E j))
    (hEb : ∀ j μ, ContMDiff (𝓡 3) (𝓡 3) ∞ (fun p => E j (μ, p)) ∧
      Function.Bijective (fun p => E j (μ, p)))
    (hE0 : ∀ j p, E j (0, p) = p)
    (hsupp : ∀ j μ p, p ∉ riemannianBallOf H.metric H.basepoint (4 * ρ j) → E j (μ, p) = p)
    (hispeed : ∀ j, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ p : H.Carrier,
      let v := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun r => E j (r, p)) μ (timeVector μ);
      H.metric.inner (E j (μ, p)) v v ≤ η j ^ 2)
    (hEclose : ∀ j, ∀ μ ∈ Icc (0 : ℝ) 1, ∀ k : ℕ, k ≤ ν j →
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        Geometry.Hyperbolic.ckErr H H.metric 1 (fun x => E j (μ, x)) k p ≤ η j)
    (hend : ∀ j (h1 : dyadicTime T (j + 1) ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)))
      (h2 : dyadicTime T (j + 1) ∈ Icc (dyadicTime T (j + 1)) (dyadicTime T (j + 1 + 1))),
      ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * ρ j), f j _ h1 (E j (1, p)) = f (j + 1) _ h2 p)
    (hacc : ∀ j t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
      Set.InjOn (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
      ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) k p < η j)
    (J₀ : ℕ)
    (hlift0 : ∀ j, J₀ ≤ j → ∀ (s : ℝ), s ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1)) →
      ∃ (n : ℕ) (first last : Fin ((F.tower.history n).eventCount + 1))
        (ordered : first ≤ last) (a b : ℝ) (_ : a < s) (_ : s < b)
        (_ : b ≤ (F.tower.history n).horizon)
        (stages : ∀ r : Icc (0 : ℝ) (F.tower.history n).horizon, (r : ℝ) ∈ Ioo a b →
          first ≤ (F.tower.history n).toHistory.activeStage r ∧
            (F.tower.history n).toHistory.activeStage r ≤ last)
        (φ : H.Carrier → (F.tower.history n).toHistory.backwardSurvivorDomain first last ordered),
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
        ∀ (r : Icc (0 : ℝ) (F.tower.history n).horizon) (hr : (r : ℝ) ∈ Ioo a b)
          (hrs : (r : ℝ) ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
          ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
          HEq ((F.tower.history n).toHistory.backwardSurvivorMap first last ordered
            ((F.tower.history n).toHistory.activeStage r) (stages r hr).1 (stages r hr).2 (φ p))
            (f j r hrs p))
    (hthick : ∀ j t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))) (μ : ℝ),
      ∀ y ∈ riemannianBallOf H.metric H.basepoint a, ∃ r : ℝ, 0 < r ∧
        curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr (lt_of_lt_of_le (dyadicTime_pos hT j) ht.1))
          (postMetric F.observation t)) (f j t ht (E j (μ, y))) = ENNReal.ofReal r ∧
        ENNReal.ofReal (wstar * r ^ 3) ≤ ballVolume (scaleMetric t⁻¹
          (inv_pos.mpr (lt_of_lt_of_le (dyadicTime_pos hT j) ht.1)) (postMetric F.observation t))
          (f j t ht (E j (μ, y))) r) :
    ∃ (θ : ℝ → ℝ) (start : ℝ) (hTs : T ≤ start) (α : ℝ → ℝ) (Ω : TopologicalSpace.Opens (ℝ × H.Carrier))
      (map : (t : ℝ) → start ≤ t → H.Carrier → (postStage F.observation t).Carrier),
      (∀ t (ht : start ≤ t), map t ht = smoothedPhysicalMap H T hT θ f E t (hTs.trans ht)) ∧
      (∀ s, θ s ∈ Icc (0 : ℝ) 1) ∧ (∀ s, s ≤ 7 / 4 → θ s = 0) ∧ (∀ s, 15 / 8 ≤ s → θ s = 1) ∧
      (∀ t, start ≤ t → 0 < α t) ∧ AntitoneOn α (Ici start) ∧
      (∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t, T ≤ t → α t < ε) ∧
      (∀ t (ht : start ≤ t), ContMDiffOn (𝓡 3) (𝓡 3) ∞ (map t ht) (sourceSlice Ω t)) ∧
      (∀ t (ht : start ≤ t),
        IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞ (fun x : sourceSlice Ω t => map t ht x)) ∧
      (∀ t, start ≤ t →
        riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹) ⊆ sourceSlice Ω t) ∧
      (∀ t (ht : start ≤ t), ∀ k : ℕ, k ≤ max K ⌈(α t)⁻¹⌉₊ →
        ∀ p ∈ riemannianBallOf H.metric H.basepoint (2 * (α t)⁻¹),
          Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (map t ht) k p < α t) ∧
      (∀ Ω' : TopologicalSpace.Opens (ℝ × H.Carrier), Ω' ≤ Ω →
        ∀ t (_ht : start ≤ t), ∀ x ∈ sourceSlice Ω' t,
          Nonempty (PersistentModelPatch F H start α (sourceSlice Ω') map t x)) ∧
      (∀ t (ht : start ≤ t), ∀ y ∈ riemannianBallOf H.metric H.basepoint a, ∃ r : ℝ, 0 < r ∧
        curvatureRadius (scaleMetric t⁻¹ (inv_pos.mpr ((hT.trans_le hTs).trans_le ht))
          (postMetric F.observation t)) (map t ht y) = ENNReal.ofReal r ∧
        ENNReal.ofReal (wstar * r ^ 3) ≤ ballVolume (scaleMetric t⁻¹
          (inv_pos.mpr ((hT.trans_le hTs).trans_le ht)) (postMetric F.observation t)) (map t ht y) r) := by
  classical
  obtain ⟨θ, B, hBpos, hθ, -, hθrange, hθ0, hθ1, hθderiv⟩ := exists_smoothingTheta
  have hacc2 : ∀ j t (ht : t ∈ Icc (dyadicTime T j) (dyadicTime T (j + 1))),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (f j t ht) (riemannianBallOf H.metric H.basepoint (4 * ρ j)) ∧
      ∀ k : ℕ, k ≤ ν j → ∀ p ∈ riemannianBallOf H.metric H.basepoint (4 * ρ j),
        Geometry.Hyperbolic.ckErr H (postMetric F.observation t) t⁻¹ (f j t ht) k p < η j :=
    fun j t ht => ⟨(hacc j t ht).1, (hacc j t ht).2.2⟩
  obtain ⟨start₀, α₀, hTs₀, hpos₀, hanti₀, hdec₀, hbud₀, hck₀⟩ :=
    exists_alpha_ckErr F H hT K B f E η ρ ν hηt hρ hν hEb hsupp hEclose hacc2
  obtain ⟨Ω₀, hΩ₀, hpatch₀⟩ := persistentModelPatch_of_windows_tail F H hT hTs₀ α₀ θ B hBpos.le hθ
    hθrange hθ0 hθ1 hθderiv f E η ρ ν hη hηt hρ hE (fun j μ => (hEb j μ).2) hE0 hsupp hispeed hend
    hacc2 hbud₀ J₀ hlift0
  obtain ⟨Ω'', hΩ''le, hΩ'', hsl⟩ := FiniteVolumeHyperbolicModel.exists_slice_in_ball H hT ρ hρm hρ Ω₀ hΩ₀
  choose τ hτ using hΩ''
  obtain ⟨startβ, β, hTsβ, hposβ, hantiβ, hdecβ, hkeyβ⟩ := exists_diagonal_alpha hT
    (fun m j => τ (2 * m) < dyadicTime T j)
    (fun m => eventually_atTop.1 ((dyadicTime_tendsto hT).eventually_gt_atTop (τ (2 * m))))
  obtain ⟨J1, hJ1⟩ : ∃ J : ℕ, ∀ j, J ≤ j → η j < 1 :=
    eventually_atTop.1 (hηt.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)))
  set start := max (max start₀ startβ) (dyadicTime T J1) with hstart_def
  have hs0 : start₀ ≤ start := (le_max_left _ _).trans (le_max_left _ _)
  have hsβ : startβ ≤ start := (le_max_right _ _).trans (le_max_left _ _)
  have hsJ : dyadicTime T J1 ≤ start := le_max_right _ _
  have hTs : T ≤ start := hTs₀.trans hs0
  have hstart : 0 < start := hT.trans_le hTs
  have hmain : ∀ t (ht : start ≤ t),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ (smoothedPhysicalMap H T hT θ f E t (hTs.trans ht))
        (sourceSlice Ω'' t) ∧
      IsSmoothEmbedding (𝓡 3) (𝓡 3) ∞
        (fun x : sourceSlice Ω'' t => smoothedPhysicalMap H T hT θ f E t (hTs.trans ht) x) := by
    intro t ht
    have hTt : T ≤ t := hTs.trans ht
    have hmem := dyadicIndex_mem hT hTt
    have hw : t ∈ Icc (dyadicTime T (dyadicIndex T t))
        (dyadicTime T (dyadicIndex T t + 1)) := ⟨hmem.1, hmem.2.le⟩
    have hj1 : η (dyadicIndex T t) < 1 :=
      hJ1 _ (le_dyadicIndex hT J1 (hsJ.trans ht))
    exact isSmoothEmbedding_comp_of_support H (postMetric F.observation t) t⁻¹
      (f (dyadicIndex T t) t hw)
      (fun p => E (dyadicIndex T t) (θ (t / dyadicTime T (dyadicIndex T t)), p))
      (ρ (dyadicIndex T t)) (hρpos _).le (hEb _ _).1 (hEb _ _).2 (hsupp _ _)
      (fun p hp => lt_of_le_of_lt
        (hEclose _ _ (hθrange _) 0 (Nat.zero_le _) p hp) hj1)
      (hacc _ t hw).1 (hacc _ t hw).2.1
      (fun p hp => lt_trans ((hacc _ t hw).2.2 0 (Nat.zero_le _) p hp) hj1)
      (sourceSlice Ω'' t) (hsl t hTt)
  have hαle : ∀ t, α₀ t ≤ max (α₀ t) (β t) := fun t => le_max_left _ _
  refine ⟨θ, start, hTs, fun t => max (α₀ t) (β t), Ω'',
    fun t ht => smoothedPhysicalMap H T hT θ f E t (hTs.trans ht), fun t ht => rfl, hθrange, hθ0, hθ1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _; exact lt_max_of_lt_left (hpos₀ t)
  · intro s hs t ht hst
    exact max_le_max (hanti₀ (hs0.trans hs) (hs0.trans ht) hst) (hantiβ (hsβ.trans hs) (hsβ.trans ht) hst)
  · intro ε hε
    obtain ⟨T1, h1⟩ := hdec₀ ε hε
    obtain ⟨T2, h2⟩ := hdecβ ε hε
    exact ⟨max T1 T2, fun t ht => max_lt (h1 t ((le_max_left _ _).trans ht))
      (h2 t ((le_max_right _ _).trans ht))⟩
  · exact fun t ht => (hmain t ht).1
  · exact fun t ht => (hmain t ht).2
  · intro t ht p hp
    obtain ⟨m, hm1, hβm, hP⟩ := hkeyβ t (hsβ.trans ht)
    have hTt : T ≤ t := hTs.trans ht
    have hτt : τ (2 * m) < t :=
      hP.trans_le (dyadicIndex_mem hT hTt).1
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hinv : (β t)⁻¹ = (m : ℝ) := by rw [hβm]; simp
    have hle : (max (α₀ t) (β t))⁻¹ ≤ (β t)⁻¹ := inv_anti₀ (hposβ t) (le_max_right _ _)
    refine hτ (2 * m) t hτt ?_
    refine riemannianBallOf_mono _ _ ?_ hp
    push_cast
    linarith
  · intro t ht k hk p hp
    have hTt : T ≤ t := hTs.trans ht
    have hmem := dyadicIndex_mem hT hTt
    have hw : t ∈ Icc (dyadicTime T (dyadicIndex T t))
        (dyadicTime T (dyadicIndex T t + 1)) := ⟨hmem.1, hmem.2.le⟩
    have hle : (max (α₀ t) (β t))⁻¹ ≤ (α₀ t)⁻¹ := inv_anti₀ (hpos₀ t) (hαle t)
    have hk' : k ≤ max K ⌈(α₀ t)⁻¹⌉₊ := hk.trans (max_le_max le_rfl (Nat.ceil_mono hle))
    have hp' : p ∈ riemannianBallOf H.metric H.basepoint (2 * (α₀ t)⁻¹) :=
      riemannianBallOf_mono _ _ (by linarith) hp
    exact lt_of_lt_of_le
      (hck₀ t (hs0.trans ht) _ (hθrange _) hw k hk' p hp') (hαle t)
  · intro Ω' hle t ht x hx
    obtain ⟨Pt⟩ := hpatch₀ Ω' (hle.trans hΩ''le) t (hs0.trans ht) x hx
    exact patch_mono hs0 (fun t ht => (hpos₀ t).le) (fun t _ => hαle t) Pt
  · intro t ht y hy
    have hTt : T ≤ t := hTs.trans ht
    have hmem := dyadicIndex_mem hT hTt
    exact hthick (dyadicIndex T t) t ⟨hmem.1, hmem.2.le⟩
      (θ (t / dyadicTime T (dyadicIndex T t))) y hy
end DifferentialGeometry.RicciFlow.LongTime
