module

public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Metric.LocalChartDistance
public import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.SpanningDisk
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Set Manifold MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem riemannianEDistOf_restrictOpen_le_pathELength
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    {x y : U} {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc 0 1))
    (hmem : MapsTo γ (Icc 0 1) U) (hx : γ 0 = x) (hy : γ 1 = y) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    riemannianEDistOf (g.restrictOpen U) x y ≤ pathELength I γ 0 1 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : U → Type _) :=
    ⟨(g.restrictOpen U).toRiemannianMetric⟩
  let f : unitInterval → U := fun t => ⟨γ t, hmem t.property⟩
  have hfM : ContMDiff (𝓡∂ 1) I 1 ((Subtype.val : U → M) ∘ f) := by
    rw [← contMDiffOn_comp_projIcc_iff]
    apply hγ.congr
    intro t ht
    simp only [Function.comp_apply, f, projIcc_of_mem, ht]
  have hf : ContMDiff (𝓡∂ 1) I 1 f := by
    intro t
    exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
      (P := ContDiffWithinAtProp (𝓡∂ 1) I 1) f univ t).mp (hfM t)
  let δ : Path x y := ⟨⟨f, hf.continuous⟩, Subtype.ext hx, Subtype.ext hy⟩
  have hδ : CMDiff 1 δ := hf
  change riemannianEDist I x y ≤ _
  rw [riemannianEDist_def]
  refine (iInf₂_le δ hδ).trans_eq ?_
  have hint : (∫⁻ t, ‖mfderiv% δ t 1‖ₑ) =
      ∫⁻ t, ‖mfderiv% (δ.map continuous_subtype_val) t 1‖ₑ := by
    apply lintegral_congr
    intro t
    have hc := mfderiv_comp t
      (hasMFDerivAt_subtype_val (I := I) U (δ t)).mdifferentiableAt
      (hδ.mdifferentiableAt one_ne_zero)
    change mfderiv% (δ.map continuous_subtype_val) t = _ at hc
    rw [← ofReal_norm, ← ofReal_norm, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner]
    change ENNReal.ofReal (Real.sqrt ((g.restrictOpen U).inner (δ t)
      (mfderiv% δ t 1) (mfderiv% δ t 1))) =
      ENNReal.ofReal (Real.sqrt (g.inner ((δ.map continuous_subtype_val) t)
        (mfderiv% (δ.map continuous_subtype_val) t 1)
        (mfderiv% (δ.map continuous_subtype_val) t 1)))
    rw [hc, mfderiv_subtype_val]
    rfl
  rw [hint, lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
  apply pathELength_congr
  intro t ht
  simp only [Function.comp_apply, projIcc_of_mem, ht]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (p q : U) {r : ℝ} (hball : riemannianBallOf g p.val r ⊆ U)
    (hq : riemannianEDistOf g p q < ENNReal.ofReal r) :
    riemannianEDistOf (g.restrictOpen U) p q < ENNReal.ofReal r := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hq
  have hmaps : MapsTo γ (Icc 0 1) U :=
    mapsTo_of_riemannianEDistOf_add_pathELength_lt g p U (ENNReal.ofReal r) hball γ hγ
      (by rw [hγ0, riemannianEDistOf_self, zero_add]; exact hlen)
  exact (riemannianEDistOf_restrictOpen_le_pathELength g U hγ hmaps hγ0 hγ1).trans_lt
    hlen

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianEDistOf_restrictOpen_eq_of_ball_subset
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (p : M) (c : ℝ≥0)
    (hball : {q | riemannianEDistOf g p q < c} ⊆ U)
    (x y : U) (hx : riemannianEDistOf g p x < (c / 3 : ℝ≥0))
    (hy : riemannianEDistOf g p y < (c / 3 : ℝ≥0)) :
    riemannianEDistOf (g.restrictOpen U) x y = riemannianEDistOf g x y := by
  apply le_antisymm
  · let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    by_contra hnot
    have hd : riemannianEDistOf g x y < riemannianEDistOf (g.restrictOpen U) x y :=
      lt_of_not_ge hnot
    have hdsmall : riemannianEDistOf g x y <
        ((c / 3 : ℝ≥0) : ℝ≥0∞) + (c / 3 : ℝ≥0) := by
      have hx' : riemannianEDistOf g x p < (c / 3 : ℝ≥0) := by
        rwa [riemannianEDistOf_comm]
      exact (riemannianEDistOf_triangle g x p y).trans_lt (ENNReal.add_lt_add hx' hy)
    obtain ⟨γ, hγ0, hγ1, hγ, hlength⟩ :=
      exists_lt_of_riemannianEDist_lt (lt_min hd hdsmall)
    have hlen := lt_of_lt_of_le hlength (min_le_right _ _)
    have hstart : riemannianEDistOf g p (γ 0) < (c / 3 : ℝ≥0) := by rwa [hγ0]
    have hsum : ((c / 3 : ℝ≥0) : ℝ≥0∞) +
        (((c / 3 : ℝ≥0) : ℝ≥0∞) + (c / 3 : ℝ≥0)) = (c : ℝ≥0∞) := by
      exact_mod_cast (show c / 3 + (c / 3 + c / 3) = c by ring)
    have hmaps : MapsTo γ (Icc 0 1) U :=
      mapsTo_of_riemannianEDistOf_add_pathELength_lt g p U c hball γ hγ
        (by simpa only [hsum] using ENNReal.add_lt_add hstart hlen)
    have hbound := riemannianEDistOf_restrictOpen_le_pathELength g U hγ hmaps hγ0 hγ1
    exact (not_lt_of_ge hbound) (lt_of_lt_of_le hlength (min_le_left _ _))
  · exact riemannianEDistOf_le_restrictOpen g U x y

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_mem_nhds_riemannianEDistOf_restrictOpen_eq [RegularSpace M]
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) [T2Space U]
    (p : U) :
    ∃ V ∈ 𝓝 (p : M), ∀ x y : U, (x : M) ∈ V → (y : M) ∈ V →
      riemannianEDistOf (g.restrictOpen U) x y = riemannianEDistOf g x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  obtain ⟨c, hc, hball⟩ :=
    setOfPred_riemannianEDist_lt_subset_nhds I (U.isOpen.mem_nhds p.property)
  refine ⟨{q | riemannianEDistOf g p q < (c / 3 : ℝ≥0)}, ?_, ?_⟩
  · exact eventually_riemannianEDist_lt I (p : M) (by positivity)
  · intro x y hx hy
    exact riemannianEDistOf_restrictOpen_eq_of_ball_subset g U p c hball x y hx hy

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

private def diskSegmentPoint (x y : closedDisk) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : closedDisk :=
  ⟨(x : ℂ) + t • ((y : ℂ) - x), by
    have h := (convex_closedBall (0 : ℂ) 1) x.2 y.2 (sub_nonneg.mpr ht.2) ht.1
      (by ring : (1 - t) + t = 1)
    have heq : (1 - t) • (x : ℂ) + t • (y : ℂ) = (x : ℂ) + t • ((y : ℂ) - x) := by
      rw [smul_sub, sub_smul, one_smul]
      abel
    rwa [heq] at h⟩

private theorem exists_lipschitz_of_locally_lipschitz_closedDisk {Y : Type*} [PseudoEMetricSpace Y]
    (f : closedDisk → Y)
    (hloc : ∀ z : closedDisk, ∃ s ∈ 𝓝 z, ∃ K : ℝ≥0, ∀ x ∈ s, ∀ y ∈ s,
      edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y) :
    ∃ K : ℝ≥0, ∀ x y : closedDisk, edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y := by
  choose s hs K hK using hloc
  have hε : ∀ z : closedDisk, ∃ ε > 0, ball z ε ⊆ s z := fun z => Metric.mem_nhds_iff.mp (hs z)
  choose ε hεpos hεs using hε
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : closedDisk => ball z (ε z))
    (fun z => isOpen_ball) (fun z _ => mem_iUnion.mpr ⟨z, mem_ball_self (hεpos z)⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun i : t => ball (i : closedDisk)
    (ε i)) isCompact_univ (fun i => isOpen_ball) (by
      intro x _
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)
  let Km : ℝ≥0 := t.sup K
  have hunif : ∀ x y : closedDisk, dist x y < δ → edist (f x) (f y) ≤ (Km : ℝ≥0∞) * edist x y := by
    intro x y hxy
    obtain ⟨i, hi⟩ := hleb x (mem_univ x)
    have hx : x ∈ s i := hεs i (hi (mem_ball_self hδ))
    have hy : y ∈ s i := hεs i (hi (by rw [mem_ball, dist_comm]; exact hxy))
    refine (hK i x hx y hy).trans ?_
    gcongr
    exact Finset.le_sup (f := K) i.2
  refine ⟨Km, fun x y => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / δ)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg dist_nonneg hδ.le) hn
  have hstep : dist x y / n < δ := by
    rw [div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  have hmem : ∀ k : ℕ, k ≤ n → (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨div_nonneg (Nat.cast_nonneg k) hnpos.le,
      (div_le_one hnpos).mpr (by exact_mod_cast hk)⟩
  have hind : ∀ k : ℕ, ∀ hk : k ≤ n,
      edist (f x) (f (diskSegmentPoint x y ((k : ℝ) / n) (hmem k hk))) ≤
        (Km : ℝ≥0∞) * ENNReal.ofReal (k * (dist x y / n)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 : diskSegmentPoint x y ((0 : ℕ) / n) (hmem 0 hk) = x := by
        apply Subtype.ext
        simp [diskSegmentPoint]
      rw [h0, edist_self]
      exact zero_le
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      have hd : dist (diskSegmentPoint x y ((k : ℝ) / n) (hmem k hk'))
          (diskSegmentPoint x y (((k + 1 : ℕ) : ℝ) / n) (hmem (k + 1) hk)) =
          dist x y / n := by
        rw [show dist (diskSegmentPoint x y ((k : ℝ) / n) (hmem k hk'))
            (diskSegmentPoint x y (((k + 1 : ℕ) : ℝ) / n) (hmem (k + 1) hk)) =
            |(k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n| * dist x y from by
          change dist ((x : ℂ) + ((k : ℝ) / n) • ((y : ℂ) - x))
            ((x : ℂ) + (((k + 1 : ℕ) : ℝ) / n) • ((y : ℂ) - x)) = _
          rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
            ← dist_eq_norm, dist_comm]
          rfl]
        have : |(k : ℝ) / n - ((k + 1 : ℕ) : ℝ) / n| = 1 / n := by
          rw [Nat.cast_succ, ← sub_div, abs_div, abs_of_pos hnpos]
          norm_num
        rw [this]
        ring
      calc edist (f x) (f (diskSegmentPoint x y (((k + 1 : ℕ) : ℝ) / n) (hmem (k + 1) hk)))
          ≤ edist (f x) (f (diskSegmentPoint x y ((k : ℝ) / n) (hmem k hk'))) +
            edist (f (diskSegmentPoint x y ((k : ℝ) / n) (hmem k hk')))
              (f (diskSegmentPoint x y (((k + 1 : ℕ) : ℝ) / n) (hmem (k + 1) hk))) :=
            edist_triangle _ _ _
        _ ≤ (Km : ℝ≥0∞) * ENNReal.ofReal (k * (dist x y / n)) +
            (Km : ℝ≥0∞) * ENNReal.ofReal (dist x y / n) := by
            gcongr
            · exact ih hk'
            · refine (hunif _ _ (by rw [hd]; exact hstep)).trans ?_
              rw [edist_dist, hd]
        _ = (Km : ℝ≥0∞) * ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * (dist x y / n)) := by
            rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2
            push_cast
            ring
  have hfin := hind n le_rfl
  have hn1 : diskSegmentPoint x y ((n : ℝ) / n) (hmem n le_rfl) = y := by
    apply Subtype.ext
    change (x : ℂ) + ((n : ℝ) / n) • ((y : ℂ) - x) = y
    rw [div_self hnpos.ne', one_smul]
    abel
  rw [hn1] at hfin
  have hval : (n : ℝ) * (dist x y / n) = dist x y := by
    field_simp
  rw [hval, ← edist_dist] at hfin
  exact hfin

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_lipschitz_liftToOpen [T3Space N] (G : SmoothRiemannianMetric I N)
    (O : TopologicalSpace.Opens N) {V : C(closedDisk, N)} (hVO : Set.range V ⊆ O) {L : ℝ≥0}
    (hV : ∀ z w, riemannianEDistOf G (V z) (V w) ≤ (L : ℝ≥0∞) * edist z w) :
    ∃ K : ℝ≥0, ∀ z w, riemannianEDistOf (G.restrictOpen O)
      (⟨V z, hVO (mem_range_self z)⟩ : O) (⟨V w, hVO (mem_range_self w)⟩ : O) ≤
        (K : ℝ≥0∞) * edist z w := by
  let : RiemannianBundle (TangentSpace I : N → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : N → Type _) :=
    ⟨G.inner, G.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace N := .ofRiemannianMetric I N
  let : RiemannianBundle (TangentSpace I : O → Type _) :=
    ⟨(G.restrictOpen O).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : O → Type _) :=
    ⟨(G.restrictOpen O).inner, (G.restrictOpen O).contMDiff.continuous, fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace O := .ofRiemannianMetric I O
  obtain ⟨K, hK⟩ := exists_lipschitz_of_locally_lipschitz_closedDisk
    (fun z : closedDisk => (⟨V z, hVO (mem_range_self z)⟩ : O)) (fun z => by
      obtain ⟨W, hW, heq⟩ := DifferentialGeometry.Geometry.Metric.exists_mem_nhds_riemannianEDistOf_restrictOpen_eq G O
        (⟨V z, hVO (mem_range_self z)⟩ : O)
      refine ⟨V ⁻¹' W, V.continuous.continuousAt.preimage_mem_nhds hW, L, fun x hx y hy => ?_⟩
      change riemannianEDistOf (G.restrictOpen O) ⟨V x, hVO (mem_range_self x)⟩
        ⟨V y, hVO (mem_range_self y)⟩ ≤ _
      rw [heq ⟨V x, hVO (mem_range_self x)⟩ ⟨V y, hVO (mem_range_self y)⟩ hx hy]
      exact hV x y)
  exact ⟨K, fun z w => hK z w⟩

end DifferentialGeometry.Geometry

namespace DifferentialGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem riemannianEDistOf_restrictOpen_eq_of_mem_ball
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (x y : U) {ρ : ℝ}
    (hball : riemannianBallOf g x.val ρ ⊆ U)
    (hy : riemannianEDistOf g x.val y.val < ENNReal.ofReal ρ) :
    riemannianEDistOf (g.restrictOpen U) x y = riemannianEDistOf g x.val y.val := by
  apply le_antisymm
  · by_contra hn
    have hlt := lt_of_not_ge hn
    obtain ⟨c, hc, hcu⟩ := exists_between (lt_min hlt hy)
    have hcρ : c < ENNReal.ofReal ρ := hcu.trans_le (min_le_right _ _)
    have hcfin : c ≠ ⊤ := ne_top_of_lt hcρ
    have hcr : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hcfin
    have hrρ : c.toReal ≤ ρ := by
      apply (ENNReal.ofReal_le_ofReal_iff ?_).mp
      · rw [hcr]
        exact hcρ.le
      · exact (ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hy)).le
    have hsub : riemannianBallOf g x.val c.toReal ⊆ U :=
      (riemannianBallOf_mono _ _ hrρ).trans hball
    have hh := Geometry.Metric.riemannianEDistOf_restrictOpen_lt_of_riemannianBallOf_subset
      g U x y hsub (by rw [hcr]; exact hc)
    rw [hcr] at hh
    exact (not_lt_of_ge (hcu.trans_le (min_le_left _ _)).le) hh
  · exact riemannianEDistOf_le_restrictOpen g U x y

end DifferentialGeometry
