module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Analysis.SpecificLimits.Basic
public import DifferentialGeometry.Topology.Connected.TwoComponentPartition
public import DifferentialGeometry.Topology.Manifold.IntervalReflection

@[expose] public section

noncomputable section
open Set Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology

theorem exists_interval_product_with_labeled_ends
    {E F H G W B M : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace W] [ChartedSpace H W]
    [TopologicalSpace B] [ChartedSpace G B] [CompactSpace B] [Nonempty B]
    [TopologicalSpace M] [T2Space M]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    [BoundarylessManifold J B]
    (D : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞)
    (ι : W → M) (hι : Continuous ι) (hinj : Function.Injective ι)
    (S₀ S₁ : Set M) (hS₀ : IsPreconnected S₀) (hS₁ : IsPreconnected S₁)
    (hbdy : ι '' I.boundary W = S₀ ∪ S₁) :
    ∃ D' : Diffeomorph (J.prod (𝓡∂ 1)) I (B × unitInterval) W ∞,
      range (fun p : B => ι (D' (p, 0))) = S₀ ∧
      range (fun p : B => ι (D' (p, 1))) = S₁ := by
  let A₀ := range (fun p : B => ι (D (p, 0)))
  let A₁ := range (fun p : B => ι (D (p, 1)))
  have hc (t : unitInterval) : Continuous (fun p : B => ι (D (p, t))) :=
    hι.comp (D.continuous.comp (continuous_id.prodMk continuous_const))
  have hclosed₀ : IsClosed A₀ := (isCompact_range (hc 0)).isClosed
  have hclosed₁ : IsClosed A₁ := (isCompact_range (hc 1)).isClosed
  have hnonempty₀ : A₀.Nonempty := range_nonempty _
  have hnonempty₁ : A₁.Nonempty := range_nonempty _
  have hd : Disjoint A₀ A₁ := by
    apply disjoint_left.mpr
    rintro _ ⟨p, hp⟩ ⟨q, hq⟩
    have h := congrArg Prod.snd (D.injective (hinj (hp.trans hq.symm)))
    exact zero_ne_one h
  have hends : I.boundary W = range (fun p : B => D (p, 0)) ∪
      range (fun p : B => D (p, 1)) := by
    rw [← D.image_boundary (show (∞ : ℕ∞ω) ≠ 0 by decide)]
    rw [J.boundary_of_boundaryless_left, boundary_Icc]
    ext w
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      rcases ht with ht | ht
      · have ht : t = ⊥ := by simpa using ht
        subst t
        exact Or.inl ⟨p, rfl⟩
      · have ht : t = ⊤ := by simpa using ht
        subst t
        exact Or.inr ⟨p, rfl⟩
    · rintro (⟨p, rfl⟩ | ⟨p, rfl⟩)
      · exact ⟨(p, (0 : unitInterval)), ⟨mem_univ _, Or.inl rfl⟩, rfl⟩
      · exact ⟨(p, (1 : unitInterval)), ⟨mem_univ _, Or.inr rfl⟩, rfl⟩
  have hcover : S₀ ∪ S₁ = A₀ ∪ A₁ := by
    rw [← hbdy, hends, image_union, ← range_comp, ← range_comp]
    rfl
  rcases eq_or_eq_of_two_preconnected_closed_partitions hS₀ hS₁ hnonempty₀ hnonempty₁
    hclosed₀ hclosed₁ hd hcover with h | h
  · exact ⟨D, h.1.symm, h.2.symm⟩
  · let R := (Diffeomorph.refl J B ∞).prodCongr
      DifferentialGeometry.Topology.Manifold.unitIntervalReflection
    refine ⟨R.trans D, ?_, ?_⟩
    · change range (fun p : B => ι (D (p, unitInterval.symm 0))) = S₀
      simpa only [unitInterval.symm_zero] using h.1.symm
    · change range (fun p : B => ι (D (p, unitInterval.symm 1))) = S₁
      simpa only [unitInterval.symm_one] using h.2.symm

theorem exists_mem_Ioo_of_isOpen_prod_Icc {X : Type*} [TopologicalSpace X]
    {U : Set (X × Icc (0 : ℝ) 1)} (hU : IsOpen U)
    {x : X} {t : Icc (0 : ℝ) 1} (hxt : (x, t) ∈ U) :
    ∃ s : Icc (0 : ℝ) 1, (x, s) ∈ U ∧ 0 < (s : ℝ) ∧ (s : ℝ) < 1 := by
  let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 / 2 := fun n => by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [n.cast_nonneg (α := ℝ)]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  let s : ℕ → Icc (0 : ℝ) 1 := fun n =>
    ⟨(t : ℝ) * (1 - c n) + c n / 2, by
      have := hc0 n
      have := hc1 n
      constructor <;> nlinarith⟩
  have hs : ∀ n, 0 < (s n : ℝ) ∧ (s n : ℝ) < 1 := fun n => by
    have := hc0 n
    have := hc1 n
    change 0 < (t : ℝ) * (1 - c n) + c n / 2 ∧ (t : ℝ) * (1 - c n) + c n / 2 < 1
    constructor <;> nlinarith
  have hc : Filter.Tendsto c Filter.atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    refine h.congr (fun n => ?_)
    simp only [Function.comp_apply, c]
    push_cast
    ring
  have hsT : Filter.Tendsto s Filter.atTop (𝓝 t) := by
    rw [tendsto_subtype_rng]
    have h : Filter.Tendsto (fun n => (t : ℝ) * (1 - c n) + c n / 2) Filter.atTop
        (𝓝 ((t : ℝ) * (1 - 0) + 0 / 2)) :=
      ((tendsto_const_nhds.sub hc).const_mul (t : ℝ)).add (hc.div_const (2 : ℝ))
    simpa using h
  have hev : ∀ᶠ n in Filter.atTop, (x, s n) ∈ U :=
    ((continuous_const.prodMk continuous_id).tendsto t |>.comp hsT) (hU.mem_nhds hxt)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨s n, hn, hs n⟩

end DifferentialGeometry.Topology
