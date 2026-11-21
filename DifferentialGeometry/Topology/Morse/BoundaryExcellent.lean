module

public import DifferentialGeometry.Topology.Manifold.Boundary.RegularBand
public import DifferentialGeometry.Topology.Manifold.Boundary.SublevelDiffeomorph
public import DifferentialGeometry.Topology.Morse.Affine
public import DifferentialGeometry.Topology.Morse.BoundaryMorse
public import DifferentialGeometry.Topology.Morse.Excellent

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Function Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Morse
section
variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_excellent_morse_boundary_definingFunction :
    ∃ (r : M → ℝ) (W : TopologicalSpace.Opens M), ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ r ∧
      (∀ x, 0 ≤ r x) ∧ (∀ x, r x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x) ∧
      (∀ x, (𝓡∂ n).IsInteriorPoint x → 0 < r x) ∧ (𝓡∂ n).boundary M ⊆ W ∧
      (∀ x, IsCriticalPointAt (𝓡∂ n) r x →
        (𝓡∂ n).IsInteriorPoint x ∧ IsNondegenerateCriticalPointAt (𝓡∂ n) r x) ∧
      {x : M | IsCriticalPointAt (𝓡∂ n) r x}.Finite ∧
      InjOn r {x | IsCriticalPointAt (𝓡∂ n) r x} ∧
      ∃ V : (y : M) → TangentSpace (𝓡∂ n) y,
        ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle (𝓡∂ n) M)) ∧
        IsCompact (tsupport V) ∧
        (∀ y ∈ W, (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) r y) (V y) = (1 : ℝ)) ∧
        ∀ y : BoundaryManifold (𝓡∂ n) M,
          0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (V y) := by
  obtain ⟨f,O,hf,_,hfzero,hfpos,hBO,hfnd,hfcrit,V,hV,hVc,hunit,hVpos⟩ :=
    exists_morse_boundary_definingFunction (M := M) (n := n)
  obtain ⟨r,hr,⟨N,hN,hBN,heq⟩,hrpos,hrcrit,hrinj,hrnd,_⟩ :=
    exists_positive_relative_excellent_morse hf hfcrit (fun x hx => (hfnd x hx).2)
      ((𝓡∂ n).isOpen_interior (n := ∞) (by simp)) (fun x hx => (hfnd x hx).1)
      (fun _ hx => hx) (Subset.refl _) hfpos
  have hrfinite : {x : M | IsCriticalPointAt (𝓡∂ n) r x}.Finite := hrcrit.symm ▸ hfcrit
  have hrnd' : ∀ x, IsCriticalPointAt (𝓡∂ n) r x →
      (𝓡∂ n).IsInteriorPoint x ∧ IsNondegenerateCriticalPointAt (𝓡∂ n) r x := by
    intro x hx
    exact ⟨(hfnd x ((Set.ext_iff.mp hrcrit x).mp hx)).1,hrnd x hx⟩
  have hBN' : (𝓡∂ n).boundary M ⊆ N := by
    simpa only [ModelWithCorners.compl_interior] using hBN
  have hrzero : ∀ x, r x = 0 ↔ (𝓡∂ n).IsBoundaryPoint x := by
    intro x
    constructor
    · intro hx
      by_contra hb
      have hp := hrpos x (((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).mpr hb)
      exact (ne_of_gt hp) hx
    · intro hb
      exact (heq (hBN' hb)).trans ((hfzero x).mpr hb)
  have hrn : ∀ x, 0 ≤ r x := by
    intro x
    rcases (𝓡∂ n).isInteriorPoint_or_isBoundaryPoint x with hi | hb
    · exact (hrpos x hi).le
    · exact le_of_eq ((hrzero x).mpr hb).symm
  let W : TopologicalSpace.Opens M := ⟨(O : Set M) ∩ N,O.isOpen.inter hN⟩
  refine ⟨r,W,hr,hrn,hrzero,hrpos,(fun x hx => ⟨hBO hx,hBN' hx⟩),hrnd',hrfinite,hrinj,V,hV,hVc,?_,hVpos⟩
  intro y hy
  have hlocal : r =ᶠ[𝓝 y] f := by
    filter_upwards [hN.mem_nhds hy.2] with z hz
    exact heq hz
  have hd : mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) r y = mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y := hlocal.mfderiv_eq
  exact (congrArg (fun L : TangentSpace (𝓡∂ n) y →L[ℝ] ℝ => L (V y)) hd).trans (hunit y hy.1)
end

section
variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_relative_excellent_morse_sublevel_thresholds (b : ℝ) :
    ∃ (f : M → ℝ) (a c₀ : ℝ) (W : TopologicalSpace.Opens M),
      ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f ∧ a < c₀ ∧ c₀ < b ∧
      (∀ x, a < f x ∧ f x ≤ b) ∧ f ⁻¹' Iic a = ∅ ∧ f ⁻¹' {b} = (𝓡∂ n).boundary M ∧
      (𝓡∂ n).boundary M ⊆ W ∧ f ⁻¹' Icc c₀ b ⊆ W ∧
      (∀ x, IsCriticalPointAt (𝓡∂ n) f x →
        (𝓡∂ n).IsInteriorPoint x ∧ IsNondegenerateCriticalPointAt (𝓡∂ n) f x ∧ f x < c₀) ∧
      (∀ x, f x = c₀ → ¬ IsCriticalPointAt (𝓡∂ n) f x) ∧
      {x : M | IsCriticalPointAt (𝓡∂ n) f x}.Finite ∧
      InjOn f {x | IsCriticalPointAt (𝓡∂ n) f x} ∧
      (∀ x, f x ≤ c₀ → (𝓡∂ n).IsInteriorPoint x) ∧
      ∃ V : (y : M) → TangentSpace (𝓡∂ n) y,
        ContMDiff (𝓡∂ n) (𝓡∂ n).tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle (𝓡∂ n) M)) ∧
        IsCompact (tsupport V) ∧
        (∀ y ∈ W, (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y) (V y) = (-1 : ℝ)) ∧
        ∀ y : BoundaryManifold (𝓡∂ n) M,
          0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)) (V y) := by
  obtain ⟨r,W,hr,hrn,hrzero,hrpos,hBW,hrnd,hrfinite,hrinj,V,hV,hVc,hunit,hVpos⟩ :=
    exists_excellent_morse_boundary_definingFunction (M := M) (n := n)
  let f : M → ℝ := fun x => b - r x
  have hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f := contMDiff_const.sub hr
  obtain ⟨δ,hδ,hsmall,hcritical,_⟩ := DifferentialGeometry.Manifold.Boundary.exists_regular_boundary_band
    hr.continuous hrpos W.isOpen hBW hunit
  let c₀ : ℝ := b - δ
  have hc₀ : c₀ < b := by dsimp [c₀]; linarith
  obtain ⟨A,hA⟩ := (isCompact_range hf.continuous).bddBelow
  let a : ℝ := min (A - 1) (c₀ - 1)
  have ha : a < c₀ := lt_of_le_of_lt (min_le_right _ _) (sub_one_lt _)
  have hax : ∀ x, a < f x := fun x =>
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le (sub_one_lt _) (hA (mem_range_self x)))
  have hfb : ∀ x, f x ≤ b := fun x => sub_le_self b (hrn x)
  have hcrit : ∀ x, IsCriticalPointAt (𝓡∂ n) f x → IsCriticalPointAt (𝓡∂ n) r x :=
    fun x hx => (isCriticalPointAt_const_sub_iff (hr.mdifferentiableAt (by simp)) b).mp hx
  have hcritlt : ∀ x, IsCriticalPointAt (𝓡∂ n) f x → f x < c₀ := by
    intro x hx
    have hd := hcritical x (hcrit x hx)
    dsimp [f,c₀]
    linarith
  have hband : f ⁻¹' Icc c₀ b ⊆ W := by
    intro x hx
    apply hsmall
    change r x ≤ δ
    have hh := hx.1
    dsimp [f,c₀] at hh
    linarith
  have hlevel : f ⁻¹' {b} = (𝓡∂ n).boundary M := by
    ext x
    change (b - r x ∈ ({b} : Set ℝ)) ↔ (𝓡∂ n).IsBoundaryPoint x
    rw [mem_singleton_iff,← hrzero x]
    constructor <;> intro h <;> linarith
  have hfinite : {x : M | IsCriticalPointAt (𝓡∂ n) f x}.Finite :=
    hrfinite.subset (fun x hx => hcrit x hx)
  have hfinj : InjOn f {x | IsCriticalPointAt (𝓡∂ n) f x} := by
    intro x hx y hy hxy
    apply hrinj (hcrit x hx) (hcrit y hy)
    change b-r x=b-r y at hxy
    linarith
  have htopint : ∀ x, f x ≤ c₀ → (𝓡∂ n).IsInteriorPoint x := by
    intro x hx
    apply ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    intro hb
    have hz : r x = 0 := (hrzero x).mpr hb
    have hfx : f x = b := by simp [f,hz]
    exact (not_le_of_gt hc₀) (hfx ▸ hx)
  refine ⟨f,a,c₀,W,hf,ha,hc₀,(fun x => ⟨hax x,hfb x⟩),?_,hlevel,hBW,hband,?_,?_,hfinite,hfinj,htopint,V,hV,hVc,?_,hVpos⟩
  · exact eq_empty_iff_forall_notMem.mpr (fun x hx => not_le_of_gt (hax x) hx)
  · intro x hx
    have hh := hrnd x (hcrit x hx)
    exact ⟨hh.1,(isNondegenerateCriticalPointAt_const_sub_iff hr hh.1 b).mpr hh.2,hcritlt x hx⟩
  · intro x hx hc
    exact (ne_of_lt (hcritlt x hc)) hx
  · intro y hy
    have hd := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (V y))
      (DifferentialGeometry.Manifold.mfderiv_const_sub_real (x := y) (hr.mdifferentiableAt (by simp)) b)
    change (mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f y) (V y) = -(mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) r y) (V y) at hd
    exact hd.trans (congrArg Neg.neg (hunit y hy))
end

section
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_relative_excellent_morse_sublevel_diffeomorph (b : ℝ) :
    ∃ (f : M → ℝ) (a t c₀ : ℝ) (W : TopologicalSpace.Opens M)
      (hf : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
      (hreg : ∀ x, f x = c₀ → mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f x ≠ 0)
      (hi : {x | f x ≤ c₀} ⊆ (𝓡∂ (n + 1)).interior M),
      let _ := DifferentialGeometry.Manifold.RegularLevel.interiorSublevelChartedSpace (𝓡∂ (n + 1))
        (EuclideanSpace.equiv (Fin (n + 1)) ℝ) hf hreg hi
      ∃ d : M ≃ₘ⟮𝓡∂ (n + 1), morseModelWithCornersHalfSpace n⟯ {x : M // f x ≤ c₀},
        a < t ∧ t < c₀ ∧ c₀ < b ∧
        (∀ x, a < f x ∧ f x ≤ b) ∧ f ⁻¹' Iic a = ∅ ∧
        f ⁻¹' {b} = (𝓡∂ (n + 1)).boundary M ∧
        (𝓡∂ (n + 1)).boundary M ⊆ W ∧ f ⁻¹' Icc c₀ b ⊆ W ∧
        (∀ x, IsCriticalPointAt (𝓡∂ (n + 1)) f x →
          (𝓡∂ (n + 1)).IsInteriorPoint x ∧
          IsNondegenerateCriticalPointAt (𝓡∂ (n + 1)) f x ∧ f x < t) ∧
        {x : M | IsCriticalPointAt (𝓡∂ (n + 1)) f x}.Finite ∧
        InjOn f {x | IsCriticalPointAt (𝓡∂ (n + 1)) f x} ∧
        (∀ x, f x ≤ t → (d x : M) = x) ∧
        (∀ x, IsCriticalPointAt (𝓡∂ (n + 1)) f x →
          (fun y => (d y : M)) =ᶠ[𝓝 x] id) ∧
        (∀ p : BoundaryManifold (𝓡∂ (n + 1)) M, f (d p : M) = c₀) ∧
        ∃ V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y,
          ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
            (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) ∧
          IsCompact (tsupport V) ∧
          (∀ y ∈ W, (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f y) (V y) = (-1 : ℝ)) ∧
          ∀ y : BoundaryManifold (𝓡∂ (n + 1)) M,
            0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V y) := by
  obtain ⟨f, a, t, W, hf, hat, htb, hbound, hempty, hlevel, hBW, hband,
    hcrit, _, hfinite, hinj, _, V, hV, hVc, hunit, hVpos⟩ :=
    exists_relative_excellent_morse_sublevel_thresholds (M := M) (n := n + 1) b
  have hboundary (p : BoundaryManifold (𝓡∂ (n + 1)) M) : f p = b := by
    have hh : (p : M) ∈ f ⁻¹' {b} := hlevel.symm ▸ p.property
    exact mem_singleton_iff.mp hh
  have hinterior : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → f x < b := by
    intro x hx
    apply lt_of_le_of_ne (hbound x).2
    intro he
    have hb : x ∈ (𝓡∂ (n + 1)).boundary M := hlevel ▸ (show x ∈ f ⁻¹' {b} from he)
    exact ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint x).mp hx hb
  obtain ⟨c₀, htc, hcb, _, hreg, hi, d, hfix, hdb⟩ :=
    DifferentialGeometry.Manifold.Boundary.exists_regular_top_sublevel_diffeomorph
      hV hVpos W hBW hf hboundary hinterior hunit htb
  refine ⟨f, a, t, c₀, W, hf, hreg, hi, d, hat, htc, hcb, hbound, hempty,
    hlevel, hBW, ?_, hcrit, hfinite, hinj, hfix, ?_, hdb, V, hV, hVc, hunit, hVpos⟩
  · intro x hx
    exact hband ⟨htc.le.trans hx.1, hx.2⟩
  · intro x hx
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      (isOpen_Iio.mem_nhds (hcrit x hx).2.2)] with y hy
    exact hfix y (show f y ≤ t from hy.le)
end

section
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_relative_excellent_morse_sublevel_homeomorph (b : ℝ) :
    ∃ (f : M → ℝ) (a c₀ : ℝ) (W : TopologicalSpace.Opens M),
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ a < c₀ ∧ c₀ < b ∧
      (∀ x, a < f x ∧ f x ≤ b) ∧ f ⁻¹' Iic a = ∅ ∧ f ⁻¹' {b} = (𝓡∂ (n + 1)).boundary M ∧
      (𝓡∂ (n + 1)).boundary M ⊆ W ∧ f ⁻¹' Icc c₀ b ⊆ W ∧
      (∀ x, IsCriticalPointAt (𝓡∂ (n + 1)) f x →
        (𝓡∂ (n + 1)).IsInteriorPoint x ∧ IsNondegenerateCriticalPointAt (𝓡∂ (n + 1)) f x ∧ f x < c₀) ∧
      (∀ x, f x = c₀ → ¬ IsCriticalPointAt (𝓡∂ (n + 1)) f x) ∧
      {x : M | IsCriticalPointAt (𝓡∂ (n + 1)) f x}.Finite ∧
      InjOn f {x | IsCriticalPointAt (𝓡∂ (n + 1)) f x} ∧
      (∀ x, f x ≤ c₀ → (𝓡∂ (n + 1)).IsInteriorPoint x) ∧
      Nonempty (M ≃ₜ SublevelSpace f c₀) ∧
      ∃ V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y,
        ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞ (fun y => (⟨y,V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)) ∧
        IsCompact (tsupport V) ∧
        (∀ y ∈ W, (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) f y) (V y) = (-1 : ℝ)) ∧
        ∀ y : BoundaryManifold (𝓡∂ (n + 1)) M,
          0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V y) := by
  obtain ⟨f, a, t, c₀, W, hf, hreg, hi, d, hat, htc, hcb, hbound, hempty,
    hlevel, hBW, hband, hcrit, hfinite, hinj, _, _, _, V, hV, hVc, hunit, hVpos⟩ :=
    exists_relative_excellent_morse_sublevel_diffeomorph (M := M) (n := n) b
  let _ := DifferentialGeometry.Manifold.RegularLevel.interiorSublevelChartedSpace (𝓡∂ (n + 1))
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ) hf hreg hi
  refine ⟨f, a, c₀, W, hf, hat.trans htc, hcb, hbound, hempty, hlevel, hBW, hband,
    ?_, hreg, hfinite, hinj, (fun x hx => hi hx), ⟨d.toHomeomorph⟩, V, hV, hVc, hunit, hVpos⟩
  intro x hx
  exact ⟨(hcrit x hx).1, (hcrit x hx).2.1, (hcrit x hx).2.2.trans htc⟩
end

end DifferentialGeometry.Morse
