module

public import Mathlib.Geometry.Manifold.Metrizable
public import DifferentialGeometry.Analysis.Calculus.Cutoff.Basic
public import DifferentialGeometry.Analysis.Calculus.Cutoff.LocalizedNormalizedBallCutoffs
public import Mathlib.Geometry.Manifold.Algebra.Structures

public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped ContDiff Manifold _root_.Topology

theorem exists_bump_compact
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E}
    (hK : IsCompact K)
    (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      χ =ᶠ[𝓝ˢ K] 1 ∧
      tsupport χ ⊆ U ∧
      Set.range χ ⊆ Set.Icc 0 1 := by
  have : NormalSpace E := inferInstance
  have : LocallyCompactSpace E := inferInstance
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χM, hχone, hχzero, hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, E)) (M := E) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  let χ : E → ℝ := χM
  refine ⟨χ, ?_, ?_, ?_, ?_, Set.range_subset_iff.mpr hχrange⟩
  · exact contMDiff_iff_contDiff.mp
      (χM.contMDiff.of_le (by exact_mod_cast le_top))
  · refine HasCompactSupport.intro hL ?_
    intro x hx
    exact hχzero x hx
  · exact hχone
  · change closure (Function.support χ) ⊆ U
    exact (closure_minimal
      (fun x hx => by
        by_contra hxL
        exact hx (hχzero x hxL))
      hL.isClosed).trans hLU

theorem exists_bump_one_on_open_nhd_Icc {K : Set ℝ} (hK : IsOpen K) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ K) :
    ∃ ρ : ℝ → ℝ, ∃ δ > 0, ContDiff ℝ ∞ ρ ∧ (∀ s ∈ Ioo (a - δ) (b + δ), ρ s = 1) ∧
      (∀ s, s ∉ K → ∀ᶠ r in 𝓝 s, ρ r = 0) ∧ Ioo (a - δ) (b + δ) ⊆ K := by
  obtain ⟨χ, hχsmooth, _hχcompact, hχone, hχsupport, _hχrange⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact
      (K := Icc a b) (U := K) isCompact_Icc hK hsub
  obtain ⟨O, hOopen, hKO, hOone⟩ := eventually_nhdsSet_iff_exists.mp hχone
  have hseg : Icc a b ⊆ O ∩ K := fun x hx => ⟨hKO hx, hsub hx⟩
  obtain ⟨margin, hmargin, hbuffer⟩ :=
    isCompact_Icc.exists_cthickening_subset_open (hOopen.inter hK) hseg
  let δ : ℝ := margin / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    linarith
  have hthick : ∀ s ∈ Ioo (a - δ) (b + δ), s ∈ Metric.cthickening margin (Icc a b) := by
    intro s hs
    by_cases hsa : s ≤ a
    · refine Metric.mem_cthickening_of_dist_le s a margin (Icc a b)
        ⟨le_rfl, hab⟩ ?_
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsa)]
      dsimp only [δ] at hs
      linarith only [hs.1, hmargin]
    · by_cases hsb : s ≤ b
      · exact Metric.mem_cthickening_of_dist_le s s margin (Icc a b)
          ⟨(not_le.mp hsa).le, hsb⟩ (by simpa using hmargin.le)
      · refine Metric.mem_cthickening_of_dist_le s b margin (Icc a b)
          ⟨hab, le_rfl⟩ ?_
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_le.mp hsb).le)]
        dsimp only [δ] at hs
        linarith only [hs.2, hmargin]
  have hIooK : Ioo (a - δ) (b + δ) ⊆ K :=
    fun s hs => (hbuffer (hthick s hs)).2
  refine ⟨χ, δ, hδ, hχsmooth, ?_, ?_, hIooK⟩
  · intro s hs
    exact hOone s (hbuffer (hthick s hs)).1
  · intro s hs
    exact (notMem_tsupport_iff_eventuallyEq).mp (fun h => hs (hχsupport h))

theorem exists_bump_compact_with_fderiv_bound
    {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E}
    (hK : IsCompact K)
    (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      χ =ᶠ[nhdsSet K] 1 ∧
      tsupport χ ⊆ U ∧
      Set.range χ ⊆ Set.Icc 0 1 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ χ x‖ ≤ C := by
  obtain ⟨χ, hχ_smooth, hχ_compact, hχ_one, hχ_support, hχ_range⟩ :=
    exists_bump_compact hK hU hKU
  refine ⟨χ, hχ_smooth, hχ_compact, hχ_one, hχ_support, hχ_range, ?_⟩
  have h_fderiv_cont : Continuous (fderiv ℝ χ) :=
    hχ_smooth.continuous_fderiv (by simp)
  have h_norm_cont : Continuous (fun x : E => ‖fderiv ℝ χ x‖) := h_fderiv_cont.norm
  have h_fderiv_compact : HasCompactSupport (fderiv ℝ χ) := hχ_compact.fderiv ℝ
  have h_norm_compact : HasCompactSupport (fun x : E => ‖fderiv ℝ χ x‖) := by
    apply h_fderiv_compact.comp_left
    simp
  obtain ⟨C₀, hC₀⟩ := h_norm_cont.bddAbove_range_of_hasCompactSupport h_norm_compact
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  exact (hC₀ ⟨x, rfl⟩).trans (le_max_left _ _)

theorem exists_bump_nhds
    {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]
    {K : Set M}
    (hK : IsCompact K) :
    ∃ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧
      HasCompactSupport χ ∧
      χ =ᶠ[𝓝ˢ K] 1 := by
  classical
  let b : (x : M) → SmoothBumpFunction I x := fun _ => Classical.choice inferInstance
  let U : M → Set M := fun x => interior {y | b x y = 1}
  have hUopen : ∀ x, IsOpen (U x) := fun _ => isOpen_interior
  have hxU : ∀ x, x ∈ U x := by
    intro x
    apply mem_interior_iff_mem_nhds.mpr
    exact (b x).eventuallyEq_one
  have hcover : K ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUopen hcover
  let χ : M → ℝ := fun y => 1 - ∏ x ∈ s, (1 - b x y)
  refine ⟨χ, ?_, ?_, ?_⟩
  · apply contMDiff_const.sub
    exact contMDiff_finsetProd fun x _ =>
      contMDiff_const.sub (b x).contMDiff
  · let L : Set M := ⋃ x ∈ s, tsupport (b x : M → ℝ)
    have hL : IsCompact L :=
      s.isCompact_biUnion fun x _ => (b x).hasCompactSupport
    refine HasCompactSupport.intro hL ?_
    intro y hy
    have hbzero : ∀ x ∈ s, b x y = 0 := by
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      intro hyx
      exact hy (mem_iUnion₂.mpr ⟨x, hx, hyx⟩)
    have hprod : ∏ x ∈ s, (1 - b x y) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      rw [hbzero x hx]
      exact sub_zero 1
    simp only [χ, hprod, sub_self]
  · have hopen : IsOpen (⋃ x ∈ s, U x) :=
      isOpen_biUnion fun x _ => hUopen x
    filter_upwards [hopen.mem_nhdsSet.mpr hs] with y hy
    obtain ⟨x, hxs, hyU⟩ := mem_iUnion₂.mp hy
    have hbx : b x y = 1 := by
      change y ∈ interior {z | b x z = 1} at hyU
      exact (show interior {z : M | b x z = 1} ⊆
        {z : M | b x z = 1} from interior_subset) hyU
    have hprod : ∏ z ∈ s, (1 - b z y) = 0 := by
      exact Finset.prod_eq_zero hxs (by simp only [hbx, sub_self])
    change χ y = (1 : M → ℝ) y
    simp only [χ, hprod, sub_zero, Pi.one_apply]

theorem exists_mfd_bump
    {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M]
    {K U : Set M}
    (hK : IsCompact K)
    (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ χ : M → ℝ,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧
      HasCompactSupport χ ∧
      χ =ᶠ[𝓝ˢ K] 1 ∧
      tsupport χ ⊆ U ∧
      Set.range χ ⊆ Set.Icc 0 1 := by
  have : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have : NormalSpace M := inferInstance
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χM, hχone, hχzero, hχrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := I) (M := M) (n := (⊤ : ℕ∞)) hK.isClosed hKL
  let χ : M → ℝ := χM
  refine ⟨χ, χM.contMDiff, ?_, hχone, ?_, Set.range_subset_iff.mpr hχrange⟩
  · refine HasCompactSupport.intro hL ?_
    intro x hx
    exact hχzero x hx
  · change closure (Function.support χ) ⊆ U
    exact (closure_minimal
      (fun x hx => by
        by_contra hxL
        exact hx (hχzero x hxL))
      hL.isClosed).trans hLU

theorem exists_contDiffOn_cutoff_extension
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {S U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ n f (S ∩ U)) {x : E} (hx : x ∈ U) :
    ∃ g : E → F, ContDiffOn ℝ n g S ∧ HasCompactSupport g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, hχsupp, hχone, hχU, _⟩ := exists_bump_compact
    isCompact_singleton hU (singleton_subset_iff.mpr hx)
  have hχn : ContDiff ℝ n χ := hχ.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨fun y => χ y • f y, contDiffOn_cutoff_smul hU hχn hχU hf,
    hχsupp.smul_right, ?_⟩
  have hχone' : χ =ᶠ[𝓝 x] 1 := by simpa only [nhdsSet_singleton] using hχone
  filter_upwards [hχone'] with y hy
  rw [hy, Pi.one_apply, one_smul]

end DifferentialGeometry.Analysis

section Gluing

set_option autoImplicit false

namespace DifferentialGeometry.Analysis

open Filter Set
open scoped ContDiff _root_.Topology

theorem exists_contDiff_eqOn_of_compact_subset_open_cover
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K U₀ U₁ V : Set E} (hK : IsCompact K)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hV : IsOpen V)
    (hdisj : Disjoint U₀ U₁) (hcover : K ⊆ U₀ ∪ U₁ ∪ V)
    {f₀ f₁ f₂ : E → F} (hf₀ : ContDiff ℝ ∞ f₀) (hf₁ : ContDiff ℝ ∞ f₁)
    (hf₂ : ContDiff ℝ ∞ f₂) (h₀ : Set.EqOn f₀ f₂ (U₀ ∩ V))
    (h₁ : Set.EqOn f₁ f₂ (U₁ ∩ V)) :
    ∃ (g : E → F) (W : Set E), ContDiff ℝ ∞ g ∧ IsOpen W ∧ K ⊆ W ∧
      Set.EqOn g f₀ (W ∩ U₀) ∧ Set.EqOn g f₁ (W ∩ U₁) ∧
      Set.EqOn g f₂ (W ∩ V) := by
  classical
  let f : E → F := fun x => if x ∈ U₀ then f₀ x else if x ∈ U₁ then f₁ x else f₂ x
  have he₀ : Set.EqOn f f₀ U₀ := fun x hx => by simp only [f, ite_eq_left hx]
  have he₁ : Set.EqOn f f₁ U₁ := by
    intro x hx
    have hx₀ : x ∉ U₀ := fun hy => Set.disjoint_left.mp hdisj hy hx
    simp only [f, ite_eq_right hx₀, ite_eq_left hx]
  have he₂ : Set.EqOn f f₂ V := by
    intro x hx
    by_cases hx₀ : x ∈ U₀
    · exact (he₀ hx₀).trans (h₀ ⟨hx₀, hx⟩)
    by_cases hx₁ : x ∈ U₁
    · exact (he₁ hx₁).trans (h₁ ⟨hx₁, hx⟩)
    simp only [f, ite_eq_right hx₀, ite_eq_right hx₁]
  have hf : ContDiffOn ℝ ∞ f (U₀ ∪ U₁ ∪ V) :=
    ((hf₀.contDiffOn.congr (fun _ hx => he₀ hx)).union_of_isOpen
      (hf₁.contDiffOn.congr (fun _ hx => he₁ hx)) hU₀ hU₁).union_of_isOpen
        (hf₂.contDiffOn.congr (fun _ hx => he₂ hx)) (hU₀.union hU₁) hV
  obtain ⟨χ, hχ, _, hχone, hχsupport, _⟩ :=
    exists_bump_compact hK ((hU₀.union hU₁).union hV) hcover
  obtain ⟨W, hW, hKW, hWone⟩ := mem_nhdsSet_iff_exists.mp hχone
  refine ⟨fun x => χ x • f x, W,
    contDiff_cutoff_smul ((hU₀.union hU₁).union hV) hχ hχsupport hf,
    hW, hKW, ?_, ?_, ?_⟩
  · intro x hx
    change χ x • f x = f₀ x
    rw [show χ x = 1 from hWone hx.1, one_smul]
    exact he₀ hx.2
  · intro x hx
    change χ x • f x = f₁ x
    rw [show χ x = 1 from hWone hx.1, one_smul]
    exact he₁ hx.2
  · intro x hx
    change χ x • f x = f₂ x
    rw [show χ x = 1 from hWone hx.1, one_smul]
    exact he₂ hx.2

end DifferentialGeometry.Analysis
end Gluing

section NormalizedBallBounds

set_option autoImplicit false
noncomputable section
open scoped BigOperators NNReal ContDiff _root_.Topology
open Set Metric

namespace DifferentialGeometry.Analysis
universe u

theorem exists_uniform_normalized_ball_cutoff_bounds
    (N : ℕ) (Λ : ℝ≥0) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (m : ℕ) (I : Set H) (hI : I.Finite) (ρ : H → ℝ) (U : Set H) (r : ℝ),
        IsOpen U →
        (∀ i ∈ I, 0 < ρ i) →
        0 < r →
        ((I ∩ {i | (closedBall i (2 * ρ i) ∩ U).Nonempty}).ncard ≤ N) →
        (∀ i ∈ I, (closedBall i (2 * ρ i) ∩ U).Nonempty → r ≤ Λ * ρ i) →
        (∀ y ∈ U, ∃ i ∈ I, dist y i ≤ ρ i) →
        ∀ j ≤ m, ∀ x ∈ U,
          (∑ i ∈ hI.toFinset, ‖iteratedFDeriv ℝ j
            (fun y => ballCutoff i (ρ i) (2 * ρ i) y /
              (∑ k ∈ hI.toFinset, ballCutoff k (ρ k) (2 * ρ k) y)) x‖) ≤
            B m / r ^ j := by
  classical
  choose B hB hbound using fun m : ℕ =>
    exists_bound_iteratedFDeriv_normalized_ballCutoffs_of_active_card_le.{u, u} m N Λ
  refine ⟨B, hB, ?_⟩
  intro H _ _ m I hI ρ U r hU hρ hr hactive hscale hcover j hjm x hx
  have hcard : (((hI.toFinset : Set H) ∩
      {i | (closedBall i (2 * ρ i) ∩ U).Nonempty}).ncard ≤ N) := by
    simpa only [hI.coe_toFinset] using hactive
  have hρ' : ∀ i ∈ hI.toFinset, 0 < ρ i := by
    intro i hi
    exact hρ i (hI.mem_toFinset.mp hi)
  have hsc : ∀ i ∈ hI.toFinset,
      (closedBall i (2 * ρ i) ∩ U).Nonempty → r ≤ Λ * ρ i := by
    intro i hi
    exact hscale i (hI.mem_toFinset.mp hi)
  have hcov : ∀ y ∈ U, ∃ i ∈ hI.toFinset, dist y i ≤ ρ i := by
    intro y hy
    obtain ⟨i, hi, hdist⟩ := hcover y hy
    exact ⟨i, hI.mem_toFinset.mpr hi, hdist⟩
  have h := hbound m H H hI.toFinset (fun i => i) ρ U hU hcard hρ' r hr hsc hcov j hjm x hx
  simpa only [hI.coe_toFinset] using h

end DifferentialGeometry.Analysis
end
end NormalizedBallBounds
