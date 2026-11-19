module

public import DifferentialGeometry.Topology.Manifold.LinearChartSubmanifold
public import DifferentialGeometry.Topology.Manifold.OpenSubtype

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

theorem linearChartedSpace_chartAt_apply {ι : Type*} (W : Set H) (κ : ι → H →L[ℝ] E)
    (φ : ι → E → H) (O : ι → Set H) (r : ℝ) (hO : ∀ i, IsOpen (O i))
    (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) (y y' : W) :
    letI := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    chartAt E y y' = κ (continuousLinearChartIndex W O hcov y) (y' : H) :=
  rfl

theorem linearChartedSpace_chartAt_eq_continuousLinearMap {ι : Type*} (W : Set H) (κ : ι → H →L[ℝ] E)
    (φ : ι → E → H) (O : ι → Set H) (r : ℝ) (hO : ∀ i, IsOpen (O i))
    (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y)
    (hcov : W ⊆ ⋃ i, O i) :
    letI := continuousLinearChartedSpace W κ φ O r hO hφs hφ hκ hcov
    ∀ y : W, ∃ κ' : H →L[ℝ] E, ∀ y' ∈ (chartAt E y).source, chartAt E y y' = κ' (y' : H) :=
  fun y => ⟨κ (continuousLinearChartIndex W O hcov y), fun _ _ => rfl⟩

variable {W : Set H} [ChartedSpace E W]

theorem contMDiff_into_linear
    (hlin : ∀ y : W, ∃ κ : H →L[ℝ] E, ∀ y' ∈ (chartAt E y).source, chartAt E y y' = κ (y' : H))
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {f : N → W}
    (hc : Continuous f) (hf : ContMDiff I 𝓘(ℝ, H) ∞ fun x => (f x : H)) :
    ContMDiff I 𝓘(ℝ, E) ∞ f := by
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨hc.continuousAt, ?_⟩
  obtain ⟨κ, hκ⟩ := hlin (f x)
  have hnhds : f ⁻¹' (chartAt E (f x)).source ∈ 𝓝 x :=
    hc.continuousAt.preimage_mem_nhds
      ((chartAt E (f x)).open_source.mem_nhds (mem_chart_source E (f x)))
  have hev : (extChartAt 𝓘(ℝ, E) (f x)) ∘ f =ᶠ[𝓝 x] fun z => κ (f z : H) := by
    filter_upwards [hnhds] with z hz
    change chartAt E (f x) (f z) = κ (f z : H)
    exact hκ (f z) hz
  exact (κ.contDiff.contMDiff.contMDiffAt.comp x (hf x)).congr_of_eventuallyEq hev

theorem surjective_mfderiv_of_val_ne_zero
    (hval : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, H) ∞ (Subtype.val : W → H)) (hE : Module.finrank ℝ E = 1)
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {I : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {f : N → W}
    (hf : ContMDiff I 𝓘(ℝ, E) ∞ f) (x : N)
    (h : mfderiv I 𝓘(ℝ, H) (fun z => (f z : H)) x ≠ 0) :
    Function.Surjective (mfderiv I 𝓘(ℝ, E) f x) := by
  by_cases hz : ∀ v, mfderiv I 𝓘(ℝ, E) f x v = 0
  · exfalso
    apply h
    have hcomp : mfderiv I 𝓘(ℝ, H) (fun z => (f z : H)) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, H) (Subtype.val : W → H) (f x)).comp
          (mfderiv I 𝓘(ℝ, E) f x) :=
      mfderiv_comp x (hval.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
    rw [hcomp]
    ext v
    simp [hz v]
  · push Not at hz
    obtain ⟨v, hv⟩ := hz
    intro e
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (mfderiv I 𝓘(ℝ, E) f x v) hv).mp hE e
    exact ⟨c • v, by rw [map_smul]; exact hc⟩


theorem linearChart_iso {H E E' : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {ι : Type*} (W : Set H) (κ : ι → H →L[ℝ] E) (φ : ι → E → H) (O : ι → Set H)
    (r : ℝ) (e : E ≃ₗᵢ[ℝ] E') (hφs : ∀ i, ContDiffOn ℝ ∞ (φ i) (ball 0 r))
    (hφ : ∀ i, ∀ b ∈ ball (0 : E) r, φ i b ∈ W ∩ O i ∧ κ i (φ i b) = b)
    (hκ : ∀ i, ∀ y ∈ W ∩ O i, κ i y ∈ ball (0 : E) r ∧ φ i (κ i y) = y) :
    (∀ i, ContDiffOn ℝ ∞ (φ i ∘ e.symm) (ball 0 r)) ∧
      (∀ i, ∀ b ∈ ball (0 : E') r, (φ i ∘ e.symm) b ∈ W ∩ O i ∧
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp (κ i)) ((φ i ∘ e.symm) b) = b) ∧
      (∀ i, ∀ y ∈ W ∩ O i,
        (e.toContinuousLinearEquiv.toContinuousLinearMap.comp (κ i)) y ∈ ball (0 : E') r ∧
        (φ i ∘ e.symm) ((e.toContinuousLinearEquiv.toContinuousLinearMap.comp (κ i)) y) = y) := by
  have hb : ∀ b : E', b ∈ ball (0 : E') r → e.symm b ∈ ball (0 : E) r := fun b hb => by
    rw [mem_ball_zero_iff] at hb ⊢
    rwa [LinearIsometryEquiv.norm_map]
  refine ⟨fun i => (hφs i).comp e.symm.contDiff.contDiffOn fun b h => hb b h, fun i b hb' => ?_,
    fun i y hy => ?_⟩
  · obtain ⟨h1, h2⟩ := hφ i (e.symm b) (hb b hb')
    refine ⟨h1, ?_⟩
    change e (κ i (φ i (e.symm b))) = b
    rw [h2, LinearIsometryEquiv.apply_symm_apply]
  · obtain ⟨h1, h2⟩ := hκ i y hy
    refine ⟨?_, ?_⟩
    · change e (κ i y) ∈ ball (0 : E') r
      rw [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, ← mem_ball_zero_iff]
      exact h1
    · change φ i (e.symm (e (κ i y))) = y
      rw [LinearIsometryEquiv.symm_apply_apply, h2]

end DifferentialGeometry.Topology.Manifold

namespace DifferentialGeometry.Topology.Manifold

section Derivative

variable {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {I : ModelWithCorners ℝ EN HN} {Mf : Type*} [TopologicalSpace Mf] [ChartedSpace HN Mf]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem mfderiv_comp_subtype_val (U : TopologicalSpace.Opens Mf) {f : Mf → V} {g : U → V}
    (hg : ∀ z : U, g z = f z) (x : U) (hf : MDifferentiableAt I 𝓘(ℝ, V) f (x : Mf)) :
    mfderiv I 𝓘(ℝ, V) g x = mfderiv I 𝓘(ℝ, V) f (x : Mf) := by
  have hgf : g = f ∘ (Subtype.val : U → Mf) := funext hg
  have hv : MDifferentiableAt I I (Subtype.val : U → Mf) x :=
    (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp)
  rw [hgf, mfderiv_comp x hf hv, DifferentialGeometry.mfderiv_subtype_val]
  rfl

theorem mvfderiv_comp_subtype_val (U : TopologicalSpace.Opens Mf) {f : Mf → V}
    {g : U → V} (hg : ∀ z : U, g z = f z) (x : U)
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f (x : Mf)) :
    mvfderiv I g x = mvfderiv I f (x : Mf) := by
  unfold mvfderiv
  rw [hg x, mfderiv_comp_subtype_val U hg x hf]
  rfl

variable {EX HX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {J : ModelWithCorners ℝ EX HX} {Xs : Type*} [TopologicalSpace Xs] [ChartedSpace HX Xs]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial F]

theorem not_surjective_mfderiv_of_zero {ψ : Xs → Mf} {pr : Mf → V} (κ : V →L[ℝ] F)
    (p : Xs) {f : Xs → F} (hf : ∀ q, f q = κ (pr (ψ q))) (hψ : MDifferentiableAt J I ψ p)
    (hπ : MDifferentiableAt I 𝓘(ℝ, V) pr (ψ p))
    (h0 : mfderiv I 𝓘(ℝ, V) pr (ψ p) = 0) :
    ¬ Function.Surjective (mfderiv J 𝓘(ℝ, F) f p) := by
  have hff : f = fun q => κ (pr (ψ q)) := funext hf
  subst hff
  have hκ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, F) κ (pr (ψ p)) :=
    κ.differentiableAt.mdifferentiableAt
  have hπψ : MDifferentiableAt J 𝓘(ℝ, V) (pr ∘ ψ) p := hπ.comp p hψ
  have h1 : mfderiv J 𝓘(ℝ, F) (κ ∘ (pr ∘ ψ)) p =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) κ (pr (ψ p))).comp (mfderiv J 𝓘(ℝ, V) (pr ∘ ψ) p) :=
    mfderiv_comp p hκ hπψ
  have h2 : mfderiv J 𝓘(ℝ, V) (pr ∘ ψ) p =
      (mfderiv I 𝓘(ℝ, V) pr (ψ p)).comp (mfderiv J I ψ p) :=
    mfderiv_comp p hπ hψ
  have h3 : mfderiv J 𝓘(ℝ, F) (fun q => κ (pr (ψ q))) p = 0 := by
    change mfderiv J 𝓘(ℝ, F) (κ ∘ (pr ∘ ψ)) p = 0
    rw [h1, h2, h0]
    ext v
    simp
  intro hs
  rw [h3] at hs
  obtain ⟨w, hw⟩ := exists_ne (0 : F)
  obtain ⟨v, hv⟩ := hs w
  exact hw (by
    have : (0 : TangentSpace 𝓘(ℝ, F) (κ (pr (ψ p)))) = w := by simpa using hv
    exact this.symm)

end Derivative

end DifferentialGeometry.Topology.Manifold
