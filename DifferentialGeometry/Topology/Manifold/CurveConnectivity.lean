module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] in
private theorem exists_contMDiff_curve_of_chart_ball
    {x s t c : M} {α : ℝ → M} {ε : ℝ}
    (hα : ContMDiff 𝓘(ℝ, ℝ) I 1 α) (hα0 : α 0 = x) (hα1 : α 1 = s)
    (hball : Metric.ball (extChartAt I c c) ε ⊆ (extChartAt I c).target)
    (hssrc : s ∈ (extChartAt I c).source)
    (htsrc : t ∈ (extChartAt I c).source)
    (hsball : extChartAt I c s ∈ Metric.ball (extChartAt I c c) ε)
    (htball : extChartAt I c t ∈ Metric.ball (extChartAt I c c) ε) :
    ∃ γ : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) I 1 γ ∧ γ 0 = x ∧ γ 1 = t := by
  let e : PartialEquiv M E := extChartAt I c
  let zline : ℝ → E := fun u => AffineMap.lineMap (e s) (e t) (u - 1)
  have hzline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 zline := by
    rw [contMDiff_iff_contDiff]
    exact ContDiff.lineMap contDiff_const contDiff_const
      (contDiff_id.sub contDiff_const)
  have hzline_mem : MapsTo zline (Icc (1 : ℝ) 2) (Metric.ball (e c) ε) := by
    intro u hu
    have hr : u - 1 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hu.1, hu.2]
    change AffineMap.lineMap (e s) (e t) (u - 1) ∈ Metric.ball (e c) ε
    exact (convex_ball (e c) ε).lineMap_mem hsball htball hr
  let β : ℝ → M := fun u => e.symm (zline u)
  have hβ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 β (Icc (1 : ℝ) 2) := by
    exact (contMDiffOn_extChartAt_symm (I := I) (n := 1) c).comp
      hzline.contMDiffOn (fun u hu => hball (hzline_mem hu))
  have hβ1 : β 1 = s := by
    change e.symm (zline 1) = s
    rw [show zline 1 = e s by
      change AffineMap.lineMap (e s) (e t) (1 - 1) = e s
      rw [AffineMap.lineMap_apply]
      norm_num]
    exact e.left_inv hssrc
  have hβ2 : β 2 = t := by
    change e.symm (zline 2) = t
    rw [show zline 2 = e t by
      change AffineMap.lineMap (e s) (e t) (2 - 1) = e t
      rw [AffineMap.lineMap_apply]
      norm_num]
    exact e.left_inv htsrc
  let φ : ℝ → ℝ := fun u => Real.smoothTransition (4 * u)
  let ψ : ℝ → ℝ := fun u => 1 + Real.smoothTransition (4 * (u - 3 / 4))
  let A : ℝ → M := α ∘ φ
  let B : ℝ → M := β ∘ ψ
  have hφ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 φ := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hψ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 ψ := by
    rw [contMDiff_iff_contDiff]
    fun_prop
  have hψmem : ∀ u : ℝ, ψ u ∈ Icc (1 : ℝ) 2 := by
    intro u
    have h0 : 0 ≤ Real.smoothTransition (4 * (u - 3 / 4)) :=
      Real.smoothTransition.nonneg _
    have h1 : Real.smoothTransition (4 * (u - 3 / 4)) ≤ 1 :=
      Real.smoothTransition.le_one _
    constructor <;> linarith
  have hψ1 : ψ 1 = 2 := by
    change 1 + Real.smoothTransition (4 * (1 - 3 / 4)) = 2
    rw [Real.smoothTransition.one_of_one_le
      (by norm_num : (1 : ℝ) ≤ 4 * (1 - 3 / 4))]
    norm_num
  have hA : ContMDiff 𝓘(ℝ, ℝ) I 1 A := hα.comp hφ
  have hB : ContMDiff 𝓘(ℝ, ℝ) I 1 B := hβ.comp_contMDiff hψ hψmem
  have hAconst : ∀ u ∈ Ioo (1 / 4 : ℝ) (3 / 4), A u = s := by
    intro u hu
    have harg : 1 ≤ 4 * u := by linarith [hu.1]
    have hσ : Real.smoothTransition (4 * u) = 1 :=
      Real.smoothTransition.one_of_one_le harg
    change α (Real.smoothTransition (4 * u)) = s
    rw [hσ, hα1]
  have hBconst : ∀ u ∈ Ioo (1 / 4 : ℝ) (3 / 4), B u = s := by
    intro u hu
    have harg : 4 * (u - 3 / 4) ≤ 0 := by linarith [hu.2]
    have hσ : Real.smoothTransition (4 * (u - 3 / 4)) = 0 :=
      Real.smoothTransition.zero_of_nonpos harg
    change β (1 + Real.smoothTransition (4 * (u - 3 / 4))) = s
    rw [hσ, add_zero, hβ1]
  have heq : A =ᶠ[𝓝 (1 / 2 : ℝ)] B := by
    have hleft : (1 / 4 : ℝ) < 1 / 2 := by norm_num
    have hright : (1 / 2 : ℝ) < 3 / 4 := by norm_num
    filter_upwards [Ioo_mem_nhds hleft hright] with u hu
    rw [hAconst u hu, hBconst u hu]
  let γ : ℝ → M := Set.piecewise (Iic (1 / 2 : ℝ)) A B
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ :=
    ContMDiff.piecewise_Iic hA hB heq
  refine ⟨γ, hγ, ?_, ?_⟩
  · dsimp only [γ]
    rw [Set.piecewise_eq_of_mem]
    · dsimp only [A]
      change α (Real.smoothTransition (4 * 0)) = x
      rw [mul_zero, Real.smoothTransition.zero, hα0]
    · exact mem_Iic.mpr (by norm_num)
  · dsimp only [γ]
    rw [Set.piecewise_eq_of_notMem]
    · dsimp only [B]
      change β (ψ 1) = t
      rw [hψ1, hβ2]
    · exact not_le.mpr (by norm_num : (1 / 2 : ℝ) < 1)

theorem isOpen_setOf_exists_contMDiff_curve {x : M} :
    IsOpen {y : M | ∃ α : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 α ∧ α 0 = x ∧ α 1 = y} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro y hy
  obtain ⟨α, hα, hα0, hα1⟩ := hy
  let e : PartialEquiv M E := extChartAt I y
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) y) (e y)
      (mem_extChartAt_target y)
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball (e y) ε
  have hUopen : IsOpen U :=
    (continuousOn_extChartAt (I := I) y).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) y) (Metric.isOpen_ball)
  have hyU : y ∈ U :=
    ⟨mem_extChartAt_source y, by
      change e y ∈ Metric.ball (e y) ε
      exact Metric.mem_ball_self hε⟩
  have hUsub : U ⊆ {y : M | ∃ α : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 α ∧ α 0 = x ∧ α 1 = y} := by
    intro z hz
    exact exists_contMDiff_curve_of_chart_ball (I := I) (M := M)
      (x := x) (s := y) (t := z) (c := y) (α := α) hα hα0 hα1
      hball (mem_extChartAt_source y) hz.1 (Metric.mem_ball_self hε) hz.2
  exact mem_nhds_iff.mpr ⟨U, hUsub, hUopen, hyU⟩

theorem isClosed_setOf_exists_contMDiff_curve {x : M} :
    IsClosed {y : M | ∃ α : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 α ∧ α 0 = x ∧ α 1 = y} := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.mpr ?_
  intro y hy
  let e : PartialEquiv M E := extChartAt I y
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) y) (e y)
      (mem_extChartAt_target y)
  let U : Set M := e.source ∩ e ⁻¹' Metric.ball (e y) ε
  have hUopen : IsOpen U :=
    (continuousOn_extChartAt (I := I) y).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := I) y) (Metric.isOpen_ball)
  have hyU : y ∈ U :=
    ⟨mem_extChartAt_source y, by
      change e y ∈ Metric.ball (e y) ε
      exact Metric.mem_ball_self hε⟩
  have hUsub : U ⊆ {y : M | ∃ α : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I 1 α ∧ α 0 = x ∧ α 1 = y}ᶜ := by
    intro z hz hzR
    obtain ⟨α, hα, hα0, hα1⟩ := hzR
    obtain ⟨γ, hγ, hγ0, hγ1⟩ :=
      exists_contMDiff_curve_of_chart_ball (I := I) (M := M)
        (x := x) (s := z) (t := y) (c := y) (α := α) hα hα0 hα1
        hball hz.1 (mem_extChartAt_source y) hz.2 (Metric.mem_ball_self hε)
    exact hy ⟨γ, hγ, hγ0, hγ1⟩
  exact mem_nhds_iff.mpr ⟨U, hUsub, hUopen, hyU⟩

end DifferentialGeometry
