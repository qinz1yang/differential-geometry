module

public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Topology.Manifold.AddCircle
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
public import DifferentialGeometry.Geometry.Connection.ChartFrame.ChartSection
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Defs
public import DifferentialGeometry.Topology.Manifold.InteriorAtlas
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Interior

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open Bundle Manifold Set Filter Topology Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

section ProdChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] in
theorem contMDiffAt_prod_of_chart {F : ℝ → M → ℝ} {t₀ : ℝ} {x₀ : M}
    (h : ContDiffAt ℝ ∞ (fun p : ℝ × E => F p.1 ((extChartAt I x₀).symm p.2))
      (t₀, extChartAt I x₀ x₀)) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2) (t₀, x₀) := by
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞
      (fun p : ℝ × M => (p.1, extChartAt I x₀ p.2)) (t₀, x₀) :=
    contMDiffAt_fst.prodMk_space
      ((contMDiffAt_extChartAt (I := I) (x := x₀)).comp (t₀, x₀) contMDiffAt_snd)
  have hc := ContDiffAt.comp_contMDiffAt
    (g := fun p : ℝ × E => F p.1 ((extChartAt I x₀).symm p.2))
    (f := fun p : ℝ × M => (p.1, extChartAt I x₀ p.2)) (x := (t₀, x₀)) h hmap
  refine hc.congr_of_eventuallyEq ?_
  have hsrc : {p : ℝ × M | p.2 ∈ (extChartAt I x₀).source} ∈ 𝓝 (t₀, x₀) :=
    continuousAt_snd.preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  filter_upwards [hsrc] with p hp
  simp only [Function.comp_apply, (extChartAt I x₀).left_inv hp]

end ProdChart

section ChartRep

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartRepAt_section_differentiableAt (γ : ℝ → M) {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) (s : ∀ y : M, TangentSpace I y)
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% s) (γ t)) :
    DifferentiableAt ℝ (chartRepAt (I := I) γ (fun r => s (γ r)) t) t := by
  classical
  let α : M := γ t
  let f : E → E := chartESectionRepr (I := I) α (fun x => s x) ∘ (extChartAt I α).symm
  let u : ℝ → E := DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve.chartCurve (I := I) α γ
  have hgood : α ∈ chartLeviCivitaGoodSet (I := I) α :=
    self_mem_chartLeviCivitaGoodSet (I := I) α
  have hf : DifferentiableAt ℝ f (extChartAt I α (γ t)) :=
    differentiableAt_chartE_pullback_of_mdifferentiableAt (I := I) α hgood hs
  have hu : DifferentiableAt ℝ u t := by
    have hchart : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun r => extChartAt I α (γ r)) t :=
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (γ t))).comp t hγ
    exact mdifferentiableAt_iff_differentiableAt.mp hchart
  have hsrc : γ ⁻¹' (extChartAt I α).source ∈ 𝓝 t := by
    apply hγ.continuousAt.preimage_mem_nhds
    apply (isOpen_extChartAt_source (I := I) α).mem_nhds
    exact mem_extChartAt_source (I := I) α
  have heq : (f ∘ u) =ᶠ[𝓝 t] chartRepAt (I := I) γ (fun r => s (γ r)) t := by
    filter_upwards [hsrc] with r hr
    simp only [Function.comp_apply, f, u,
      DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve.chartCurve, chartRepAt_apply]
    rw [(extChartAt I α).left_inv hr]
    rfl
  exact (hf.comp t hu).congr_of_eventuallyEq heq.symm

end ChartRep

section InteriorAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

theorem mfderiv_interiorAtlas_of_mdifferentiableAt (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] [BoundarylessManifold I M] {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) =
      (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x) := by
  let _ := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := M)
  change (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x) =
    (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x)
  have hf' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x :=
    MDifferentiableAt.comp (g := f) (f := id) x hf
      (((DifferentialGeometry.Manifold.contMDiff_interiorAtlas_id I ∞) x).mdifferentiableAt
      (by simp))
  erw [DifferentialGeometry.Manifold.mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint 𝓘(ℝ, E)
    hf' BoundarylessManifold.isInteriorPoint,
    DifferentialGeometry.Manifold.mfderiv_eq_fderiv_extChartAt_of_isInteriorPoint I
      hf BoundarylessManifold.isInteriorPoint]
  rfl

end InteriorAtlas


section General

theorem mfderiv_coe_eq_of_coe_eq {x y : ℝ} (h : (x : AddCircle (1 : ℝ)) = y) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) y := by
  have heq : (fun t : ℝ => ((t + (y - x) : ℝ) : AddCircle (1 : ℝ))) =
      fun t : ℝ => (t : AddCircle (1 : ℝ)) := by
    funext t
    simp only [AddCircle.coe_add, AddCircle.coe_sub, ← h, sub_self, add_zero]
  have hder : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + (y - x)) x =
      ContinuousLinearMap.id ℝ ℝ := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_id x |>.add_const (y - x)).fderiv
  have hh := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
    (f := fun t : ℝ => t + (y - x))
    (g := fun t : ℝ => (t : AddCircle (1 : ℝ))) x
    (AddCircle.contMDiff_coe.mdifferentiableAt (by decide))
    ((contDiff_id.add contDiff_const :
      ContDiff ℝ ∞ (fun t : ℝ => t + (y - x))).contMDiff.mdifferentiableAt (by decide))
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => ((t + (y - x) : ℝ) : AddCircle (1 : ℝ))) x =
    _ at hh
  rw [heq] at hh
  have hcomp' : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) x =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => (t : AddCircle (1 : ℝ))) (x + (y - x)) := by
    rw [hder] at hh
    apply ContinuousLinearMap.coeFn_injective
    funext z
    exact congrFun (congrArg DFunLike.coe hh) z
  rw [show x + (y - x) = y by ring] at hcomp'
  exact hcomp'

theorem mfderiv_chart_coords_regular {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
    (κ : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) N (ℝ × ℝ) ∞) {c : N} (hc : c ∈ κ.source) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (κ x).1) c ≠ 0 ∧
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (κ x).2) c ≠ 0 ∧
      Surjective fun w : TangentSpace (𝓡 2) c =>
        (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (κ x).1) c w,
          mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (κ x).2) c w) := by
  have hκd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ c :=
    ((κ.contMDiffOn_toFun c hc).contMDiffAt (κ.open_source.mem_nhds hc)).mdifferentiableAt
      (by simp)
  obtain ⟨D, hD⟩ := (κ.isLocalDiffeomorphAt _ _ _ hc).isInvertible_mfderiv (by simp)
  have hsurj : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ c) := by
    rw [← hD]
    exact D.surjective
  have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (κ x).1) c
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ c)) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.comp c hκd.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun x => (κ x).2) c
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ c)) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.comp c hκd.hasMFDerivAt
  rw [h1.mfderiv, h2.mfderiv]
  refine ⟨fun h => ?_, fun h => ?_, fun r => ?_⟩
  · obtain ⟨w, hw⟩ := hsurj (1, 0)
    have := DFunLike.congr_fun h w
    change (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ c w).1 = 0 at this
    rw [hw] at this
    exact one_ne_zero this
  · obtain ⟨w, hw⟩ := hsurj (0, 1)
    have := DFunLike.congr_fun h w
    change (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ c w).2 = 0 at this
    rw [hw] at this
    exact one_ne_zero this
  · obtain ⟨w, hw⟩ := hsurj r
    refine ⟨w, ?_⟩
    change ((mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ c w).1, (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) κ c w).2) = r
    rw [hw]
    rfl

theorem bijective_mfderiv_of_injective {E F H G M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace G]
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
    {f : M → N} {x : M} (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (h : Injective (mfderiv I J f x)) :
    Bijective (mfderiv I J f x) := by
  have hfin : Module.finrank ℝ (TangentSpace I x) =
      Module.finrank ℝ (TangentSpace J (f x)) := by
    change Module.finrank ℝ E = Module.finrank ℝ F
    exact hdim
  refine ⟨h, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp h

end General

theorem mfderiv_neg_real_apply (x w : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun y : ℝ => -y) x w = -w := by
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun y : ℝ => -y) x w = -w
  have h : HasFDerivAt (fun y : ℝ => -y) (-ContinuousLinearMap.id ℝ ℝ) x := (hasFDerivAt_id x).neg
  rw [h.fderiv]
  rfl

end DifferentialGeometry.Analysis
