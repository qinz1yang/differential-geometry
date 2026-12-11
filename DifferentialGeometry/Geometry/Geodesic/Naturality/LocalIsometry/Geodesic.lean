module

public import DifferentialGeometry.Geometry.Geodesic.Chart.Regularity
public import DifferentialGeometry.Geometry.Geodesic.Naturality.OpenSubtype
public import DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackCross
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens
public import DifferentialGeometry.Geometry.Geodesic.Equation.FromIntegralCurve
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods

public section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry




open _root_.Bundle Filter Manifold Set TopologicalSpace
open scoped _root_.Topology Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F]
  [NeZero (Module.finrank ℝ F)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [CompleteSpace F] [NeZero (Module.finrank ℝ F)] in
theorem geoEq_map_localIso
    [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric I M)
    (g' : SmoothRiemannianMetric J N)
    {f : M → N}
    (hld : IsLocalDiffeomorph I J ∞ f)
    (hpres : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w =
        g'.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (γ : ℝ → M) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hgeo : Equation.HasGeodesicEquationAt (I := I) g γ t) :
    Equation.HasGeodesicEquationAt (I := J) g' (fun s => f (γ s)) t := by
  classical
  obtain ⟨Φ, htΦ, hfΦ⟩ := hld (γ t)
  let U : Opens M :=
    ⟨Φ.source ∩ (chartAt H (γ t)).source,
      Φ.open_source.inter (chartAt H (γ t)).open_source⟩
  have hUΦ : (U : Set M) ⊆ Φ.source := fun _ hx => hx.1
  let V : Opens N :=
    ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hUΦ⟩
  let Ψ : Diffeomorph I J U V ∞ :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hUΦ
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : SecondCountableTopology H := I.secondCountableTopology
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let e : U ≃ₜ ((chartAt H (γ t)) '' (U : Set M)) :=
    (chartAt H (γ t)).homeomorphOfImageSubsetSource (fun _ hy => hy.2) rfl
  let : SecondCountableTopology U := e.secondCountableTopology
  let : SigmaCompactSpace U := inferInstance
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_iff_isSigmaCompact_univ.mpr (by
      simpa using isSigmaCompact_univ.image Ψ.toHomeomorph.continuous))
  let γtU : U := ⟨γ t, htΦ, mem_chart_source H (γ t)⟩
  let γU : ℝ → U := fun s =>
    if hs : γ s ∈ (U : Set M) then ⟨γ s, hs⟩ else γtU
  have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ (U : Set M) :=
    hγ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds γtU.property)
  have hγU_val : (fun s => ((γU s : U) : M)) =ᶠ[𝓝 t] γ := by
    filter_upwards [hmem] with s hs
    simp only [γU, dite_eq_left hs]
  have hγU_smooth : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γU t := by
    have hamb : ContMDiffAt 𝓘(ℝ, ℝ) I ∞
        (fun s => ((γU s : U) : M)) t :=
      hγ.congr_of_eventuallyEq hγU_val
    have hcod := codRestr_contMDiffAt
      (I := 𝓘(ℝ, ℝ)) (J := I) (V := U)
      (f := fun s => ((γU s : U) : M))
      (fun s => (γU s).property) hamb
    simpa only [Subtype.coe_eta] using hcod
  have hgeo_amb :
      Equation.HasGeodesicEquationAt (I := I) g (fun s => ((γU s : U) : M)) t :=
    Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (I := I) (g := g) hγU_val.eq_of_nhds hγU_val hgeo
  have hgeo_U :
      Equation.HasGeodesicEquationAt (I := I) (g.restrictOpen (I := I) U) γU t := by
    have hOn : Equation.IsGeodesicOn (I := I) g
        (fun s => ((γU s : U) : M)) ({t} : Set ℝ) := by
      intro s hs
      simpa only [Set.mem_singleton_iff] using hs ▸ hgeo_amb
    have hOnU :=
      (geodesicOn_open_iff (I := I) g U γU ({t} : Set ℝ)).mpr hOn
    exact hOnU t (Set.mem_singleton t)
  have hΦmfd :
      ∀ (x : U),
        mfderiv I J (Φ : M → N) (x : M) =
          mfderiv I J f (x : M) := by
    intro x
    have heq : f =ᶠ[𝓝 (x : M)] (Φ : M → N) :=
      Filter.eventuallyEq_of_mem
        (Φ.open_source.mem_nhds x.property.1) hfΦ
    exact heq.mfderiv_eq.symm
  have hmetric :
      g.restrictOpen (I := I) U =
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (g'.restrictOpen (I := J) V) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    dsimp only [Ψ]
    rw [SmoothRiemannianMetric.restrictOpen_inner,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.restrictOpen_inner,
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo,
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo,
      hΦmfd x]
    change g.inner (x : M) v w =
      g'.inner ((Ψ x : V) : N)
        (mfderiv I J f (x : M) v)
        (mfderiv I J f (x : M) w)
    have hval : ((Ψ x : V) : N) = f (x : M) := by
      change (Φ : M → N) (x : M) = f (x : M)
      exact (hfΦ x.property.1).symm
    rw [hval]
    exact hpres (x : M) v w
  have hgeo_pull :
      Equation.HasGeodesicEquationAt (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (g'.restrictOpen (I := J) V) Ψ) γU t := by
    rw [← hmetric]
    exact hgeo_U
  have hgeo_V :
      Equation.HasGeodesicEquationAt (I := J)
        (g'.restrictOpen (I := J) V) (fun s => Ψ (γU s)) t :=
    geoEq_mapCrossAt (I := I) (J := J)
      (g'.restrictOpen (I := J) V) Ψ γU t hγU_smooth hgeo_pull
  have hgeo_target :
      Equation.HasGeodesicEquationAt (I := J) g'
        (fun s => ((Ψ (γU s) : V) : N)) t := by
    have hOnV : Equation.IsGeodesicOn (I := J)
        (g'.restrictOpen (I := J) V)
        (fun s => Ψ (γU s)) ({t} : Set ℝ) := by
      intro s hs
      simpa only [Set.mem_singleton_iff] using hs ▸ hgeo_V
    have hOn :=
      (geodesicOn_open_iff (I := J) g' V
        (fun s => Ψ (γU s)) ({t} : Set ℝ)).mp hOnV
    exact hOn t (Set.mem_singleton t)
  have hmap_eq :
      (fun s => f (γ s)) =ᶠ[𝓝 t]
        (fun s => ((Ψ (γU s) : V) : N)) := by
    filter_upwards [hmem] with s hs
    dsimp only [Ψ]
    have hγUs : ((γU s : U) : M) = γ s := by
      simp only [γU, dite_eq_left hs]
    change f (γ s) =
      (Φ : M → N) ((γU s : U) : M)
    rw [hγUs]
    exact hfΦ hs.1
  exact Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at
    (I := J) (g := g') hmap_eq.eq_of_nhds hmap_eq hgeo_target

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [CompleteSpace F] [NeZero (Module.finrank ℝ F)] in
theorem geoEq_of_map_localIso
    [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric I M)
    (g' : SmoothRiemannianMetric J N)
    {f : M → N}
    (hld : IsLocalDiffeomorph I J ∞ f)
    (hpres : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w =
        g'.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (γ : ℝ → M) (t : ℝ)
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t)
    (hgeo : Equation.HasGeodesicEquationAt (I := J) g' (fun s => f (γ s)) t) :
    Equation.HasGeodesicEquationAt (I := I) g γ t := by
  classical
  obtain ⟨Φ, htΦ, hfΦ⟩ := hld (γ t)
  let U : Opens M :=
    ⟨Φ.source ∩ (chartAt H (γ t)).source,
      Φ.open_source.inter (chartAt H (γ t)).open_source⟩
  have hUΦ : (U : Set M) ⊆ Φ.source := fun _ hx => hx.1
  let V : Opens N :=
    ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hUΦ⟩
  let Ψ : Diffeomorph I J U V ∞ :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hUΦ
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : SecondCountableTopology H := I.secondCountableTopology
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let e : U ≃ₜ ((chartAt H (γ t)) '' (U : Set M)) :=
    (chartAt H (γ t)).homeomorphOfImageSubsetSource (fun _ hy => hy.2) rfl
  let : SecondCountableTopology U := e.secondCountableTopology
  let : SigmaCompactSpace U := inferInstance
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_iff_isSigmaCompact_univ.mpr (by
      simpa using isSigmaCompact_univ.image Ψ.toHomeomorph.continuous))
  let γtU : U := ⟨γ t, htΦ, mem_chart_source H (γ t)⟩
  let γU : ℝ → U := fun s =>
    if hs : γ s ∈ (U : Set M) then ⟨γ s, hs⟩ else γtU
  have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ (U : Set M) :=
    hγ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds γtU.property)
  have hγU_val : (fun s => ((γU s : U) : M)) =ᶠ[𝓝 t] γ := by
    filter_upwards [hmem] with s hs
    simp only [γU, dite_eq_left hs]
  have hγU_smooth : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γU t := by
    have hamb : ContMDiffAt 𝓘(ℝ, ℝ) I ∞
        (fun s => ((γU s : U) : M)) t :=
      hγ.congr_of_eventuallyEq hγU_val
    have hcod := codRestr_contMDiffAt
      (I := 𝓘(ℝ, ℝ)) (J := I) (V := U)
      (f := fun s => ((γU s : U) : M))
      (fun s => (γU s).property) hamb
    simpa only [Subtype.coe_eta] using hcod
  have hΦmfd :
      ∀ (x : U),
        mfderiv I J (Φ : M → N) (x : M) =
          mfderiv I J f (x : M) := by
    intro x
    have heq : f =ᶠ[𝓝 (x : M)] (Φ : M → N) :=
      Filter.eventuallyEq_of_mem
        (Φ.open_source.mem_nhds x.property.1) hfΦ
    exact heq.mfderiv_eq.symm
  have hmetric :
      g.restrictOpen (I := I) U =
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (g'.restrictOpen (I := J) V) Ψ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    dsimp only [Ψ]
    rw [SmoothRiemannianMetric.restrictOpen_inner,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner,
      SmoothRiemannianMetric.restrictOpen_inner,
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo,
      DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo,
      hΦmfd x]
    change g.inner (x : M) v w =
      g'.inner ((Ψ x : V) : N)
        (mfderiv I J f (x : M) v)
        (mfderiv I J f (x : M) w)
    have hval : ((Ψ x : V) : N) = f (x : M) := by
      change (Φ : M → N) (x : M) = f (x : M)
      exact (hfΦ x.property.1).symm
    rw [hval]
    exact hpres (x : M) v w
  have hmap_eq :
      (fun s => f (γ s)) =ᶠ[𝓝 t]
        (fun s => ((Ψ (γU s) : V) : N)) := by
    filter_upwards [hmem] with s hs
    dsimp only [Ψ]
    have hγUs : ((γU s : U) : M) = γ s := by
      simp only [γU, dite_eq_left hs]
    change f (γ s) = (Φ : M → N) ((γU s : U) : M)
    rw [hγUs]
    exact hfΦ hs.1
  have hgeo_target :
      Equation.HasGeodesicEquationAt (I := J) g'
        (fun s => ((Ψ (γU s) : V) : N)) t :=
    Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at
      (I := J) (g := g') hmap_eq.eq_of_nhds.symm hmap_eq.symm hgeo
  have hgeo_V :
      Equation.HasGeodesicEquationAt (I := J)
        (g'.restrictOpen (I := J) V) (fun s => Ψ (γU s)) t := by
    have hOn : Equation.IsGeodesicOn (I := J) g'
        (fun s => ((Ψ (γU s) : V) : N)) ({t} : Set ℝ) := by
      intro s hs
      simpa only [Set.mem_singleton_iff] using hs ▸ hgeo_target
    have hOnV :=
      (geodesicOn_open_iff (I := J) g' V
        (fun s => Ψ (γU s)) ({t} : Set ℝ)).mpr hOn
    exact hOnV t (Set.mem_singleton t)
  have hgeo_pull :
      Equation.HasGeodesicEquationAt (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (g'.restrictOpen (I := J) V) Ψ) γU t :=
    geoEq_of_mapCrossAt (I := I) (J := J)
      (g'.restrictOpen (I := J) V) Ψ γU t hγU_smooth hgeo_V
  have hgeo_U :
      Equation.HasGeodesicEquationAt (I := I)
        (g.restrictOpen (I := I) U) γU t := by
    rw [hmetric]
    exact hgeo_pull
  have hgeo_ambient :
      Equation.HasGeodesicEquationAt (I := I) g
        (fun s => ((γU s : U) : M)) t := by
    have hOnU : Equation.IsGeodesicOn (I := I)
        (g.restrictOpen (I := I) U) γU ({t} : Set ℝ) := by
      intro s hs
      simpa only [Set.mem_singleton_iff] using hs ▸ hgeo_U
    have hOn :=
      (geodesicOn_open_iff (I := I) g U γU ({t} : Set ℝ)).mp hOnU
    exact hOn t (Set.mem_singleton t)
  exact Equation.HasGeodesicEquationAt.congr_of_eventuallyEq_at
    (I := I) (g := g) hγU_val.eq_of_nhds.symm hγU_val.symm hgeo_ambient

omit [NeZero (Module.finrank ℝ E)] in
omit [CompleteSpace E] [CompleteSpace F] [NeZero (Module.finrank ℝ F)] in
theorem geoOn_map_localIso
    [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [BoundarylessManifold I M]
    [T2Space N] [BoundarylessManifold J N]
    (g : SmoothRiemannianMetric I M)
    (g' : SmoothRiemannianMetric J N)
    {f : M → N}
    (hld : IsLocalDiffeomorph I J ∞ f)
    (hpres : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w =
        g'.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    {γ : ℝ → M} {s : Set ℝ}
    (hs : IsOpen s) (hcont : ContinuousOn γ s)
    (hgeo : Equation.IsGeodesicOn (I := I) g γ s) :
    Equation.IsGeodesicOn (I := J) g' (fun t => f (γ t)) s := by
  intro t ht
  exact geoEq_map_localIso (I := I) (J := J) g g' hld hpres γ t
    (Chart.isGeodesicOn_contMDiffAt_infty (I := I) g hs ht hgeo hcont)
    (hgeo t ht)




end DifferentialGeometry.Geometry.Geodesic.Naturality.LocalIsometry
