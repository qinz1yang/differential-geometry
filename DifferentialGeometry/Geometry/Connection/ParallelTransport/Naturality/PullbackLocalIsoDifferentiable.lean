module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import DifferentialGeometry.Geometry.Connection.OpenTarget
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality.Pullback
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.OpenTarget
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality

open _root_.Bundle Filter _root_.Manifold Set TopologicalSpace
open scoped _root_.Topology _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [CompleteSpace F] [NeZero (Module.finrank ℝ F)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [CompleteSpace F] [NeZero (Module.finrank ℝ F)] in
theorem covDerivAlong_map_localIso_of_mdifferentiableAt
    [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N]
    (g : SmoothRiemannianMetric I M) (g' : SmoothRiemannianMetric J N)
    {f : M → N} (hld : IsLocalDiffeomorph I J ∞ f)
    (hpres : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = g'.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (γ : ℝ → M) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hV : DifferentiableAt ℝ (Derivative.CovariantDerivativeAlong.chartRepAt (I := I) γ V t) t) :
    mfderiv I J f (γ t) (Derivative.CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t) =
      Derivative.CovariantDerivativeAlong.covDerivAlong (I := J) g' (fun s => f (γ s))
        (fun s => mfderiv I J f (γ s) (V s)) t := by
  classical
  obtain ⟨Φ, htΦ, hfΦ⟩ := hld (γ t)
  let U : Opens M :=
    ⟨Φ.source ∩ (chartAt H (γ t)).source,
      Φ.open_source.inter (chartAt H (γ t)).open_source⟩
  have hUΦ : (U : Set M) ⊆ Φ.source := fun _ hx => hx.1
  let Un : Opens N :=
    ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hUΦ⟩
  let Ψ : Diffeomorph I J U Un ∞ :=
    DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hUΦ
  let γtU : U := ⟨γ t, htΦ, mem_chart_source H (γ t)⟩
  let γU : ℝ → U := fun s =>
    if hs : γ s ∈ (U : Set M) then ⟨γ s, hs⟩ else γtU
  let VU : ∀ s, TangentSpace I (γU s) := fun s => V s
  have hmem : ∀ᶠ s in 𝓝 t, γ s ∈ (U : Set M) :=
    hγ.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds γtU.property)
  have hγU_val : (fun s => ((γU s : U) : M)) =ᶠ[𝓝 t] γ := by
    filter_upwards [hmem] with s hs
    simp only [γU, dite_eq_left hs]
  have hγU_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γU t := by
    apply (DifferentialGeometry.Topology.mdifferentiableAt_subtypeVal_comp_iff U γU t).mp
    exact hγU_val.mdifferentiableAt_iff.mpr hγ
  have hΦmfd : ∀ x : U,
      mfderiv I J (Φ : M → N) (x : M) = mfderiv I J f (x : M) := by
    intro x
    have heq : f =ᶠ[𝓝 (x : M)] (Φ : M → N) :=
      Filter.eventuallyEq_of_mem
        (Φ.open_source.mem_nhds x.property.1) hfΦ
    exact heq.mfderiv_eq.symm
  have hmetric :
      g.restrictOpen (I := I) U =
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J)
          (g'.restrictOpen (I := J) Un) Ψ := by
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
      g'.inner ((Ψ x : Un) : N)
        (mfderiv I J f (x : M) v) (mfderiv I J f (x : M) w)
    have hval : ((Ψ x : Un) : N) = f (x : M) := by
      change (Φ : M → N) (x : M) = f (x : M)
      exact (hfΦ x.property.1).symm
    rw [hval]
    exact hpres (x : M) v w
  have hVU : DifferentiableAt ℝ (Derivative.CovariantDerivativeAlong.chartRepAt (I := I) γU VU t) t := by
    have h1 : Derivative.CovariantDerivativeAlong.chartRepAt (I := I) γU VU t =ᶠ[𝓝 t]
        Derivative.CovariantDerivativeAlong.chartRepAt (I := I) (fun s => ((γU s : U) : M)) VU t := by
      have hn : ∀ᶠ s in 𝓝 t,
          ((γU s : U) : M) ∈ (chartAt H ((γU t : U) : M)).source :=
        (((continuous_subtype_val.continuousAt.comp hγU_diff.continuousAt).tendsto).eventually
          ((chartAt H ((γU t : U) : M)).open_source.mem_nhds
            (mem_chart_source H ((γU t : U) : M))))
      filter_upwards [hn] with s hs
      change (trivializationAt E (TangentSpace I (M := U)) (γU t)).continuousLinearMapAt
          ℝ (γU s) (VU s) =
        (trivializationAt E (TangentSpace I (M := M)) ((γU t : U) : M)).continuousLinearMapAt
          ℝ ((γU s : U) : M) (VU s)
      exact congrArg (fun L => L (VU s))
        (DifferentialGeometry.Geometry.Connection.tangent_trivialization_open (I := I) U (γU t) (γU s) hs)
    have h2 : Derivative.CovariantDerivativeAlong.chartRepAt (I := I) (fun s => ((γU s : U) : M)) VU t =ᶠ[𝓝 t]
        Derivative.CovariantDerivativeAlong.chartRepAt (I := I) γ V t :=
      Derivative.chartRep_congr_curve (I := I)
        (γ := fun s => ((γU s : U) : M)) (γ' := γ) VU V hγU_val
        (Filter.Eventually.of_forall fun _ => rfl)
    exact ((h1.trans h2).differentiableAt_iff).mpr hV
  have hnat := covDerivAlong_pullback (I := I) (J := J)
    (g'.restrictOpen (I := J) Un) Ψ γU VU t hγU_diff hVU
  have hleft : (Derivative.CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t : E) =
      (Derivative.CovariantDerivativeAlong.covDerivAlong (I := I)
        (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J)
          (g'.restrictOpen (I := J) Un) Ψ) γU VU t : E) := by
    rw [← hmetric]
    rw [DifferentialGeometry.Geometry.covDerivAlong_restrictOpen g U γU VU t
      hγU_diff.continuousAt]
    exact Derivative.covDerivAlong_congr_curve (I := I) (γ := γ) (γ' := Subtype.val ∘ γU) g V
      (fun s => VU s) hγU_val.symm
      (Filter.Eventually.of_forall fun _ => rfl)
  have hΨmf : mfderiv I J f (γ t) = mfderiv I J (Ψ : U → Un) (γU t) := by
    ext v
    change mfderiv I J f (γ t) v =
      mfderiv I J (DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.toOpensDiffeo Φ hUΦ : U → Un) (γU t) v
    rw [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hUΦ (γU t) v]
    rw [show ((γU t : U) : M) = γ t from hγU_val.eq_of_nhds, hΦmfd γtU]
    rfl
  have hfield : ∀ᶠ s in 𝓝 t,
      ((mfderiv I J (Ψ : U → Un) (γU s) (VU s)) : F) =
        ((mfderiv I J f (γ s) (V s)) : F) := by
    filter_upwards [hmem] with s hs
    rw [DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.mfderiv_toOpensDiffeo Φ hUΦ (γU s) (VU s)]
    rw [show ((γU s : U) : M) = γ s from by simp only [γU, dite_eq_left hs],
      hΦmfd ⟨γ s, hs⟩]
    rfl
  have hcont : ContinuousAt (fun s : ℝ => Ψ (γU s)) t :=
    Ψ.contMDiff_toFun.continuous.continuousAt.comp hγU_diff.continuousAt
  have hmap : (fun s => ((Ψ (γU s) : Un) : N)) =ᶠ[𝓝 t] (fun s => f (γ s)) := by
    filter_upwards [hmem] with s hs
    dsimp only [Ψ]
    have hγUs : ((γU s : U) : M) = γ s := by simp only [γU, dite_eq_left hs]
    change (Φ : M → N) ((γU s : U) : M) = f (γ s)
    rw [hγUs]
    exact (hfΦ hs.1).symm
  let A : TangentSpace I (γU t) := Derivative.CovariantDerivativeAlong.covDerivAlong (I := I)
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (I := I) (J := J)
      (g'.restrictOpen (I := J) Un) Ψ) γU VU t
  let Wt : ∀ s, TangentSpace J (Ψ (γU s)) :=
    fun s => mfderiv I J (Ψ : U → Un) (γU s) (VU s)
  have hstep1 : mfderiv I J f (γ t) (Derivative.CovariantDerivativeAlong.covDerivAlong (I := I) g γ V t) =
      mfderiv I J (Ψ : U → Un) (γU t) A := by
    rw [hleft, hΨmf]
    rfl
  have hstep2 : mfderiv I J (Ψ : U → Un) (γU t) A =
      Derivative.CovariantDerivativeAlong.covDerivAlong (I := J) (g'.restrictOpen (I := J) Un)
        (fun s => Ψ (γU s)) Wt t := hnat
  have hstep3 : Derivative.CovariantDerivativeAlong.covDerivAlong (I := J) (g'.restrictOpen (I := J) Un)
        (fun s => Ψ (γU s)) Wt t =
      Derivative.CovariantDerivativeAlong.covDerivAlong (I := J) g' (fun s => ((Ψ (γU s) : Un) : N)) Wt t :=
    DifferentialGeometry.Geometry.covDerivAlong_restrictOpen g' Un
      (fun s => Ψ (γU s)) Wt t hcont
  have hstep4 : Derivative.CovariantDerivativeAlong.covDerivAlong (I := J) g' (fun s => ((Ψ (γU s) : Un) : N)) Wt t =
      Derivative.CovariantDerivativeAlong.covDerivAlong (I := J) g' (fun s => f (γ s))
        (fun s => mfderiv I J f (γ s) (V s)) t :=
    Derivative.covDerivAlong_congr_curve (I := J) g'
      (γ := fun s => ((Ψ (γU s) : Un) : N))
      (γ' := fun s => f (γ s)) Wt
      (fun s => mfderiv I J f (γ s) (V s)) hmap hfield
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

end DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality

end

noncomputable section

namespace DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality

open _root_.Bundle Filter Set TopologicalSpace
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] [T2Space N]

theorem covDerivAlong_map_of_local_isometry_on_of_mdifferentiableAt
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} {U : Set M} (hU : IsOpen U)
    (hf : IsLocalDiffeomorphOn I J ∞ f U)
    (hmetric : ∀ (x : M), x ∈ U → ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (gamma : ℝ → M) (V : ∀ s, TangentSpace I (gamma s)) {t : ℝ}
    (ht : gamma t ∈ U) (hgamma : MDifferentiableAt 𝓘(ℝ, ℝ) I gamma t)
    (hV : DifferentiableAt ℝ (Derivative.CovariantDerivativeAlong.chartRepAt (I := I) gamma V t) t) :
    mfderiv I J f (gamma t) (Derivative.CovariantDerivativeAlong.covDerivAlong g gamma V t) =
      Derivative.CovariantDerivativeAlong.covDerivAlong h (fun s ↦ f (gamma s))
        (fun s ↦ mfderiv I J f (gamma s) (V s)) t := by
  classical
  let O : Opens M := ⟨U, hU⟩
  let gammaO : ℝ → O := fun s ↦
    if hs : gamma s ∈ U then ⟨gamma s, hs⟩ else ⟨gamma t, ht⟩
  let VO : ∀ s, TangentSpace I (gammaO s) := fun s ↦ V s
  have hmem : ∀ᶠ s in 𝓝 t, gamma s ∈ U :=
    hgamma.continuousAt.preimage_mem_nhds (hU.mem_nhds ht)
  have heq : (fun s ↦ (gammaO s : M)) =ᶠ[𝓝 t] gamma := by
    filter_upwards [hmem] with s hs
    simp only [gammaO, dite_eq_left hs]
  have hgammaO : MDifferentiableAt 𝓘(ℝ, ℝ) I gammaO t := by
    apply (DifferentialGeometry.Topology.mdifferentiableAt_subtypeVal_comp_iff O gammaO t).mp
    exact heq.mdifferentiableAt_iff.mpr hgamma
  have hfO : IsLocalDiffeomorph I J ∞ (fun x : O ↦ f (x : M)) :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open O hf
  have hmetricO (x : O) (v w : TangentSpace I x) :
      (g.restrictOpen O).inner x v w =
        h.inner (f x) (mfderiv I J (fun y : O ↦ f (y : M)) x v)
          (mfderiv I J (fun y : O ↦ f (y : M)) x w) := by
    change g.inner (x : M) v w = _
    rw [DifferentialGeometry.mfderiv_restrict_open (I := I) (J := J) f O x]
    exact hmetric x x.2 v w
  have hVO : DifferentiableAt ℝ (Derivative.CovariantDerivativeAlong.chartRepAt (I := I) gammaO VO t) t := by
    have hchart : Derivative.CovariantDerivativeAlong.chartRepAt (I := I) gammaO VO t =ᶠ[𝓝 t]
        Derivative.CovariantDerivativeAlong.chartRepAt (I := I) (fun s ↦ (gammaO s : M)) VO t := by
      have hn : ∀ᶠ s in 𝓝 t,
          (gammaO s : M) ∈ (chartAt H (gammaO t : M)).source :=
        (continuous_subtype_val.continuousAt.comp hgammaO.continuousAt).eventually
          ((chartAt H (gammaO t : M)).open_source.mem_nhds
            (mem_chart_source H (gammaO t : M)))
      filter_upwards [hn] with s hs
      change (trivializationAt E (TangentSpace I (M := O)) (gammaO t)).continuousLinearMapAt
          ℝ (gammaO s) (VO s) =
        (trivializationAt E (TangentSpace I (M := M)) (gammaO t : M)).continuousLinearMapAt
          ℝ (gammaO s : M) (VO s)
      exact congrArg (fun L => L (VO s))
        (DifferentialGeometry.Geometry.Connection.tangent_trivialization_open O (gammaO t) (gammaO s) hs)
    have hrep := Derivative.chartRep_congr_curve (I := I)
      (γ := fun s ↦ (gammaO s : M)) (γ' := gamma) VO V heq
      (Eventually.of_forall fun _ ↦ rfl)
    exact ((hchart.trans hrep).differentiableAt_iff).mpr hV
  have hnat := covDerivAlong_map_localIso_of_mdifferentiableAt (g.restrictOpen O) h hfO hmetricO
    gammaO VO t hgammaO hVO
  have hleft : (Derivative.CovariantDerivativeAlong.covDerivAlong (g.restrictOpen O) gammaO VO t : E) =
      Derivative.CovariantDerivativeAlong.covDerivAlong g gamma V t :=
    (DifferentialGeometry.Geometry.covDerivAlong_restrictOpen g O gammaO VO t
      hgammaO.continuousAt).trans
        (Derivative.covDerivAlong_congr_curve g VO V heq (Eventually.of_forall fun _ ↦ rfl))
  have hmf : (mfderiv I J (fun x : O ↦ f (x : M)) (gammaO t) : E →L[ℝ] F) =
      (mfderiv I J f (gamma t) : E →L[ℝ] F) := by
    have hrestrict : (mfderiv I J (fun x : O ↦ f (x : M)) (gammaO t) : E →L[ℝ] F) =
        (mfderiv I J f (gammaO t : M) : E →L[ℝ] F) :=
      DifferentialGeometry.mfderiv_restrict_open (I := I) (J := J) f O (gammaO t)
    have hpoint : (mfderiv I J f (gammaO t : M) : E →L[ℝ] F) =
        (mfderiv I J f (gamma t) : E →L[ℝ] F) := by
      congr 1
      exact heq.eq_of_nhds
    exact hrestrict.trans hpoint
  have hmap : (fun s ↦ f (gammaO s : M)) =ᶠ[𝓝 t] (fun s ↦ f (gamma s)) := by
    filter_upwards [heq] with s hs
    exact congrArg f hs
  have hfield : ∀ᶠ s in 𝓝 t,
      (mfderiv I J (fun x : O ↦ f (x : M)) (gammaO s) (VO s) : F) =
        mfderiv I J f (gamma s) (V s) := by
    filter_upwards [heq] with s hs
    rw [DifferentialGeometry.mfderiv_restrict_open]
    exact congrArg (fun x : M ↦ mfderiv I J f x (V s)) hs
  have hright := Derivative.covDerivAlong_congr_curve h
    (fun s ↦ mfderiv I J (fun x : O ↦ f (x : M)) (gammaO s) (VO s))
    (fun s ↦ mfderiv I J f (gamma s) (V s)) hmap hfield
  have hstart : (mfderiv I J f (gamma t) (Derivative.CovariantDerivativeAlong.covDerivAlong g gamma V t) : F) =
      mfderiv I J (fun x : O ↦ f (x : M)) (gammaO t)
        (Derivative.CovariantDerivativeAlong.covDerivAlong (g.restrictOpen O) gammaO VO t) := by
    exact (congrArg (fun z : E ↦ (mfderiv I J f (gamma t) z : F)) hleft.symm).trans
      (congrArg (fun L : E →L[ℝ] F ↦ L (Derivative.CovariantDerivativeAlong.covDerivAlong (g.restrictOpen O) gammaO VO t))
        hmf.symm)
  exact hstart.trans (hnat.trans hright)

end DifferentialGeometry.Geometry.Connection.ParallelTransport.Naturality

end
