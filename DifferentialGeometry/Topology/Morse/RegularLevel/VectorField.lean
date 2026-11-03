module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import DifferentialGeometry.Topology.Morse.NormalForm.Manifold
public import DifferentialGeometry.Topology.Manifold.MFDeriv.Interior
public import DifferentialGeometry.Topology.Manifold.ModelWithCorners
public import DifferentialGeometry.Topology.Manifold.RegularLevel.Collar.ManifoldField
public import DifferentialGeometry.Topology.Morse.CriticalPoint
public import DifferentialGeometry.Analysis.ODE.Flow.Velocity
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.FunLike.IsApply
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Push
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Algebra.UniformMulAction
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

namespace DifferentialGeometry.Topology.Morse

open _root_.Manifold Set Bundle Filter
open scoped _root_.Manifold ContDiff _root_.Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {I : ModelWithCorners ℝ E H}

omit [FiniteDimensional ℝ E] in
private theorem mfderiv_mpullback_id
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace G M] {J : ModelWithCorners ℝ F G}
    [IsManifold I ∞ M] [IsManifold J ∞ M]
    (χ : PartialDiffeomorph I J M M ∞) (hχid : (χ : M → M) = id)
    (hχsrc : χ.source = Set.univ)
    {f : M → ℝ} {V : (x : M) → TangentSpace J x} {x : M}
    (hf : MDifferentiableAt J 𝓘(ℝ, ℝ) f x) :
    mfderiv J 𝓘(ℝ, ℝ) f x (V x) =
      mfderiv I 𝓘(ℝ, ℝ) f x (VectorField.mpullback I J (id : M → M) V x) := by
  have hxsrc : x ∈ χ.source := by simp [hχsrc]
  have hInv : (mfderiv I J (id : M → M) x).IsInvertible := by
    have h := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph χ
      (by simp) hxsrc
    rwa [hχid] at h
  have hleft : mfderiv I J (id : M → M) x
      (VectorField.mpullback I J (id : M → M) V x) = V x := by
    change (mfderiv I J (id : M → M) x)
      ((mfderiv I J (id : M → M) x).inverse (V x)) = V x
    exact hInv.self_apply_inverse (V x)
  have hmid : MDifferentiableAt I J (id : M → M) x := by
    have h := χ.mdifferentiableAt (by simp) hxsrc
    rwa [hχid] at h
  have hcomp := mfderiv_comp (I := I) (I' := J) (I'' := 𝓘(ℝ, ℝ)) (x := x)
    (g := f) (f := (id : M → M)) hf hmid
  have hcomp' : mfderiv I 𝓘(ℝ, ℝ) f x =
      (mfderiv J 𝓘(ℝ, ℝ) f x).comp (mfderiv I J (id : M → M) x) := by
    simpa using hcomp
  have h := congrArg (fun A => A (VectorField.mpullback I J (id : M → M) V x)) hcomp'
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [hleft] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
private theorem exists_vector_of_fderiv_ne_zero (g : E → ℝ) (y : E)
    (h : fderiv ℝ g y ≠ 0) :
    ∃ v : E, (fderiv ℝ g y) v ≠ 0 := by
  by_contra! hv
  apply h
  ext v
  exact hv v

omit [FiniteDimensional ℝ E] in
private theorem chartRep_contDiffOn (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (x₀ : M) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E => f ((extChartAt I x₀).symm y))
      (extChartAt I x₀).target := by
  have hc : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f Set.univ := by
    intro x hx
    exact hf x
  have hcsub : ContMDiffOn I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f (chartAt H x₀).source :=
    hc.mono (by intro x hx; trivial)
  have hc' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ '' (chartAt H x₀).source) :=
    (contMDiffOn_iff_source_of_mem_maximalAtlas (I := I) (I' := 𝓘(ℝ, ℝ))
    (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (e := chartAt H x₀) (IsManifold.chart_mem_maximalAtlas x₀)
    (s := (chartAt H x₀).source) (hs := by intro x hx; exact hx)).1 hcsub
  have hcd : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ '' (chartAt H x₀).source) :=
    (contMDiffOn_iff_contDiffOn).1 hc'
  have hrange : extChartAt I x₀ '' (chartAt H x₀).source = (extChartAt I x₀).target := by
    exact (OpenPartialHomeomorph.extend_target_eq_image_source (f := chartAt H x₀) (I := I)).symm
  rw [show (fun y : E => f ((extChartAt I x₀).symm y)) = f ∘ (extChartAt I x₀).symm by rfl]
  rwa [← hrange]

omit [FiniteDimensional ℝ E] in
theorem tangentTrivializationAt_apply (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ M] (x₀ x : M)
    (hx : x ∈ (extChartAt I x₀).source) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x₀ ⟨x, v⟩).2 =
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E))
        (extChartAt I x₀ x) ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x) v) := by
  exact DifferentialGeometry.Analysis.ODE.tangentTrivializationAt_apply (I := I) x₀ x hx v

omit [FiniteDimensional ℝ E] in
theorem localUnitSpeedVectorField_at_noncritical (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [IsManifold I ∞ M] (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    {x₀ : M} (hcrit : ¬ IsCriticalPointAt I f x₀) :
    ∃ v₀ : E,
      (fderiv ℝ (fun y : E => f ((extChartAt I x₀).symm y)) (extChartAt I x₀ x₀)) v₀ ≠ 0 ∧
      ∃ W : (x : M) → TangentSpace I x,
        ∀ x ∈ (extChartAt I x₀).source,
          (fderiv ℝ (fun y : E => f ((extChartAt I x₀).symm y)) (extChartAt I x₀ x)) v₀ ≠ 0 →
          tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E))
              (extChartAt I x₀ x)
              ((mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x) (W x)) =
              -(((fderiv ℝ (fun y : E => f ((extChartAt I x₀).symm y))
                  (extChartAt I x₀ x)) v₀)⁻¹) • v₀ ∧
          (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (W x)) = -1 := by
  have hgOn : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E => f ((extChartAt I x₀).symm y))
      (extChartAt I x₀).target := chartRep_contDiffOn I f hf x₀
  have hmemx₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target :=
    (extChartAt I x₀).map_source (mem_extChartAt_source x₀)
  have hcritChart : fderiv ℝ (fun y : E => f ((extChartAt I x₀).symm y))
      (extChartAt I x₀ x₀) ≠ 0 := by
    have hiff := isCriticalPointAt_iff_chart_fderiv (I := I) (f := f) hf (p := x₀)
    intro hz
    exact hcrit (hiff.2 hz)
  rcases exists_vector_of_fderiv_ne_zero (fun y : E => f ((extChartAt I x₀).symm y))
    (extChartAt I x₀ x₀) hcritChart with ⟨v₀, hv₀⟩
  let e : PartialEquiv M E := extChartAt I x₀
  let g : E → ℝ := fun y => f (e.symm y)
  let a : M → ℝ := fun x => (fderiv ℝ g (e x)) (v₀)
  let W : (x : M) → TangentSpace I x := fun x =>
    (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
      (tangentSpaceModelContinuousLinearEquiv (I := I) (e.symm (e x))
        ((mfderivWithin 𝓘(ℝ, E) I e.symm (range I) (e x))
          ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (e x)).symm
            (-(a x)⁻¹ • v₀))))
  refine ⟨v₀, ?_, W, ?_⟩
  · simpa [g, e] using hv₀
  intro x hx hane
  have hane_g : (fderiv ℝ g (e x)) (v₀) ≠ 0 := by
    simpa [g, e] using hane
  have hepx : e.symm (e x) = x := e.left_inv hx
  have hmemx : e x ∈ (extChartAt I x₀).target := e.map_source hx
  have hmdg := ((hgOn (e x) hmemx).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hmemx)).differentiableAt
    (by norm_num : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
  have hxsrc : x ∈ (chartAt H x₀).source := by
    rwa [extChartAt_source (I := I) (x := x₀)] at hx
  have hmdchart := (contMDiffAt_extChartAt' (I := I)
    (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞)) (x := x₀) hxsrc).mdifferentiableAt (by norm_num)
  have hcomp := mfderiv_comp (x := x) (g := g) (f := e) (hg := hmdg.mdifferentiableAt) (hf := hmdchart)
  have hfuneq : (fun y : M => f y) =ᶠ[nhds x] (fun y : M => g (e y)) := by
    have hsrcopen : IsOpen e.source := isOpen_extChartAt_source x₀
    exact Filter.eventuallyEq_of_mem (by simpa [e] using (hsrcopen.mem_nhds hx))
      (fun y hy => congrArg f (e.left_inv hy).symm)
  have heq := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) hfuneq
  have hge : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (e x) = fderiv ℝ g (e x) := by
    exact (mfderiv_eq_fderiv (𝕜 := ℝ) (E := E) (E' := ℝ) (f := g) (x := e x))
  have hid := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (x := x₀)
    (y := e x) (by simpa [e] using hmemx)
  have hidRaw :
      (mfderiv I 𝓘(ℝ, E) e (e.symm (e x))).comp
          (mfderivWithin 𝓘(ℝ, E) I e.symm (range I) (e x)) =
        ContinuousLinearMap.id ℝ
          (TangentSpace 𝓘(ℝ, E) (e x)) := by
    simpa [e] using hid
  have hidModel :
      tangentLinearMapToModel
          ((mfderiv I 𝓘(ℝ, E) e (e.symm (e x))).comp
            (mfderivWithin 𝓘(ℝ, E) I e.symm (range I) (e x))) =
        (1 : E →L[ℝ] E) :=
    congrArg (fun A => tangentLinearMapToModel A) hidRaw
  have hidapplyRaw : ∀ w : E,
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E))
          (e (e.symm (e x)))
        ((mfderiv I 𝓘(ℝ, E) e (e.symm (e x)))
          ((mfderivWithin 𝓘(ℝ, E) I e.symm (range I) (e x))
            ((tangentSpaceModelContinuousLinearEquiv
              (I := 𝓘(ℝ, E)) (e x)).symm w))) = w := by
    intro w
    have hw := DFunLike.congr_fun hidModel w
    calc
      _ = tangentLinearMapToModel
          ((mfderiv I 𝓘(ℝ, E) e (e.symm (e x))).comp
            (mfderivWithin 𝓘(ℝ, E) I e.symm (range I) (e x))) w := by
          rw [tangentLinearMapToModel_apply, ContinuousLinearMap.comp_apply]
      _ = (1 : E →L[ℝ] E) w := hw
      _ = w := by rfl
  rw [hepx] at hidapplyRaw
  have hchartW :
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (e x)
          ((mfderiv I 𝓘(ℝ, E) e x) (W x)) =
        -(a x)⁻¹ • (v₀ : E) := by
    dsimp only [W]
    rw [hepx]
    simpa only [ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using
      hidapplyRaw (-(a x)⁻¹ • (v₀ : E))
  have hfinal : (fderiv ℝ g (e x)) (-(a x)⁻¹ • (v₀ : E)) = -1 := by
    rw [(fderiv ℝ g (e x)).map_smul]
    rw [smul_eq_mul]
    have haval : (fderiv ℝ g (e x)) (v₀) = a x := by
      dsimp [a]
    rw [← haval]
    field_simp [hane_g]
  have heqModel := congrArg (fun A => tangentLinearMapToModel A) heq
  have hcompModel := congrArg (fun A => tangentLinearMapToModel A) hcomp
  have hgeModel :
      tangentLinearMapToModel
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (e x)) =
        fderiv ℝ g (e x) :=
    congrArg (fun A => tangentLinearMapToModel A) hge
  have hmain :
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (f x)
          ((mfderiv I 𝓘(ℝ, ℝ) f x) (W x)) = -1 := by
    let wx := tangentSpaceModelContinuousLinearEquiv (I := I) x (W x)
    calc
      _ = tangentLinearMapToModel (mfderiv I 𝓘(ℝ, ℝ) f x) wx := by
        rw [tangentLinearMapToModel_apply]
        simp [wx]
      _ = tangentLinearMapToModel
          (mfderiv I 𝓘(ℝ, ℝ) (fun y => g (e y)) x) wx :=
        DFunLike.congr_fun heqModel wx
      _ = tangentLinearMapToModel
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (e x)).comp
            (mfderiv I 𝓘(ℝ, E) e x)) wx :=
        DFunLike.congr_fun hcompModel wx
      _ = tangentLinearMapToModel
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g (e x))
            (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (e x)
              ((mfderiv I 𝓘(ℝ, E) e x) (W x))) := by
        rw [tangentLinearMapToModel_apply, tangentLinearMapToModel_apply,
          ContinuousLinearMap.comp_apply]
        simp [wx]
      _ = fderiv ℝ g (e x)
          (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (e x)
            ((mfderiv I 𝓘(ℝ, E) e x) (W x))) := by
        rw [hgeModel]
      _ = -1 := by
        rw [hchartW]
        exact hfinal
  have hts : (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (W x)) =
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) (f x)
        ((mfderiv I 𝓘(ℝ, ℝ) f x) (W x)) := by
    rfl
  constructor
  · change
      tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) (e x)
          ((mfderiv I 𝓘(ℝ, E) e x) (W x)) =
        -(((fderiv ℝ (fun y : E => f (e.symm y)) (e x))
          (v₀))⁻¹) •
          (v₀ : E)
    simpa only [a, g] using hchartW
  · rw [hts]
    exact hmain

omit [FiniteDimensional ℝ E] in
theorem exists_open_unitSpeedVectorField_at_noncritical (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [IsManifold I ∞ M] (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    {x₀ : M} (hcrit : ¬ IsCriticalPointAt I f x₀) :
    ∃ (U : Set M), x₀ ∈ U ∧ IsOpen U ∧
      ∃ W : (x : M) → TangentSpace I x,
        (∀ x ∈ U, (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (W x)) = -1) ∧
        ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
          (fun x : M => (⟨x, W x⟩ : TangentBundle I M)) U := by
  rcases localUnitSpeedVectorField_at_noncritical I f hf hcrit with ⟨v₀, hv₀, W, hW⟩
  let p : M → ℝ := fun x => (fderiv ℝ (fun y : E => f ((extChartAt I x₀).symm y))
    (extChartAt I x₀ x)) (v₀)
  have hgOn : ContDiffOn ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E => f ((extChartAt I x₀).symm y))
      (extChartAt I x₀).target := chartRep_contDiffOn I f hf x₀
  have hcont : ContinuousOn p (extChartAt I x₀).source := by
    have hfd : ContDiffOn ℝ 1 (fderiv ℝ (fun y : E => f ((extChartAt I x₀).symm y)))
        (extChartAt I x₀).target :=
      hgOn.fderiv_of_isOpen (isOpen_extChartAt_target x₀)
        (by
          change (↑(2 : ℕ∞) : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
          exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hcontfd : ContinuousOn (fderiv ℝ (fun y : E => f ((extChartAt I x₀).symm y)))
        (extChartAt I x₀).target := hfd.continuousOn
    have hconte : ContinuousOn (extChartAt I x₀) (extChartAt I x₀).source := by
      simpa [extChartAt_source (I := I) (x := x₀)] using
        (contMDiffOn_extChartAt (I := I) (n := (↑(⊤ : ℕ∞) : WithTop ℕ∞))
          (x := x₀)).continuousOn
    have hcomp' : ContinuousOn (fun x : M =>
        (fderiv ℝ (fun y : E => f ((extChartAt I x₀).symm y))) (extChartAt I x₀ x))
        (extChartAt I x₀).source :=
      hcontfd.comp hconte (by intro x hx; exact (extChartAt I x₀).map_source hx)
    have happly : Continuous (fun L : (E →L[ℝ] ℝ) => L (v₀)) :=
      (ContinuousLinearMap.apply ℝ ℝ (v₀) : (E →L[ℝ] ℝ) →L[ℝ] ℝ).cont
    simpa [p, Function.comp_def] using (happly.comp_continuousOn hcomp')
  have hmem : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hne₀ : p x₀ ≠ 0 := by
    simpa [p] using hv₀
  have hV : {x : M | p x ≠ 0} ∈ nhds x₀ := by
    have hcontAt : ContinuousAt p x₀ :=
      (hcont x₀ hmem).continuousAt ((isOpen_extChartAt_source x₀).mem_nhds hmem)
    exact hcontAt.preimage_mem_nhds (isOpen_ne.mem_nhds hne₀)
  rcases mem_nhds_iff.mp hV with ⟨V, hVsub, hVopen, hVx₀⟩
  let U : Set M := V ∩ (extChartAt I x₀).source
  have hUopen : IsOpen U := hVopen.inter (isOpen_extChartAt_source x₀)
  refine ⟨U, ?_, hUopen, W, ?_, ?_⟩
  · exact ⟨hVx₀, hmem⟩
  · intro x hx
    have hxV : x ∈ V := hx.1
    have hpx : p x ≠ 0 := hVsub hxV
    exact (hW x hx.2 (by simpa [p] using hpx)).2
  · intro x hx
    have hmd' : ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => (⟨x, W x⟩ : TangentBundle I M)) x := by
      rw [Bundle.Trivialization.contMDiffAt_section_iff (e := trivializationAt E (TangentSpace I) x₀)]
      · have hfib : (fun y : M => (trivializationAt E (TangentSpace I) x₀ ⟨y, W y⟩).2) =ᶠ[nhds x]
            (fun y : M => -((fderiv ℝ (fun z : E => f ((extChartAt I x₀).symm z)) (extChartAt I x₀ y))
                (v₀))⁻¹ • (v₀ : E)) := by
          exact Filter.eventuallyEq_of_mem (hUopen.mem_nhds hx) (fun y hy => by
            rw [tangentTrivializationAt_apply I x₀ y hy.2 (W y)]
            exact (hW y hy.2 (by
              have hyV : y ∈ V := hy.1
              have hpy : p y ≠ 0 := hVsub hyV
              simpa [p] using hpy)).1)
        have hc : ContMDiffAt I 𝓘(ℝ, E) ∞
            (fun y : M => -((fderiv ℝ (fun z : E => f ((extChartAt I x₀).symm z)) (extChartAt I x₀ y))
                (v₀))⁻¹ • (v₀ : E)) x := by
          have hxU : x ∈ U := hx
          have hxVx : x ∈ V ∧ x ∈ (chartAt H x₀).source := by
            simpa [U, extChartAt_source (I := I) (x := x₀)] using hxU
          have hxsrc : x ∈ (chartAt H x₀).source := hxVx.2
          have hmemz : extChartAt I x₀ x ∈ (extChartAt I x₀).target :=
            (extChartAt I x₀).map_source hx.2
          have hpart : ContDiffAt ℝ ∞ (fun z : E =>
              (fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)) z) (v₀))
              (extChartAt I x₀ x) := by
            have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)))
                (extChartAt I x₀).target :=
              ((contDiffOn_infty_iff_fderiv_of_isOpen (isOpen_extChartAt_target x₀)).1
                hgOn).2
            have hc' : ContDiffOn ℝ ∞ (fun z : E =>
                (fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)) z) (v₀))
                (extChartAt I x₀).target :=
              hfd.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞
                (fun _ : E => (v₀ : E)) (extChartAt I x₀).target)
            exact (hc' (extChartAt I x₀ x) hmemz).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hmemz)
          have hne : (fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)) (extChartAt I x₀ x))
              (v₀) ≠ 0 := by
            simpa [p] using hVsub hx.1
          have hF : ContDiffAt ℝ ∞ (fun t : ℝ => -t⁻¹ • (v₀ : E)) (p x) := by
            have hinv : ContDiffAt ℝ ∞ (fun t : ℝ => t⁻¹) (p x) := by
              exact ContDiffAt.inv (contDiffAt_id : ContDiffAt ℝ ∞ (fun t : ℝ => t) (p x)) (by
                dsimp [p]
                exact hne)
            have hlin : (fun c : ℝ => c • (v₀ : E)) =
                ((1 : ℝ →L[ℝ] ℝ).smulRight (v₀ : E) : ℝ →L[ℝ] E) := by
              funext c
              simp [ContinuousLinearMap.smulRight_apply]
            have hsmul : ContDiffAt ℝ ∞ (fun c : ℝ => c • (v₀ : E)) (-(p x)⁻¹) := by
              rw [hlin]
              exact ((1 : ℝ →L[ℝ] ℝ).smulRight (v₀ : E) : ℝ →L[ℝ] E).contDiff.contDiffAt
            exact (ContDiffAt.comp (x := p x) (g := fun c : ℝ => c • (v₀ : E))
              (f := fun t : ℝ => -t⁻¹) (hg := hsmul) (hf := hinv.neg))
          have hcomp' : ContDiffAt ℝ ∞ (fun z : E =>
              -((fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)) z) (v₀))⁻¹ •
                (v₀ : E)) (extChartAt I x₀ x) := by
            have hz : (fun z : E =>
                -((fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)) z) (v₀))⁻¹ •
                  (v₀ : E)) =
                (fun t : ℝ => -t⁻¹ • (v₀ : E)) ∘
                  (fun z : E => (fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)) z)
                    (v₀)) := by
              funext z
              rfl
            rw [hz]
            exact hF.comp (extChartAt I x₀ x) hpart
          have heq : (fun z : E =>
              -((fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w))
                  (extChartAt I x₀ ((extChartAt I x₀).symm z))) (v₀))⁻¹ •
                (v₀ : E)) =ᶠ[nhds (extChartAt I x₀ x)]
              (fun z : E => -((fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)) z)
                  (v₀))⁻¹ • (v₀ : E)) := by
            exact Filter.eventuallyEq_of_mem
              ((isOpen_extChartAt_target x₀).mem_nhds hmemz) (fun z hz => by
                have hz' : (extChartAt I x₀) ((extChartAt I x₀).symm z) = z :=
                  (extChartAt I x₀).right_inv hz
                change -((fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w))
                    (extChartAt I x₀ ((extChartAt I x₀).symm z))) (v₀))⁻¹ •
                      (v₀ : E) =
                    -((fderiv ℝ (fun w : E => f ((extChartAt I x₀).symm w)) z)
                      (v₀))⁻¹ • (v₀ : E)
                rw [hz'])
          have hcdComposed : ContDiffAt ℝ ∞ ((fun y : M =>
              -((fderiv ℝ (fun z : E => f ((extChartAt I x₀).symm z)) (extChartAt I x₀ y))
                  (v₀))⁻¹ • (v₀ : E)) ∘ (extChartAt I x₀).symm)
              (extChartAt I x₀ x) := by
            exact ContDiffAt.congr_of_eventuallyEq hcomp' heq
          have hmdComposed : ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
              ((fun y : M => -((fderiv ℝ (fun z : E => f ((extChartAt I x₀).symm z)) (extChartAt I x₀ y))
                  (v₀))⁻¹ • (v₀ : E)) ∘ (extChartAt I x₀).symm)
              (range I) (extChartAt I x₀ x) := by
            exact (contMDiffWithinAt_iff_contDiffWithinAt.mpr hcdComposed.contDiffWithinAt)
          rw [contMDiffAt_iff_source_of_mem_source (x := x₀) (x' := x) hxsrc]
          exact hmdComposed
        exact ContMDiffAt.congr_of_eventuallyEq hc hfib
      · simpa [U] using hx.2
    exact hmd'.contMDiffWithinAt (s := U)

private theorem exists_unitSpeedVectorField_on_compact_of_nontrivial
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] [Nontrivial E]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (K : Set M)
    (hcompact : IsCompact K)
    (hregular : ∀ x ∈ K, ¬ IsCriticalPointAt I f x) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => (⟨x, V x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport V) ∧
      (∀ x ∈ K,
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) = -1) ∧
      (∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ∧
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ≤ 0) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    ((Module.finrank_pos (R := ℝ) (M := E)).ne')
  let L : E ≃L[ℝ] MorseModel (m + 1) :=
    ContinuousLinearEquiv.ofFinrankEq (hm.trans (Module.finrank_fin_fun ℝ).symm)
  let J := I.transContinuousLinearEquiv L
  let : J.Boundaryless := ModelWithCorners.boundaryless_transContinuousLinearEquiv I L
  have hfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ f :=
    L.contMDiff_transContinuousLinearEquiv_left.mpr hf
  have hrJ : ∀ x ∈ K, ¬ IsCriticalPointAt J f x := by
    intro x hx h
    exact hregular x hx ((isCriticalPointAt_transContinuousLinearEquiv_iff I L f x).mp h)
  obtain ⟨O, hO, hKO, V₀, hV₀, -, hV₀df⟩ :=
    DifferentialGeometry.Manifold.RegularLevel.exists_unitSpeed_near_compact_regularSet_manifold
      J hfJ hcompact hrJ
  obtain ⟨ρ, hρ, hρc, hρone, hρsupp, hρrange⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hcompact hO hKO
  let χ : PartialDiffeomorph I J M M ∞ :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M L).toPartialDiffeomorph
  have hχsrc : χ.source = Set.univ := rfl
  have hχid : (χ : M → M) = id := by
    funext y
    rfl
  let U₀ : (x : M) → TangentSpace I x :=
    fun x => VectorField.mpullback I J (id : M → M) V₀ x
  have hdfeq (x : M) :
      mfderiv J 𝓘(ℝ, ℝ) f x (V₀ x) =
        mfderiv I 𝓘(ℝ, ℝ) f x (U₀ x) :=
    mfderiv_mpullback_id χ hχid hχsrc (hfJ.mdifferentiableAt (by simp))
  have hU₀ : ContMDiff I I.tangent ∞
      (fun x : M => (⟨x, U₀ x⟩ : TangentBundle I M)) := by
    rw [← contMDiffOn_univ]
    have hV₀On : ContMDiffOn J J.tangent ∞
        (fun x : M => (⟨x, V₀ x⟩ : TangentBundle J M)) χ.target := by
      simpa [χ] using hV₀.contMDiffOn
    have h := DifferentialGeometry.VectorField.contMDiffOn_mpullback_partialDiffeomorph
      (I := I) (J := J) (M := M) (N := M) (f := χ) (m := ∞) (n := ∞)
      (by simp) hV₀On
    rw [hχid] at h
    simpa [U₀, hχsrc] using h
  let W : (x : M) → TangentSpace I x := fun x => (ρ x : ℝ) • U₀ x
  have hW : ContMDiff I I.tangent ∞
      (fun x : M => (⟨x, W x⟩ : TangentBundle I M)) := by
    simpa [W] using hρ.smul_section hU₀
  have hsuppW : Function.support W ⊆ Function.support ρ := by
    intro x hx
    change W x ≠ 0 at hx
    change ρ x ≠ 0
    intro hρ0
    exact hx (by simp [W, hρ0])
  have hWc : IsCompact (tsupport W) := by
    have hts : tsupport W ⊆ tsupport ρ := closure_mono hsuppW
    exact hρc.of_isClosed_subset (isClosed_tsupport W) hts
  have hdfW (x : M) :
      (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (W x)) = -ρ x := by
    by_cases hx : x ∈ tsupport ρ
    · have hxO : x ∈ O := hρsupp hx
      have hdf₀ := hV₀df x hxO
      have hdfeqx := hdfeq x
      change (NormedSpace.fromTangentSpace (f x))
        ((mfderiv I 𝓘(ℝ, ℝ) f x) ((ρ x : ℝ) • U₀ x)) = -ρ x
      rw [map_smul]
      change (ρ x : ℝ) • (NormedSpace.fromTangentSpace (f x))
        ((mfderiv I 𝓘(ℝ, ℝ) f x) (U₀ x)) = -ρ x
      rw [← hdfeqx, hdf₀]
      have hnegone : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (E := ℝ) (f x)) (-1 : ℝ) = -1 := rfl
      rw [hnegone]
      ring
    · have hρ0 : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [W, hρ0]
  refine ⟨W, hW, hWc, ?_, ?_⟩
  · intro x hx
    have hρx : ρ x = 1 :=
      Filter.EventuallyEq.eq_of_nhds (hρone.filter_mono (nhds_le_nhdsSet hx))
    rw [hdfW x, hρx]
  · intro x
    have hxrange := hρrange (Set.mem_range_self x)
    rw [hdfW x]
    constructor <;> linarith [hxrange.1, hxrange.2]

theorem exists_unitSpeedVectorField_on_compact (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (K : Set M)
    (hcompact : IsCompact K)
    (hregular : ∀ x ∈ K, ¬ IsCriticalPointAt I f x) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => (⟨x, V x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport V) ∧
      (∀ x ∈ K,
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) = -1) ∧
      (∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ∧
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ≤ 0) := by
  classical
  by_cases hKne : K.Nonempty
  · have hE : ¬ Subsingleton E := by
      obtain ⟨x₀, hx₀⟩ := hKne
      intro hE
      let : Subsingleton E := hE
      apply hregular x₀ hx₀
      change (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x₀) = 0
      ext v
      have hv : v = 0 := Subsingleton.elim _ _
      rw [hv]
      exact (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) f x₀).map_zero
    let : Nontrivial E := not_subsingleton_iff_nontrivial.mp hE
    exact exists_unitSpeedVectorField_on_compact_of_nontrivial I f hf K hcompact hregular
  · have hKempty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hKne
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · change ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (Bundle.zeroSection E (TangentSpace I))
      exact contMDiff_zeroSection ℝ (TangentSpace I)
    · have hsupp : (Function.support (0 : (x : M) → TangentSpace I x)) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        exact hx rfl
      rw [show tsupport (0 : (x : M) → TangentSpace I x) = ∅ by simp [tsupport, hsupp]]
      exact isCompact_empty
    · intro x hx
      rw [hKempty] at hx
      exact hx.elim
    · intro x
      simp

theorem exists_unitSpeedVectorField_on_compact_of_interior
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] [T2Space M]
    [SecondCountableTopology M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {K : Set M} (hK : IsCompact K) (hint : ∀ x ∈ K, I.IsInteriorPoint x)
    (hreg : ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M)) ∧
      ∀ x ∈ K, mfderiv I 𝓘(ℝ, ℝ) f x (V x) = (1 : ℝ) := by
  classical
  let U := DifferentialGeometry.Manifold.intrinsicInterior I ∞ (by simp) (M := M)
  let _ : ChartedSpace E U := DifferentialGeometry.Manifold.interiorChartedSpace I ∞ (M := U)
  have _ : IsManifold 𝓘(ℝ, E) ∞ U := DifferentialGeometry.Manifold.interiorIsManifold I ∞
  have : LocallyCompactSpace U := ChartedSpace.locallyCompactSpace E U
  let g : U → ℝ := fun y => f y
  have hval : ContMDiff 𝓘(ℝ, E) I ∞ (Subtype.val : U → M) :=
    DifferentialGeometry.Manifold.contMDiff_intrinsicInterior_val I ∞ (by simp)
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g := hf.comp hval
  have hgold : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := hf.comp contMDiff_subtype_val
  let K' : Set U := Subtype.val ⁻¹' K
  have hKU : K ⊆ Subtype.val '' K' := fun x hx => ⟨⟨x, hint x hx⟩, hx, rfl⟩
  have hK' : IsCompact K' := by
    refine Subtype.isCompact_iff.mpr ?_
    rw [subset_antisymm (image_preimage_subset _ _) hKU]
    exact hK
  have hgreg : ∀ y ∈ K', ¬ IsCriticalPointAt 𝓘(ℝ, E) g y := by
    intro y hy hcrit
    have ho : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g y) =
        (show E →L[ℝ] ℝ from mfderiv I 𝓘(ℝ, ℝ) g y) :=
      DifferentialGeometry.Manifold.mfderiv_interiorAtlas I hgold y
    have hu := DifferentialGeometry.Manifold.mfderiv_openRestriction I hf y y.2
    exact hreg y hy (hu.symm.trans (ho.symm.trans hcrit))
  obtain ⟨V, hV, hVc, hVK, -⟩ :=
    exists_unitSpeedVectorField_on_compact 𝓘(ℝ, E) g hg K' hK' hgreg
  let W : (x : M) → TangentSpace I x := fun x =>
    if hx : x ∈ U then mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) ⟨x, hx⟩ (-V ⟨x, hx⟩) else 0
  refine ⟨W, fun x => ?_, fun x hx => ?_⟩
  · by_cases hxU : x ∈ U
    · have hT : ContMDiff 𝓘(ℝ, E).tangent I.tangent ∞
          (tangentMap 𝓘(ℝ, E) I (Subtype.val : U → M)) :=
        hval.contMDiff_tangentMap (by simp)
      have hneg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y : U => (⟨y, -V y⟩ : TangentBundle 𝓘(ℝ, E) U)) := hV.neg_section
      have hid : ContMDiff I 𝓘(ℝ, E) ∞ (id : U → U) :=
        DifferentialGeometry.Manifold.contMDiff_id_interiorAtlas I ∞ (M := U)
      have hcomp : ContMDiff I I.tangent ∞
          (fun y : U => (⟨(y : M), W y⟩ : TangentBundle I M)) := by
        have h := (hT.comp hneg).comp hid
        convert h using 1
        funext y
        simp only [W, y.2, ↓reduceDIte]
        rfl
      exact (contMDiffAt_subtype_iff (f := fun y => (⟨y, W y⟩ : TangentBundle I M))).mp
        (hcomp ⟨x, hxU⟩)
    · let C : Set M := Subtype.val '' tsupport V
      have hC : IsClosed C := (hVc.image continuous_subtype_val).isClosed
      have hxC : x ∉ C := fun ⟨y, _, hy⟩ => hxU (hy ▸ y.2)
      have hzero : (fun y => (⟨y, W y⟩ : TangentBundle I M)) =ᶠ[𝓝 x]
          zeroSection E (TangentSpace I) := by
        filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
        by_cases hyU : y ∈ U
        · have hV0 : V ⟨y, hyU⟩ = 0 :=
            image_eq_zero_of_notMem_tsupport fun h => hy ⟨⟨y, hyU⟩, h, rfl⟩
          simp only [W, hyU, ↓reduceDIte, hV0, neg_zero, map_zero]
          rfl
        · simp only [W, hyU, ↓reduceDIte]
          rfl
      exact (contMDiff_zeroSection ℝ (TangentSpace I) x).congr_of_eventuallyEq hzero
  · have hxU : x ∈ U := hint x hx
    have hchain : mfderiv I 𝓘(ℝ, ℝ) f x
        (mfderiv 𝓘(ℝ, E) I (Subtype.val : U → M) ⟨x, hxU⟩ (-V ⟨x, hxU⟩)) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g ⟨x, hxU⟩ (-V ⟨x, hxU⟩) := by
      have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := I) (I'' := 𝓘(ℝ, ℝ)) (x := ⟨x, hxU⟩)
        (g := f) (f := (Subtype.val : U → M)) (hf.mdifferentiableAt (by simp))
        (hval.mdifferentiableAt (by simp))
      exact (congrArg (fun L => L (-V ⟨x, hxU⟩)) h).symm
    have h1 := hVK ⟨x, hxU⟩ hx
    change mfderiv I 𝓘(ℝ, ℝ) f x (W x) = (1 : ℝ)
    simp only [W, hxU, ↓reduceDIte]
    rw [hchain, map_neg]
    have h1' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g ⟨x, hxU⟩ (V ⟨x, hxU⟩) = (-1 : ℝ) := h1
    rw [h1']
    exact neg_neg _


theorem exists_unitSpeedVectorField_on_strip (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (a b : ℝ)
    (hcompact : IsCompact (f ⁻¹' Set.Icc a b))
    (hregular : ∀ x ∈ f ⁻¹' Set.Icc a b, ¬ IsCriticalPointAt I f x) :
    ∃ V : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => (⟨x, V x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport V) ∧
      (∀ x ∈ f ⁻¹' Set.Icc a b,
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) = -1) ∧
      (∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ∧
        (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ≤ 0) := by
  exact exists_unitSpeedVectorField_on_compact I f hf (f ⁻¹' Set.Icc a b) hcompact hregular

end

end DifferentialGeometry.Topology.Morse
