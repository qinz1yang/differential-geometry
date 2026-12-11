module

public import Mathlib.Tactic.NormNum
public import DifferentialGeometry.Analysis.Integration.Measure.Parametric.Evaluation
public import DifferentialGeometry.Geometry.Metric.Pullback.Cross
public import DifferentialGeometry.Topology.Manifold.ChartPartialDiffeomorph
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.BourbakiWitt
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Neighborhoods

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.Measure

open _root_.Manifold Module Set MeasureTheory DifferentialGeometry.Analysis.Multilinear.Coordinates
open scoped _root_.Manifold ContDiff ENNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance instMeasurableSpacePullbackCross : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpacePullbackCross2 : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩

def chartModelEquiv (h : Module.finrank ℝ E = Module.finrank ℝ F) : E ≃L[ℝ] F :=
  ((chartModelBasis E).equiv (chartModelBasis F) (finCongr h)).toContinuousLinearEquiv

theorem chartModelEquiv_measurePreserving (h : Module.finrank ℝ E = Module.finrank ℝ F) :
    MeasurePreserving (chartModelEquiv h) (Chart.modelHaar (E := E)) (Chart.modelHaar (E := F)) := by
  refine ⟨(chartModelEquiv h).continuous.measurable, ?_⟩
  rw [Chart.modelHaar, Basis.map_addHaar]
  change ((chartModelBasis E).map
    ((chartModelBasis E).equiv (chartModelBasis F) (finCongr h))).addHaar = _
  rw [Basis.map_equiv, Basis.addHaar_reindex]
  rfl

private def linearEquivPartialOne (e : E ≃L[ℝ] F) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F 1 where
  toPartialEquiv := e.toHomeomorph.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := e.contDiff.contMDiff.contMDiffOn
  contMDiffOn_invFun := e.symm.contDiff.contMDiff.contMDiffOn

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

private def diffeomorphPartialOne (Φ : M ≃ₘ⟮I, J⟯ N) : PartialDiffeomorph I J M N 1 where
  toPartialEquiv := Φ.toHomeomorph.toPartialEquiv
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun x _ := (Φ.contMDiff x).of_le (by norm_num)
  contMDiffOn_invFun x _ := (Φ.symm.contMDiff x).of_le (by norm_num)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance instMeasurableSpacePullbackCross3 : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private theorem paramDensity_partialIsometry
    (g : SmoothRiemannianMetric I M) (g' : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N 1)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w, g.inner x v w =
      g'.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1)
    (h : Module.finrank ℝ E = Module.finrank ℝ F)
    {w : E} (hw : w ∈ Ψ.source) (hΦw : Ψ w ∈ Φ.source) :
    Parametric.paramDensity g Ψ w =
      Parametric.paramDensity g' (((linearEquivPartialOne (chartModelEquiv h).symm).trans Ψ).trans Φ)
        (chartModelEquiv h w) := by
  let e := chartModelEquiv h
  have hΨ := (Ψ.contMDiffOn_toFun.mdifferentiableOn one_ne_zero w hw).mdifferentiableAt
    (Ψ.open_source.mem_nhds hw)
  have hΦ := (Φ.contMDiffOn_toFun.mdifferentiableOn one_ne_zero (Ψ w) hΦw).mdifferentiableAt
    (Φ.open_source.mem_nhds hΦw)
  have he : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ, E) e.symm :=
    (e.symm.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp)
  have hcomp : mfderiv 𝓘(ℝ, F) J (((linearEquivPartialOne e.symm).trans Ψ).trans Φ) (e w) =
      (mfderiv I J Φ (Ψ w)).comp ((mfderiv 𝓘(ℝ, E) I Ψ w).comp
        (e.symm : F →L[ℝ] E)) := by
    change mfderiv 𝓘(ℝ, F) J (Φ ∘ Ψ ∘ e.symm) (e w) = _
    have hw' : e.symm (e w) = w := e.symm_apply_apply w
    have hΨ' : MDifferentiableAt 𝓘(ℝ, E) I Ψ (e.symm (e w)) := by
      simpa only [hw'] using hΨ
    rw [mfderiv_comp (e w) (by simpa only [Function.comp_apply, hw'] using hΦ)
      (hΨ'.comp (e w) (he (e w)))]
    rw [mfderiv_comp (e w) (by simpa only [hw'] using hΨ) (he (e w))]
    simp only [Function.comp_apply, mfderiv_eq_fderiv, e.symm.fderiv]
    rw [hw']
    rfl
  have hgram : Parametric.paramGramMatrix g Ψ w =
      Matrix.reindex (finCongr h).symm (finCongr h).symm
        (Parametric.paramGramMatrix g' (((linearEquivPartialOne e.symm).trans Ψ).trans Φ) (e w)) := by
    ext i j
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Parametric.paramGramMatrix_apply]
    rw [hmetric _ hΦw]
    have hei : e.symm (chartModelBasis F (finCongr h i)) = chartModelBasis E i := by
      rw [← (chartModelBasis E).equiv_apply i (chartModelBasis F) (finCongr h)]
      exact e.symm_apply_apply _
    have hej : e.symm (chartModelBasis F (finCongr h j)) = chartModelBasis E j := by
      rw [← (chartModelBasis E).equiv_apply j (chartModelBasis F) (finCongr h)]
      exact e.symm_apply_apply _
    change g'.inner (Φ (Ψ w)) _ _ = g'.inner (Φ (Ψ (e.symm (e w))))
      (mfderiv 𝓘(ℝ, F) J (((linearEquivPartialOne e.symm).trans Ψ).trans Φ) (e w)
        (chartModelBasis F (finCongr h i)))
      (mfderiv 𝓘(ℝ, F) J (((linearEquivPartialOne e.symm).trans Ψ).trans Φ) (e w)
        (chartModelBasis F (finCongr h j)))
    rw [hcomp]
    change g'.inner (Φ (Ψ w)) _ _ = g'.inner (Φ (Ψ (e.symm (e w))))
      ((mfderiv I J Φ (Ψ w)) ((mfderiv 𝓘(ℝ, E) I Ψ w)
        (e.symm (chartModelBasis F (finCongr h i)))))
      ((mfderiv I J Φ (Ψ w)) ((mfderiv 𝓘(ℝ, E) I Ψ w)
        (e.symm (chartModelBasis F (finCongr h j)))))
    rw [hei, hej, e.symm_apply_apply]
  rw [Parametric.paramDensity_apply, Parametric.paramDensity_apply, hgram, Matrix.det_reindex_self]

private theorem volume_partialIsometry_image_of_subset_chart
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I M) (g' : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N 1)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w, g.inner x v w =
      g'.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    (α : M) {A : Set M} (hA : MeasurableSet A)
    (hAc : A ⊆ (chartAt H α).source) (hAs : A ⊆ Φ.source) :
    Riemannian.riemannianVolumeMeasure (I := I) (M := M) g A =
      Riemannian.riemannianVolumeMeasure (I := J) (M := N) g' (Φ '' A) := by
  rcases Set.eq_empty_or_nonempty A with rfl | ⟨x, hx⟩
  · simp only [measure_empty, image_empty]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F :=
    ((PartialDiffeomorph.isLocalDiffeomorphAt I J 1 Φ (hAs hx)).mfderivToContinuousLinearEquiv
      one_ne_zero).toLinearEquiv.finrank_eq
  let e := chartModelEquiv hdim
  let Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M 1 := (extChartAtPartialDiffeomorph I 1 α).symm
  let Θ : PartialDiffeomorph 𝓘(ℝ, F) J F N 1 := ((linearEquivPartialOne e.symm).trans Ψ).trans Φ
  let B : Set E := Ψ.symm '' A
  have hAt : A ⊆ Ψ.target := by
    change A ⊆ (extChartAt I α).source
    simpa only [extChartAt_source] using hAc
  have hB : MeasurableSet B := Parametric.measurableSet_symm_image_param Ψ hA hAt
  have hBs : B ⊆ Ψ.source := by
    rintro w ⟨x, hx, rfl⟩
    exact Ψ.toPartialEquiv.map_target (hAt hx)
  have hBΦ (w : E) (hw : w ∈ B) : Ψ w ∈ Φ.source := by
    obtain ⟨x, hx, rfl⟩ := hw
    change Ψ (Ψ.toPartialEquiv.symm x) ∈ Φ.source
    rw [Ψ.toPartialEquiv.right_inv (hAt hx)]
    exact hAs hx
  have heB : MeasurableSet (e '' B) := e.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hB
  have heBs : e '' B ⊆ Θ.source := by
    rintro _ ⟨w, hw, rfl⟩
    change (e w ∈ Set.univ ∧ e.symm (e w) ∈ Ψ.source) ∧ Ψ (e.symm (e w)) ∈ Φ.source
    simpa only [e.symm_apply_apply] using And.intro (And.intro (Set.mem_univ (e w)) (hBs hw)) (hBΦ w hw)
  have hΨB : Ψ '' B = A := PartialEquiv.image_symm_image_of_subset_target Ψ.toPartialEquiv hAt
  have hΘB : Θ '' (e '' B) = Φ '' A := by
    rw [← hΨB]
    ext y
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨Ψ w, ⟨w, hw, rfl⟩, ?_⟩
      change Φ (Ψ w) = Φ (Ψ (e.symm (e w)))
      rw [e.symm_apply_apply]
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨e w, ⟨w, hw, rfl⟩, ?_⟩
      change Φ (Ψ (e.symm (e w))) = Φ (Ψ w)
      rw [e.symm_apply_apply]
  have hp := Parametric.riemannianVolumeMeasure_image_param_eq g Ψ hB hBs
  have ht := Parametric.riemannianVolumeMeasure_image_param_eq g' Θ heB heBs
  rw [hΨB] at hp
  rw [hΘB] at ht
  refine hp.trans (Eq.trans ?_ ht.symm)
  calc
    _ = ∫⁻ w in B, ENNReal.ofReal (Parametric.paramDensity g' Θ (e w)) ∂(Chart.modelHaar (E := E)) := by
      apply setLIntegral_congr_fun hB
      intro w hw
      exact congrArg ENNReal.ofReal (paramDensity_partialIsometry g g' Φ hmetric Ψ hdim (hBs hw) (hBΦ w hw))
    _ = _ := (chartModelEquiv_measurePreserving hdim).setLIntegral_comp_emb
      e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun z => ENNReal.ofReal (Parametric.paramDensity g' Θ z)) B

theorem riemannianVolumeMeasure_partialIsometry
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I M) (g' : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N 1)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w, g.inner x v w =
      g'.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w)) :
    (Riemannian.riemannianVolumeMeasure (I := I) (M := M) g).restrict Φ.source =
      Measure.map Φ.symm ((Riemannian.riemannianVolumeMeasure (I := J) (M := N) g').restrict Φ.target) := by
  classical
  have hm : AEMeasurable Φ.symm ((Riemannian.riemannianVolumeMeasure (I := J) (M := N) g').restrict Φ.target) :=
    Φ.contMDiffOn_invFun.continuousOn.aemeasurable Φ.open_target.measurableSet
  obtain ⟨S, hSc, hS⟩ :
      ∃ S : Set M, S.Countable ∧ ⋃ (x : M) (_ : x ∈ S), (chartAt H x).source = Set.univ :=
    countable_cover_nhds_of_sigmaCompact (fun x : M => chart_source_mem_nhds H x)
  apply Measure.ext_of_biUnion_eq_univ hSc hS
  intro α _
  ext A hA
  have hAc := hA.inter (chartAt H α).open_source.measurableSet
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA, Measure.restrict_apply hAc,
    Measure.map_apply_of_aemeasurable hm hAc, Measure.restrict_apply' Φ.open_target.measurableSet]
  have hvol := volume_partialIsometry_image_of_subset_chart g g' Φ hmetric α
    (hAc.inter Φ.open_source.measurableSet) (Set.inter_subset_left.trans Set.inter_subset_right)
    Set.inter_subset_right
  refine hvol.trans ?_
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
    refine ⟨?_, Φ.toPartialEquiv.map_source hxs⟩
    change Φ.toPartialEquiv.symm (Φ x) ∈ A ∩ (chartAt H α).source
    rw [Φ.toPartialEquiv.left_inv hxs]
    exact hx
  · rintro ⟨hy, hyt⟩
    exact ⟨Φ.symm y, ⟨hy, Φ.toPartialEquiv.map_target hyt⟩, Φ.toPartialEquiv.right_inv hyt⟩

theorem riemannianVolumeMeasure_image_of_partialIsometry
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (Φ : PartialDiffeomorph I J M N 1)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w, g.inner x v w =
      h.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {A : Set M} (hA : MeasurableSet A) (hAs : A ⊆ Φ.source) :
    Riemannian.riemannianVolumeMeasure I M g A = Riemannian.riemannianVolumeMeasure J N h (Φ '' A) := by
  have hvolume := riemannianVolumeMeasure_partialIsometry g h Φ hmetric
  have hsymm : AEMeasurable Φ.symm
      ((Riemannian.riemannianVolumeMeasure J N h).restrict Φ.target) :=
    Φ.contMDiffOn_invFun.continuousOn.aemeasurable Φ.open_target.measurableSet
  have hset : (Φ.symm ⁻¹' A) ∩ Φ.target = Φ '' A := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      exact ⟨Φ.symm y, hy, Φ.toPartialEquiv.right_inv hyt⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, Φ.toPartialEquiv.map_source (hAs hx)⟩
      change Φ.toPartialEquiv.invFun (Φ.toPartialEquiv.toFun x) ∈ A
      have hleft : Φ.toPartialEquiv.invFun (Φ.toPartialEquiv.toFun x) = x :=
        Φ.toPartialEquiv.left_inv (hAs hx)
      exact hleft.symm ▸ hx
  calc
    _ = ((Riemannian.riemannianVolumeMeasure I M g).restrict Φ.source) A := by
      rw [Measure.restrict_apply hA, inter_eq_self_of_subset_left hAs]
    _ = (Measure.map Φ.symm ((Riemannian.riemannianVolumeMeasure J N h).restrict Φ.target)) A := by
      rw [hvolume]
    _ = ((Riemannian.riemannianVolumeMeasure J N h).restrict Φ.target) (Φ.symm ⁻¹' A) :=
      Measure.map_apply_of_aemeasurable hsymm hA
    _ = _ := by rw [Measure.restrict_apply' Φ.open_target.measurableSet, hset]

theorem riemannianVolumeMeasure_pullback_cross
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) :
    Riemannian.riemannianVolumeMeasure (I := I) (M := M) (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) =
      Measure.map (Φ.symm : N → M) (Riemannian.riemannianVolumeMeasure (I := J) (M := N) g) := by
  have h := riemannianVolumeMeasure_partialIsometry
    (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross g Φ) g (diffeomorphPartialOne Φ)
    (by intro x _ v w; exact DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner g Φ x v w)
  simpa [diffeomorphPartialOne] using h

private def levelOne {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y]
    (Φ : PartialDiffeomorph I J X Y ∞) : PartialDiffeomorph I J X Y 1 where
  toPartialEquiv := Φ.toPartialEquiv
  open_source := Φ.open_source
  open_target := Φ.open_target
  contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by norm_num)
  contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by norm_num)

theorem riemannianVolumeMeasure_image_eq_of_isometricOn
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace H N'] [IsManifold I ∞ N'] [T2Space N']
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace G M'] [IsManifold J ∞ M'] [T2Space M']
    [J.Boundaryless] [SigmaCompactSpace N'] [SigmaCompactSpace M']
    (h : SmoothRiemannianMetric I N') (g : SmoothRiemannianMetric J M')
    (Φ : PartialDiffeomorph I J N' M' ∞)
    (hmetric : ∀ x ∈ Φ.source, ∀ v w : TangentSpace I x,
      h.inner x v w = g.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {A : Set N'} (hA : IsOpen A) (hAs : A ⊆ Φ.source) :
    Integration.Measure.Riemannian.riemannianVolumeMeasure I N' h A =
      Integration.Measure.Riemannian.riemannianVolumeMeasure J M' g (Φ '' A) := by
  have hmd : Φ.toOpenPartialHomeomorph.MDifferentiable I J :=
    ⟨Φ.contMDiffOn_toFun.mdifferentiableOn (by simp),
      Φ.contMDiffOn_invFun.mdifferentiableOn (by simp)⟩
  have hsymm : ∀ y ∈ (levelOne Φ.symm).source, ∀ v w : TangentSpace J y,
      g.inner y v w = h.inner (levelOne Φ.symm y)
        (mfderiv J I (levelOne Φ.symm) y v) (mfderiv J I (levelOne Φ.symm) y w) := by
    intro y hy v w
    change y ∈ Φ.target at hy
    have hx : Φ.symm y ∈ Φ.source := Φ.map_target' hy
    have hd := hmd.comp_symm_deriv hy
    have hv : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y v) = v :=
      congrArg (fun L => L v) hd
    have hw : mfderiv I J Φ (Φ.symm y) (mfderiv J I Φ.symm y w) = w :=
      congrArg (fun L => L w) hd
    change g.inner y v w = h.inner (Φ.symm y)
      (mfderiv J I Φ.symm y v) (mfderiv J I Φ.symm y w)
    have hxy : Φ.toPartialEquiv (Φ.symm.toPartialEquiv y) = y := Φ.right_inv' hy
    rw [hmetric _ hx, hv, hw, hxy]
  have himage : IsOpen (Φ '' A) := Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hA hAs
  have hvol := Integration.Measure.riemannianVolumeMeasure_image_of_partialIsometry g h
    (levelOne Φ.symm) hsymm himage.measurableSet
    (by rintro _ ⟨x, hx, rfl⟩; exact Φ.map_source' (hAs hx))
  have hback : (levelOne Φ.symm) '' (Φ '' A) = A := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have hzz : Φ.symm (Φ z) = z := Φ.left_inv' (hAs hz)
      change Φ.symm (Φ z) ∈ A
      rwa [hzz]
    · intro hx
      exact ⟨Φ x, ⟨x, hx, rfl⟩, Φ.left_inv' (hAs hx)⟩
  rw [hvol, hback]

end

end DifferentialGeometry.Analysis.Integration.Measure
