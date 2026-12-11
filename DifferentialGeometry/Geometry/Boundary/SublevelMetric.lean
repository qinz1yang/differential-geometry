module

public import DifferentialGeometry.Geometry.Metric.Comparison.RadialProperSublevel
public import DifferentialGeometry.Geometry.Metric.ModelChange
public import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
public import DifferentialGeometry.Geometry.Operator.Scalar.Defs
public import DifferentialGeometry.Topology.Morse.LevelSetInclusion
public import DifferentialGeometry.Topology.Morse.SublevelBoundaryDiffeomorph
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Boundary.Metric
open scoped _root_.Manifold ContDiff

noncomputable section

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M]

def sublevelMetric (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace (m + 1)) (DifferentialGeometry.Topology.Morse.SublevelSpace f a) := by
  letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  exact g.pullback (fun y => y.1) (DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg)
    (fun x => (DifferentialGeometry.Topology.Morse.mfderiv_manifoldSublevelEuclideanInclusion_bijective I f a hf hreg x).injective)

@[simp]
theorem sublevelMetric_inner (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) (⊤ : ℕ∞) f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    ∀ x v w, (sublevelMetric I g f a hf hreg).inner x v w =
      g.inner x.1
        (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I (fun y => y.1) x v)
        (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I (fun y => y.1) x w) :=
  fun _ _ _ => rfl

end

end DifferentialGeometry.Geometry.Boundary

namespace DifferentialGeometry.Geometry.Boundary

open DifferentialGeometry.Geometry.Boundary.Metric
open scoped _root_.Manifold ContDiff

noncomputable section

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M]

def levelSetMetric (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
    SmoothRiemannianMetric 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) (DifferentialGeometry.Topology.Morse.LevelSetSpace f a) := by
  letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
  letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
  exact g.pullback (fun y => y.1) (DifferentialGeometry.Topology.Morse.contMDiff_levelSetInclusion I f a hf hreg)
    (DifferentialGeometry.Topology.Morse.mfderiv_manifoldLevelSetInclusion_injective I f a hf hreg)

@[simp]
theorem levelSetMetric_inner (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
    ∀ x v w, (levelSetMetric I g f a hf hreg).inner x v w =
      g.inner x.1 (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) I (fun y => y.1) x v)
        (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) I (fun y => y.1) x w) := fun _ _ _ => rfl

theorem inducedMetric_sublevelMetric_inner (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
    ∀ x v w, (inducedMetric (sublevelMetric I g f a hf hreg)).inner x v w =
      (levelSetMetric I g f a hf hreg).inner (DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg x)
        (mfderiv (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModel (modelWithCornersEuclideanHalfSpace (m + 1)))
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) (DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg) x v)
        (mfderiv (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModel (modelWithCornersEuclideanHalfSpace (m + 1)))
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) (DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg) x w) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
  intro x v w
  let Φ := DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg
  have hb := (boundaryInclusion_contMDiff (I := modelWithCornersEuclideanHalfSpace (m + 1))
    (M := DifferentialGeometry.Topology.Morse.SublevelSpace f a) x).mdifferentiableAt (by simp)
  have hi := (DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg x.1).mdifferentiableAt (by simp)
  have hl := (DifferentialGeometry.Topology.Morse.contMDiff_levelSetInclusion I f a hf hreg).contMDiffAt
    (x := Φ x) |>.mdifferentiableAt (by simp)
  have hΦ := (Φ.contMDiff x).mdifferentiableAt (by simp)
  have heq : (mfderiv (modelWithCornersEuclideanHalfSpace (m + 1)) I
      (fun y : DifferentialGeometry.Topology.Morse.SublevelSpace f a => y.1) x.1).comp (boundaryInclusionMfderiv x) =
      (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) I (fun y : DifferentialGeometry.Topology.Morse.LevelSetSpace f a => y.1) (Φ x)).comp
        (mfderiv (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModel (modelWithCornersEuclideanHalfSpace (m + 1)))
          𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) Φ x) := by
    have hleft := mfderiv_comp x hi hb
    have hright := mfderiv_comp x hl hΦ
    change mfderiv
      (DifferentialGeometry.Geometry.Boundary.Model.HasSmoothBoundary.boundaryModel (modelWithCornersEuclideanHalfSpace (m + 1))) I
      (fun y : DifferentialGeometry.Geometry.Boundary.Manifold.BoundaryManifold (modelWithCornersEuclideanHalfSpace (m + 1))
        (DifferentialGeometry.Topology.Morse.SublevelSpace f a) => y.1.1) x = _ at hleft hright
    exact hleft.symm.trans hright
  rw [inducedMetric_inner_apply, sublevelMetric_inner, levelSetMetric_inner]
  have hev := congrArg (fun L => L v) heq
  have hew := congrArg (fun L => L w) heq
  exact congrArg₂ (fun v w => g.inner x.1.1 v w) hev hew

theorem inducedMetric_sublevelMetric_eq_pullback (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
    inducedMetric (sublevelMetric I g f a hf hreg) =
      (levelSetMetric I g f a hf hreg).pullback
        (DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg)
        (DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg).contMDiff
        (fun x =>
          Diffeomorph.mfderivToContinuousLinearEquiv_coe (x := x)
            (DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg) (by simp) ▸
          ((DifferentialGeometry.Topology.Morse.manifoldSublevelBoundaryDiffeomorph I f a hf hreg).mfderivToContinuousLinearEquiv
            (by simp) x).injective) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold I f a hf hreg
  apply SmoothRiemannianMetric.ext_inner
  exact inducedMetric_sublevelMetric_inner I g f a hf hreg

end

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem levelSetMetric_transContinuousLinearEquiv_inner
    (g : SmoothRiemannianMetric I M) {m : ℕ} (e : E ≃L[ℝ] DifferentialGeometry.Topology.Morse.MorseModel (m + 1))
    (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    let J := I.transContinuousLinearEquiv e
    let hfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ f :=
      (e.contMDiff_transContinuousLinearEquiv_left).mpr hf
    let hregJ : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J f x := fun x hx hc =>
      hreg x hx ((DifferentialGeometry.Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e f x).mp hc)
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace J f a hfJ hregJ
    letI := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold J f a hfJ hregJ
    ∀ (x : DifferentialGeometry.Topology.Morse.LevelSetSpace f a) (v w : TangentSpace 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) x),
      (levelSetMetric J (g.transContinuousLinearEquiv e) f a hfJ hregJ).inner x v w =
        g.inner x.1 (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) I (Subtype.val : DifferentialGeometry.Topology.Morse.LevelSetSpace f a → M) x v)
          (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) I (Subtype.val : DifferentialGeometry.Topology.Morse.LevelSetSpace f a → M) x w) := by
  let J := I.transContinuousLinearEquiv e
  let hfJ : ContMDiff J 𝓘(ℝ, ℝ) ∞ f :=
    (e.contMDiff_transContinuousLinearEquiv_left).mpr hf
  let hregJ : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt J f x := fun x hx hc =>
    hreg x hx ((DifferentialGeometry.Topology.Morse.isCriticalPointAt_transContinuousLinearEquiv_iff I e f x).mp hc)
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetChartedSpace J f a hfJ hregJ
  let := DifferentialGeometry.Topology.Morse.manifoldLevelSetIsManifold J f a hfJ hregJ
  change ∀ (x : DifferentialGeometry.Topology.Morse.LevelSetSpace f a) (v w : TangentSpace 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) x),
    (levelSetMetric J (g.transContinuousLinearEquiv e) f a hfJ hregJ).inner x v w =
      g.inner x.1 (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) I (Subtype.val : DifferentialGeometry.Topology.Morse.LevelSetSpace f a → M) x v)
        (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) I (Subtype.val : DifferentialGeometry.Topology.Morse.LevelSetSpace f a → M) x w)
  intro x v w
  have hid : MDifferentiableAt J I id x.1 :=
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm.contMDiff.mdifferentiableAt
      (by simp)
  have hi := (DifferentialGeometry.Topology.Morse.contMDiff_levelSetInclusion J f a hfJ hregJ).mdifferentiableAt (x := x) (by simp)
  have hD (z : TangentSpace 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) x) :
      mfderiv J I id x.1 (mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) J (Subtype.val : DifferentialGeometry.Topology.Morse.LevelSetSpace f a → M) x z) =
        mfderiv 𝓘(ℝ, DifferentialGeometry.Topology.Morse.MorseModel m) I (Subtype.val : DifferentialGeometry.Topology.Morse.LevelSetSpace f a → M) x z :=
    (mfderiv_comp_apply x hid hi z).symm
  rw [DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv] at hD
  rw [levelSetMetric_inner, SmoothRiemannianMetric.transContinuousLinearEquiv_inner]
  exact congrArg₂ (fun v w => g.inner x.1 v w) (hD v) (hD w)

end

end DifferentialGeometry.Geometry.Boundary

namespace DifferentialGeometry.Geometry.Boundary

section RadialSublevel

open Set
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff NNReal

noncomputable section

theorem radial_sublevel_defining_functions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M)
    {p : M} {η : M → ℝ} {ε : ℝ≥0} {e : ℝ}
    (hε1 : (ε : ℝ) < 1) (he : e < 1 / 40) (hclose : ∀ x, |η x - dist p x| < e)
    (hlip : LipschitzWith ε (fun x => η x - dist p x))
    {W : Set M} (hW : IsOpen W) (hCW : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 → x ∈ W)
    (hηW : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ η W)
    (hgrad : ∀ x, 1 / 10 ≤ dist p x → dist p x ≤ 10 →
      (1 - (ε : ℝ)) ^ 2 ≤
        g.inner x (gradientFun (I := I) g η x) (gradientFun (I := I) g η x))
    {ρ : ℝ} (hρ : ρ ∈ Ioo (1 / 8 : ℝ) 3) :
    IsClosed {x | η x ≤ ρ} ∧ {x | η x ≤ 1 / 8} ⊆ interior {x | η x ≤ ρ} ∧
      {x | η x ≤ ρ} ⊆ {x | η x < 3} ∧
      ∀ q ∈ frontier {x | η x ≤ ρ}, ∃ U : Set M, IsOpen U ∧ q ∈ U ∧ ∃ f : M → ℝ,
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U ∧ {x | η x ≤ ρ} ∩ U = {x | f x ≤ 0} ∩ U ∧
          mvfderiv (I := I) f q
            ((g.inner q (gradientFun (I := I) g η q) (gradientFun (I := I) g η q))⁻¹ •
              gradientFun (I := I) g η q) = 1 := by
  have hη : Continuous η :=
    (hlip.continuous.add (continuous_const.dist continuous_id)).congr
      (fun x => sub_add_cancel (η x) (dist p x))
  have hcl : IsClosed {x | η x ≤ ρ} := isClosed_le hη continuous_const
  have hopen : IsOpen {x | η x < ρ} := isOpen_lt hη continuous_const
  refine ⟨hcl, fun x hx => interior_maximal (fun y hy => show η y ≤ ρ from le_of_lt hy) hopen
    (lt_of_le_of_lt hx hρ.1), fun x hx => lt_of_le_of_lt hx hρ.2, ?_⟩
  intro q hq
  have hqle : η q ≤ ρ := hcl.frontier_subset hq
  have hqge : ρ ≤ η q := by
    by_contra h
    exact hq.2 (interior_maximal (fun y hy => show η y ≤ ρ from le_of_lt hy) hopen (lt_of_not_ge h))
  have hqρ : η q = ρ := le_antisymm hqle hqge
  have hqK : q ∈ η ⁻¹' Icc (1 / 8 : ℝ) 3 := by
    change η q ∈ Icc (1 / 8 : ℝ) 3
    rw [hqρ]
    exact ⟨hρ.1.le, hρ.2.le⟩
  have hann := radialBand_subset_annulus hclose he hqK
  have hqW : q ∈ W := hCW q hann.1.le hann.2.le
  refine ⟨W, hW, hqW, fun x => η x - ρ, hηW.sub contMDiffOn_const, ?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, sub_nonpos]
  · have hηd : MDifferentiableAt I 𝓘(ℝ, ℝ) η q :=
      (hηW.contMDiffAt (hW.mem_nhds hqW)).mdifferentiableAt (by simp)
    have hm : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
    have hpos : 0 < g.inner q (gradientFun (I := I) g η q) (gradientFun (I := I) g η q) :=
      lt_of_lt_of_le (sq_pos_of_pos hm) (hgrad q hann.1.le hann.2.le)
    rw [mvfderiv_fun_sub hηd mdifferentiableAt_const, mvfderiv_const, sub_zero, map_smul,
      ← inner_gradientFun (I := I) g η q, smul_eq_mul, inv_mul_cancel₀ hpos.ne']

end

end RadialSublevel

end DifferentialGeometry.Geometry.Boundary
