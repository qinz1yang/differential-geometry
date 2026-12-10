module

public import DifferentialGeometry.Analysis.Integration.Measure.NullImage
public import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype
public import DifferentialGeometry.Geometry.Boundary.SublevelMetric
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.MeasureTheory.Measure.AEMeasurable
import all Mathlib.MeasureTheory.Measure.CompleteLattice
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.Measure

open _root_.Manifold Set MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff ENNReal

noncomputable section

private local instance (m : ℕ) : MeasurableSpace (DifferentialGeometry.Topology.Morse.MorseModel m) := borel (DifferentialGeometry.Topology.Morse.MorseModel m)
private local instance (m : ℕ) : BorelSpace (DifferentialGeometry.Topology.Morse.MorseModel m) := ⟨rfl⟩

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (DifferentialGeometry.Topology.Morse.MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M]

private def strictSublevelOpen (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    TopologicalSpace.Opens M := ⟨{x | f x < a}, isOpen_lt hf.continuous continuous_const⟩

private def strictSublevelInclusion (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : strictSublevelOpen I f a hf → DifferentialGeometry.Topology.Morse.SublevelSpace f a :=
  fun x => ⟨x.1, le_of_lt (show f x.1 < a from x.2)⟩

omit [I.Boundaryless] [IsManifold I ∞ M] in
private theorem strictSublevelInclusion_isOpenEmbedding (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    _root_.Topology.IsOpenEmbedding (strictSublevelInclusion I f a hf) := by
  change _root_.Topology.IsOpenEmbedding
    (Set.inclusion (show (strictSublevelOpen I f a hf : Set M) ⊆ DifferentialGeometry.Topology.Morse.sublevel f a from
      fun x hx => le_of_lt (show f x < a from hx)))
  apply _root_.Topology.IsOpenEmbedding.inclusion
  exact (isOpen_lt hf.continuous continuous_const).preimage continuous_subtype_val

private theorem contMDiff_strictSublevelInclusion (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    ContMDiff I (modelWithCornersEuclideanHalfSpace (m + 1)) ∞
      (strictSublevelInclusion I f a hf) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  have hs := DifferentialGeometry.Topology.Morse.contMDiff_sublevelCorestrict I f a hf hreg
    (Subtype.val : strictSublevelOpen I f a hf → M) contMDiff_subtype_val
    (fun x => le_of_lt x.2)
  exact (DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanDiffeomorph I f a hf hreg).contMDiff.comp hs

private def strictSublevelPartialDiffeomorph (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    (hU : Nonempty (strictSublevelOpen I f a hf)) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    PartialDiffeomorph I (modelWithCornersEuclideanHalfSpace (m + 1))
      (strictSublevelOpen I f a hf) (DifferentialGeometry.Topology.Morse.SublevelSpace f a) 1 := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := hU
  let e := (strictSublevelInclusion_isOpenEmbedding I f a hf).toOpenPartialHomeomorph
    (strictSublevelInclusion I f a hf)
  refine
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := ?_
      contMDiffOn_invFun := ?_ }
  · exact ((contMDiff_strictSublevelInclusion I f a hf hreg).of_le (by norm_num)).contMDiffOn
  · intro x hx
    have hs : ContMDiffAt (modelWithCornersEuclideanHalfSpace (m + 1)) I ∞ e.symm x := by
      apply (ContMDiffAt.subtypeVal_comp_iff (strictSublevelOpen I f a hf) _ x).mp
      apply (DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg x).congr_of_eventuallyEq
      filter_upwards [e.open_target.mem_nhds hx] with y hy
      exact congrArg Subtype.val (e.right_inv hy)
    exact hs.contMDiffWithinAt.of_le (by norm_num)

attribute [local instance] borel
private local instance : BorelSpace M := ⟨rfl⟩
local instance instMeasurableSpaceSublevelVolume (f : M → ℝ) (a : ℝ) : MeasurableSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
  borel (DifferentialGeometry.Topology.Morse.SublevelSpace f a)
private local instance (f : M → ℝ) (a : ℝ) : BorelSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

theorem riemannianVolumeMeasure_levelSet_eq_zero [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    riemannianVolumeMeasure (I := I) (M := M) g {x | f x = a} = 0 := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelIsManifold I f a hf hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  have hfront : Chart.modelHaar (E := DifferentialGeometry.Topology.Morse.MorseModel (m + 1))
      (frontier (range (DifferentialGeometry.Topology.Morse.morseModelWithCornersHalfSpace m))) = 0 := by
    rw [DifferentialGeometry.Topology.Morse.frontier_morseHalfSpace_range]
    let L : DifferentialGeometry.Topology.Morse.MorseModel (m + 1) →ₗ[ℝ] ℝ := LinearMap.proj (Fin.last m)
    change Chart.modelHaar (E := DifferentialGeometry.Topology.Morse.MorseModel (m + 1))
      (LinearMap.ker L : Set (DifferentialGeometry.Topology.Morse.MorseModel (m + 1))) = 0
    apply Measure.addHaar_submodule
    intro htop
    have h : (fun _ : Fin (m + 1) => (1 : ℝ)) ∈ LinearMap.ker L := by
      rw [htop]
      trivial
    exact one_ne_zero h
  have hvol := riemannianVolumeMeasure_image_boundary_eq_zero_of_modelHaar_frontier_eq_zero g
    ((DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelInclusion I f a hf hreg).mdifferentiable (by simp))
    hfront
  have he : (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M) ''
      (DifferentialGeometry.Topology.Morse.morseModelWithCornersHalfSpace m).boundary (DifferentialGeometry.Topology.Morse.SublevelSpace f a) = {x | f x = a} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (DifferentialGeometry.Topology.Morse.manifoldSublevel_isBoundaryPoint_iff I f a hf hreg y).mp hy
    · intro hx
      exact ⟨⟨x, le_of_eq hx⟩, (DifferentialGeometry.Topology.Morse.manifoldSublevel_isBoundaryPoint_iff I f a hf hreg _).mpr hx, rfl⟩
  rwa [he] at hvol

theorem map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    Measure.map (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M)
      (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace (m + 1))
        (M := DifferentialGeometry.Topology.Morse.SublevelSpace f a) (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg)) =
      (riemannianVolumeMeasure (I := I) (M := M) g).restrict {x | f x < a} := by
  classical
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  let U := strictSublevelOpen I f a hf
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen I U.isOpen)
  let J := modelWithCornersEuclideanHalfSpace (m + 1)
  let gs := DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg
  let μ := riemannianVolumeMeasure (I := J) (M := DifferentialGeometry.Topology.Morse.SublevelSpace f a) gs
  have hb : μ (J.boundary (DifferentialGeometry.Topology.Morse.SublevelSpace f a)) = 0 :=
    riemannianVolumeMeasure_boundary_eq_zero gs
  have hae : ∀ᵐ x ∂μ, f x.1 < a := by
    rw [ae_iff]
    have he : {x : DifferentialGeometry.Topology.Morse.SublevelSpace f a | ¬ f x.1 < a} = J.boundary (DifferentialGeometry.Topology.Morse.SublevelSpace f a) := by
      ext x
      change (¬ f x.1 < a) ↔ J.IsBoundaryPoint x
      rw [DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isBoundaryPoint_iff I f a hf hreg]
      exact ⟨fun h => le_antisymm x.2 (le_of_not_gt h), fun h => by rw [h]; exact lt_irrefl a⟩
    rw [he]
    exact hb
  by_cases hU : Nonempty U
  · let Φ := strictSublevelPartialDiffeomorph I f a hf hreg hU
    have hs : Φ.source = Set.univ := by simp [Φ, strictSublevelPartialDiffeomorph]
    have ht : Φ.target = {x : DifferentialGeometry.Topology.Morse.SublevelSpace f a | f x.1 < a} := by
      dsimp only [Φ, strictSublevelPartialDiffeomorph]
      rw [_root_.Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x.1, hx⟩, rfl⟩
    have hm : ∀ x ∈ Φ.source, ∀ v w, (g.restrictOpen U).inner x v w =
        gs.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w) := by
      intro x _ v w
      have hi := (DifferentialGeometry.Topology.Morse.contMDiff_manifoldSublevelEuclideanInclusion I f a hf hreg (Φ x)).mdifferentiableAt
        (by simp)
      have hΦ := (contMDiff_strictSublevelInclusion I f a hf hreg x).mdifferentiableAt (by simp)
      have hc := mfderiv_comp x hi hΦ
      change mfderiv I I (Subtype.val : U → M) x =
        (mfderiv J I (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M) (Φ x)).comp (mfderiv I J Φ x) at hc
      rw [mfderiv_subtype_val] at hc
      have hv := congrArg (fun L => L v) hc
      have hw := congrArg (fun L => L w) hc
      change g.inner x.1 v w = g.inner x.1 _ _
      exact congrArg₂ (fun v w => g.inner x.1 v w) hv hw
    have hres : μ.restrict Φ.target = μ := by
      apply Measure.restrict_eq_self_of_ae_mem
      simpa only [ht, Set.mem_ofPred_eq] using hae
    have hv := riemannianVolumeMeasure_partialIsometry (g.restrictOpen U) gs Φ hm
    rw [hs, Measure.restrict_univ] at hv
    change riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U) =
      Measure.map Φ.symm (μ.restrict Φ.target) at hv
    rw [hres] at hv
    have hi : AEMeasurable Φ.symm μ := by
      have hi' : AEMeasurable Φ.symm (μ.restrict Φ.target) :=
        Φ.contMDiffOn_invFun.continuousOn.aemeasurable Φ.open_target.measurableSet
      rwa [hres] at hi'
    have hopen := map_riemannianVolumeMeasure_restrictOpen g U
    rw [hv, AEMeasurable.map_map_of_aemeasurable
      continuous_subtype_val.measurable.aemeasurable hi] at hopen
    refine Eq.trans ?_ hopen
    apply Measure.map_congr
    filter_upwards [hae] with x hx
    exact (congrArg Subtype.val
      (Φ.toPartialEquiv.right_inv (by simpa only [ht, Set.mem_ofPred_eq] using hx))).symm
  · have hstrict : {x : M | f x < a} = ∅ := by
      ext x
      exact ⟨fun hx => hU ⟨⟨x, hx⟩⟩, fun hx => hx.elim⟩
    have hz : μ = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      have he : J.boundary (DifferentialGeometry.Topology.Morse.SublevelSpace f a) = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        apply (DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isBoundaryPoint_iff I f a hf hreg x).mpr
        apply le_antisymm x.2
        exact le_of_not_gt (fun hx => hU ⟨⟨x.1, hx⟩⟩)
      rwa [he] at hb
    change Measure.map (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M) μ = _
    rw [hz, Measure.map_zero]
    exact (show (riemannianVolumeMeasure (I := I) (M := M) g).restrict {x | f x < a} = 0 by
      rw [hstrict, Measure.restrict_empty]).symm

theorem map_riemannianVolumeMeasure_sublevelMetric [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    Measure.map (Subtype.val : DifferentialGeometry.Topology.Morse.SublevelSpace f a → M)
      (riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace (m + 1))
        (M := DifferentialGeometry.Topology.Morse.SublevelSpace f a) (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg)) =
      (riemannianVolumeMeasure (I := I) (M := M) g).restrict {x | f x ≤ a} := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  refine (map_riemannianVolumeMeasure_sublevelMetric_eq_restrict_lt I g f a hf hreg).trans ?_
  apply Measure.restrict_congr_set
  have hae := measure_eq_zero_iff_ae_notMem.mp (riemannianVolumeMeasure_levelSet_eq_zero I g f a hf hreg)
  filter_upwards [hae] with x hx
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hx⟩

theorem integral_sublevelMetric_eq_setIntegral [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (a : ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ x : M, f x = a → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (u : M → V) :
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
    letI := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
    letI : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
      (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
    (∫ x : DifferentialGeometry.Topology.Morse.SublevelSpace f a, u x.1
      ∂(riemannianVolumeMeasure (I := modelWithCornersEuclideanHalfSpace (m + 1))
        (M := DifferentialGeometry.Topology.Morse.SublevelSpace f a) (DifferentialGeometry.Geometry.Boundary.sublevelMetric I g f a hf hreg))) =
      ∫ x in {x | f x ≤ a}, u x ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := DifferentialGeometry.Topology.Morse.manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : SigmaCompactSpace (DifferentialGeometry.Topology.Morse.SublevelSpace f a) :=
    (isClosed_le hf.continuous continuous_const).sigmaCompactSpace
  rw [← map_riemannianVolumeMeasure_sublevelMetric I g f a hf hreg]
  have hc : IsClosed (DifferentialGeometry.Topology.Morse.sublevel f a) := isClosed_le hf.continuous continuous_const
  exact (hc.isClosedEmbedding_subtypeVal.integral_map u).symm

end

end DifferentialGeometry.Analysis.Integration.Measure
