module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderClosedLimit
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderIdentification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardUniformExistence
public import DifferentialGeometry.Geometry.Metric.PositiveDefiniteFamily
public import DifferentialGeometry.Geometry.Metric.Family.ChartGramContinuity
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.E3 := EuclideanSpace ℝ (Fin 3)
abbrev Cylinder := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.E3) 1 × ℝ
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel := (𝓡 2).prod 𝓘(ℝ)

theorem not_exists_continuous_metric_extension_shrinkingCylinder :
    ¬ ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel Cylinder,
      (∀ (x : Cylinder) (v w : TangentSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel x),
        ContinuousOn (fun t => (g t).inner x v w) (Icc 0 1)) ∧
      ∀ t ∈ Ico (0 : ℝ) 1, g t = shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.E3) t := by
  rintro ⟨g, hcont, heq⟩
  let x : Cylinder := (DifferentialGeometry.Geometry.Neck.spherePoint, 0)
  let v : TangentSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel x := (EuclideanSpace.single 0 1, 0)
  have hv : v ≠ 0 := by
    intro h
    have h' := congrArg (fun w : TangentSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel x => w.1 0) h
    change (1 : ℝ) = 0 at h'
    exact one_ne_zero h'
  let A := (roundMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.E3) (n := 2)).inner x.1 v.1 v.1
  let g' : ℝ → TangentSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel x →L[ℝ] TangentSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel x →L[ℝ] ℝ :=
    fun t => (g t).inner x
  apply DifferentialGeometry.Geometry.Metric.not_exists_continuous_posDef_extension_of_tendsto_zero
    g' hv
  · simpa only [g'] using hcont x v v
  · intro t ht w hw
    exact (g t).pos x w hw
  · have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := by
      rw [show Ioo (0 : ℝ) 1 = Ioi 0 ∩ Iio 1 from rfl]
      rw [← nhdsWithin_inter_of_mem (s := Ioi (0 : ℝ)) (t := Iio 1)
        (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))]
      exact self_mem_nhdsWithin
    have hIco : Ico (0 : ℝ) 1 ∈ 𝓝[<] 1 :=
      mem_of_superset hIoo (fun t ht => ⟨ht.1.le, ht.2⟩)
    have heq' : (fun t => g' t v v) =ᶠ[𝓝[<] 1] (fun t => 2 * (1 - t) * A) := by
      refine eventuallyEq_of_mem hIco ?_
      intro t ht
      change (g t).inner x v v = 2 * (1 - t) * A
      rw [heq t ht, shrinkingCylinderMetric_inner ht.2]
      simp only [v, mul_zero, add_zero, A]
    have hlim : Tendsto (fun t : ℝ => 2 * (1 - t) * A) (𝓝[<] 1) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 0) := by
        simpa using (tendsto_const_nhds.sub
          ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 1) (𝓝 1)).mono_left
            nhdsWithin_le_nhds) :
          Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝[<] 1) (𝓝 (1 - 1)))
      have h2 : Tendsto (fun t : ℝ => 2 * (1 - t) * A) (𝓝[<] 1)
          (𝓝 (2 * 0 * A)) :=
        (tendsto_const_nhds.mul h1).mul_const A
      simpa using h2
    exact (tendsto_congr' heq').mpr hlim

private theorem metric_inner_continuousOn_of_gram
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ℝ → SmoothRiemannianMetric I M) (A : Set ℝ)
    (hgram : ∀ (q : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g p.1) q p.2 i j)
        (A ×ˢ (trivializationAt E (TangentSpace I) q).baseSet))
    (x : M) (v w : TangentSpace I x) :
    ContinuousOn (fun t => (g t).inner x v w) A := by
  exact DifferentialGeometry.Geometry.Metric.continuousOn_inner_of_chartGram_contMDiffOn
    g (A := A) hgram x v w

private theorem cylinderCopy_extension_impossible
    (g : ℝ → SmoothRiemannianMetric (𝓡 3) cylinderReferenceCopy.Q)
    (hcont : ∀ (x : cylinderReferenceCopy.Q) (v w : TangentSpace (𝓡 3) x),
      ContinuousOn (fun t => (g t).inner x v w) (Icc 0 1))
    (heq : ∀ t ∈ Ico (0 : ℝ) 1,
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) cylinderReferenceCopy.equiv =
        shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.E3) t) : False := by
  apply not_exists_continuous_metric_extension_shrinkingCylinder
  refine ⟨fun t => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g t) cylinderReferenceCopy.equiv, ?_, heq⟩
  intro x v w
  simpa only [DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross_inner] using hcont (cylinderReferenceCopy.equiv x)
    (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel (𝓡 3) cylinderReferenceCopy.equiv x v)
    (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.CylinderModel (𝓡 3) cylinderReferenceCopy.equiv x w)

theorem uniformStandardLifetime_le_one : uniformStandardLifetime ≤ 1 := by
  by_contra hnot
  obtain ⟨τ, hτ0, hτ1, hτLife⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge hnot)
  have honeτ : (1 : ℝ) < τ := ENNReal.one_lt_ofReal.mp hτ1
  have hτ : 0 < τ := zero_lt_one.trans honeτ
  obtain ⟨S₀⟩ := standard_solution_nonempty
  let S : ℕ → StandardSolution := fun _ => S₀
  let x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.E3 := fun n => EuclideanSpace.single 0 (n : ℝ)
  have hescape : Tendsto
      (fun n => (riemannianEDistOf ((S n).val.metric 0) 0 (x n)).toReal) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.congr
    intro n
    symm
    rw [(S n).val.initial, Neck.StandardCap.distance_zero]
    simp only [x, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_of_nonneg (Nat.cast_nonneg n)
  obtain ⟨φ, hφ, Φ, hcharts, bf, co, hinit, _, _, hzero, _, _,
    _, hgram, hpde, _, _, _⟩ :=
      exists_standard_cylinder_closed_limit τ hτ hτLife S x hescape
  let : TopologicalSpace cylinderPointedReference.M := cylinderPointedReference.topology
  let : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetimeBounds.E3 cylinderPointedReference.M := cylinderPointedReference.charted
  let : T2Space cylinderPointedReference.M := cylinderPointedReference.t2
  let : IsManifold (𝓡 3) ∞ cylinderPointedReference.M := cylinderPointedReference.smooth
  let : SigmaCompactSpace cylinderPointedReference.M := cylinderPointedReference.sigmaCompact
  apply cylinderCopy_extension_impossible co.gInf
  · intro p v w
    exact (metric_inner_continuousOn_of_gram co.gInf (Icc 0 τ) hgram p v w).mono
      (Icc_subset_Icc_right honeτ.le)
  · intro t ht
    exact standard_cylinder_closed_limit_eq_shrinking Φ
      (standardClosedPointedMaps_sourceSigma Φ) (standardClosedPointedMaps_targetSigma Φ)
      hinit bf co hzero hgram hpde t ⟨ht.1, ht.2.le.trans honeτ.le⟩ ht.2

end DifferentialGeometry.RicciFlow
