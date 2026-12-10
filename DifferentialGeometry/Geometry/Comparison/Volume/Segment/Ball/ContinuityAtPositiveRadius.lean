module

public import DifferentialGeometry.Geometry.Comparison.Volume.Segment.Polar.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.LevelSetContinuity

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Metric Set
open scoped ENNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates
open DifferentialGeometry.Analysis.Integration.Measure.Chart

variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem continuousAt_volume_segmentBall [RiemannianBundle (fun x : M => TangentSpace I x)]
    [ConnectedSpace M] [PseudoEMetricSpace M] [IsRiemannianManifold I M]
    [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.IsMetricNorm (I := I) (M := M) g)
    (x : M) {R : Real} (hR : 0 < R) :
    ContinuousAt (fun r : Real =>
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I x y < ENNReal.ofReal r}) R := by
  classical
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank Real E)))
  let q : E → Real := fun v =>
    Real.sqrt (g.inner x (show TangentSpace I x from v)
      (show TangentSpace I x from v))
  let S : Set E := Domain.SegmentInt (I := I) g hEnorm x
  let D : E → ENNReal := fun v =>
    ENNReal.ofReal (Polar.expJacobianDensity (I := I) g hEnorm x v)
  let μ : Measure E := (modelHaar (E := E)).withDensity (S.indicator D)
  have hq_cont : Continuous q := by
    have hquad := (continuous_gInner_self (I := I) g x).comp
      (tangentSpaceModelContinuousLinearEquiv
        (I := I) x).symm.continuous
    have hsqrt := Real.continuous_sqrt.comp hquad
    have hfun :
        (Real.sqrt ∘ (fun v : TangentSpace I x ↦ g.inner x v v) ∘
          (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm) = q := by
      funext v
      rfl
    rw [hfun] at hsqrt
    exact hsqrt
  have hS_meas : MeasurableSet S :=
    Domain.measurableSet_segmentInt (I := I) g hEnorm x
  let L : E ≃L[Real] E := normalFrame (I := I) (E := E) g x
  let level : Set E := {v | q v = R}
  have hlevel_meas : MeasurableSet level :=
    (isClosed_eq hq_cont continuous_const).measurableSet
  have hlevel_eq : level = L '' sphere (0 : E) R := by
    ext v
    constructor
    · intro hv
      refine ⟨L.symm v, ?_, L.apply_symm_apply v⟩
      rw [mem_sphere_zero_iff_norm]
      have hqv : q v = R := hv
      have hsqrt : q v = ‖L.symm v‖ := by
        have hs := normalFrame_sqrt (I := I) g x (L.symm v)
        change q (L (L.symm v)) = ‖L.symm v‖ at hs
        simpa only [L.apply_symm_apply] using hs
      exact hsqrt.symm.trans hqv
    · rintro ⟨w, hw, rfl⟩
      have hnorm : ‖w‖ = R := by
        simpa only [mem_sphere_zero_iff_norm] using hw
      change q (L w) = R
      have hs := normalFrame_sqrt (I := I) g x w
      change q (L w) = ‖w‖ at hs
      exact hs.trans hnorm
  let b : Module.Basis (Fin (Module.finrank Real E)) Real E := DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E
  let b' : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    b.map L.toLinearEquiv
  have hmap : Measure.map L (modelHaar (E := E)) = b'.addHaar := by
    simpa only [b, b', modelHaar] using Module.Basis.map_addHaar b L
  have hlevel_map : b'.addHaar level = 0 := by
    rw [← hmap, Measure.map_apply_of_aemeasurable
      L.continuous.measurable.aemeasurable hlevel_meas, hlevel_eq,
      L.injective.preimage_image]
    exact Measure.addHaar_sphere (modelHaar (E := E)) (0 : E) R
  have hlevel_zero : (modelHaar (E := E)) level = 0 := by
    change b.addHaar level = 0
    rw [← Module.Basis.det_smul_addHaar b b', smul_apply,
      hlevel_map, smul_zero]
  have hmeasure (t : Real) (ht : 0 < t) :
      μ {v | q v < t} =
        Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I x y < ENNReal.ofReal t} := by
    have hset : MeasurableSet {v : E | q v < t} :=
      (isOpen_lt hq_cont continuous_const).measurableSet
    rw [withDensity_apply _ hset]
    calc
      (∫⁻ v in {v : E | q v < t}, S.indicator D v ∂modelHaar (E := E)) =
          ∫⁻ v, ({v : E | q v < t}).indicator (S.indicator D) v
            ∂modelHaar (E := E) :=
        (lintegral_indicator hset (S.indicator D)).symm
      _ = ∫⁻ v, (S ∩ {v : E | q v < t}).indicator D v
            ∂modelHaar (E := E) := by
        apply lintegral_congr
        intro v
        by_cases hvS : v ∈ S <;> by_cases hvt : q v < t <;>
          simp [Set.indicator, hvS, hvt]
      _ = ∫⁻ v in S ∩ {v : E | q v < t}, D v ∂modelHaar (E := E) :=
        lintegral_indicator (hS_meas.inter hset) D
      _ = Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I x y < ENNReal.ofReal t} := by
        have harea := Polar.segmentBall_area_eq (I := I) g hEnorm x ht
        dsimp only [D, S, q]
        with_unfolding_all exact harea.symm
  have hfin : μ {v | q v < R + 1} ≠ ⊤ := by
    rw [hmeasure (R + 1) (by linarith)]
    exact (Polar.segmentBall_vol_fin (I := I) g hEnorm x (R := R + 1)).ne
  have hnull : μ {v | q v = R} = 0 := by
    rw [withDensity_apply _ hlevel_meas]
    exact setLIntegral_measure_zero _ _ hlevel_zero
  refine (Analysis.Integration.Measure.continuousAt_measure_lt μ hq_cont.measurable hfin hnull).congr ?_
  filter_upwards [Ioi_mem_nhds hR] with r hr
  exact hmeasure r hr

end DifferentialGeometry.Geometry.Comparison.Volume.Segment.Ball
