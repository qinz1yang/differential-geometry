module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardLifetime
public import DifferentialGeometry.Geometry.Metric.Convergence.Time
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Filter Function Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.RicciFlow
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Q := cylinderReferenceCopy.Q
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.C := Metric.sphere (0 : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3) 1 × ℝ
abbrev _root_.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel := (𝓡 2).prod 𝓘(ℝ)
private local instance : TopologicalSpace cylinderPointedReference.M := cylinderPointedReference.topology
private local instance : ChartedSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3 cylinderPointedReference.M := cylinderPointedReference.charted
private local instance : T2Space cylinderPointedReference.M := cylinderPointedReference.t2
private local instance : IsManifold (𝓡 3) ∞ cylinderPointedReference.M := cylinderPointedReference.smooth
private local instance : SigmaCompactSpace cylinderPointedReference.M := cylinderPointedReference.sigmaCompact

theorem exists_standard_cylinder_metric_subsequence_at_tendsto_time
    {τ t : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    (S : ℕ → StandardSolution) (x : ℕ → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3) (time : ℕ → ℝ)
    (htime : ∀ n, time n ∈ Icc 0 τ)
    (hlim : Tendsto time atTop (𝓝 t))
    (hescape : Tendsto (fun n => (riemannianEDistOf ((S n).val.metric 0) 0 (x n)).toReal)
      atTop atTop) :
    ∃ (ψ : ℕ → ℕ) (G : ℕ → SmoothRiemannianMetric DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.C)
      (F : ℕ → PartialDiffeomorph DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.C DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3 ∞),
      StrictMono ψ ∧
      MetricCInfConvergenceOnCompacts G (shrinkingCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3) t)
        (roundCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3) (n := 2)) ∧
      (∀ n z, F n z = (‖x (ψ n)‖ + z.2) • Geometry.Neck.StandardCap.pointedInitialRotation (x (ψ n)) z.1.val) ∧
      ∀ K : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.C, IsCompact K → ∀ᶠ n in atTop,
        ∃ U : Set DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.C, IsOpen U ∧ K ⊆ U ∧ U ⊆ (F n).source ∧
          ∀ z ∈ U, ∀ v w : TangentSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel z,
            (G n).inner z v w = ((S (ψ n)).val.metric (time (ψ n))).inner (F n z)
              (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) (F n) z v) (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) (F n) z w) := by
  have hlt : ENNReal.ofReal τ < uniformStandardLifetime := by
    rw [uniformStandardLifetime_eq_one]
    simpa only [_root_.ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hτ1
  have ht : t ∈ Icc 0 τ := isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall htime)
  obtain ⟨φ, hφ, Φ, hcharts, bf, co, hinit, hmono, hcharts', hzero, hpull, hcomplete,
    hjets, hgram, hpde, hsolutions, hconverge, htimeBound⟩ :=
      exists_standard_cylinder_closed_limit τ hτ hlt S x hescape
  let hsrc := standardClosedPointedMaps_sourceSigma Φ
  let htgt := standardClosedPointedMaps_targetSigma Φ
  let e : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.C ≃ₘ⟮DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel, 𝓡 3⟯ cylinderPointedReference.M := cylinderReferenceCopy.equiv
  let ψ := φ ∘ co.φ
  let g := fun n => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Φ cylinderReferenceMetric bf hsrc (co.φ n) (time (ψ n))
  let G := fun n => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross (g n) e
  let F : ℕ → PartialDiffeomorph DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.C DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3 ∞ := fun n => e.toPartialDiffeomorph.trans (Φ.partialDiffeomorph (co.φ n))
  have hF (n : ℕ) (z : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.C) : F n z = Φ.map (co.φ n) (e z) := rfl
  have hid := standard_cylinder_closed_limit_eq_shrinking Φ hsrc htgt hinit bf co hzero
    hgram hpde t ht (ht.2.trans_lt hτ1)
  refine ⟨ψ, G, F, hmono, ?_, ?_, ?_⟩
  · intro K hK p
    have hKe : IsCompact (e '' K) := hK.image e.continuous
    obtain ⟨L, hL, hLip⟩ := htimeBound (e '' K) hKe p
    have hc : MetricCPConvergenceOn (e '' K) p g (co.gInf t) cylinderReferenceMetric := by
      apply metric_cp_convergence_at_tendsto_time (e '' K) p (Icc 0 τ)
        (fun n r => DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Φ cylinderReferenceMetric bf hsrc (co.φ n) r)
        co.gInf cylinderReferenceMetric (fun n => time (ψ n))
        (fun n => htime (ψ n)) (hlim.comp hmono.tendsto_atTop)
      · intro epsilon hepsilon
        exact co.convergencePt (e '' K) hKe p epsilon hepsilon
      · intro r hr j hj z hz
        exact hLip r hr t ht j hj z hz
    have hp := Convergence.metricCPConvOn_pullbackCross
      K p g (co.gInf t) cylinderReferenceMetric e hc
    have hR : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross cylinderReferenceMetric e =
        roundCylinderMetric (E := DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3) (n := 2) := pullback_cylinderReferenceMetric
    exact (congrArg₂ (MetricCPConvergenceOn K p G) hid hR).mp hp
  · intro n z
    obtain ⟨hfit, heq⟩ := hcharts (co.φ n)
    have hh : Φ.map (co.φ n) = cylinderReferenceInitialMap
        (Geometry.Neck.StandardCap.pointedInitialRotation (x (ψ n))) ‖x (ψ n)‖ ((co.φ n : ℝ) + 1) hfit :=
      congrArg (fun P : PartialDiffeomorph (𝓡 3) (𝓡 3) cylinderPointedReference.M DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3 ∞ =>
        (P : cylinderPointedReference.M → DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.E3)) heq
    calc
      F n z = Φ.map (co.φ n) (e z) := hF n z
      _ = cylinderReferenceInitialMap
          (Geometry.Neck.StandardCap.pointedInitialRotation (x (ψ n))) ‖x (ψ n)‖ ((co.φ n : ℝ) + 1) hfit (e z) :=
        congrFun hh (e z)
      _ = _ := by
        erw [cylinderReferenceInitialMap_apply]
        dsimp only [e]
        erw [cylinderReferenceCopy.equiv.symm_apply_apply, Geometry.Neck.StandardCap.initialPolarDiffeomorph_apply]
  · intro K hK
    have hl := co.strictMono.tendsto_atTop.eventually
      (Compactness.Fields.eventually_gSeqExt_eq_pullback
        Φ cylinderReferenceMetric bf hsrc (e '' K) (hK.image e.continuous))
    filter_upwards [hl] with n hn
    obtain ⟨U, hU, hKU, hUs, hmet⟩ := hn
    refine ⟨e ⁻¹' U, hU.preimage e.continuous,
      (fun z hz => hKU (mem_image_of_mem e hz)), ?_, ?_⟩
    · intro z hz
      exact ⟨mem_univ z, hUs hz⟩
    · intro z hz v w
      have hd (a : TangentSpace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel z) : mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) (F n) z a =
          mfderiv (𝓡 3) (𝓡 3) (Φ.map (co.φ n)) (e z)
            (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) e z a) := by
        change mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) (Φ.map (co.φ n) ∘ e) z a = _
        exact mfderiv_comp_apply z
          ((Φ.partialDiffeomorph (co.φ n)).mdifferentiableAt (by simp) (hUs hz))
          (e.contMDiff.mdifferentiableAt (by simp)) a
      change (g n).inner (e z)
        (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) e z v) (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) e z w) = _
      calc
        _ = ((S (ψ n)).val.metric (time (ψ n))).inner (F n z)
            (mfderiv (𝓡 3) (𝓡 3) (Φ.map (co.φ n)) (e z)
              (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) e z v))
            (mfderiv (𝓡 3) (𝓡 3) (Φ.map (co.φ n)) (e z)
              (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) e z w)) :=
          hmet (time (ψ n)) (e z) hz
            (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) e z v) (mfderiv DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardCylinderSliceConvergence.CylinderModel (𝓡 3) e z w)
        _ = _ := congrArg₂ (fun a b : TangentSpace (𝓡 3) (F n z) =>
          ((S (ψ n)).val.metric (time (ψ n))).inner (F n z) a b)
            (hd v).symm (hd w).symm

end DifferentialGeometry.RicciFlow
