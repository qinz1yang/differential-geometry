import DifferentialGeometry.Analysis.Elliptic.MetricExtension
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import DifferentialGeometry.Geometry.Geodesic.Flow.ChartPhase
import DifferentialGeometry.Geometry.HarmonicMap.ChartTension

noncomputable section
open Set Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped ContDiff Manifold

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private lemma toEuclidean_symm_toLp (c : Fin (Module.finrank ℝ E) → ℝ) :
    (toEuclidean (E := E)).symm (WithLp.toLp 2 c) =
      ∑ i : Fin (Module.finrank ℝ E), c i • chartModelBasis E i := by
  apply (toEuclidean (E := E)).injective
  simp only [map_sum, map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have hsingle : ∀ i : Fin (Module.finrank ℝ E),
      toEuclidean (E := E) (chartModelBasis E i) = EuclideanSpace.single i 1 := by
    intro i
    rw [chartModelBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [hsingle]
  rw [← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).sum_repr (WithLp.toLp 2 c)]
  simp [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

private lemma chartSource_eq (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M)
    (q : V × H × (V →L[ℝ] H)) :
    (WithLp.toLp 2 (fun k => -(∑ j : Fin 2, ∑ a, ∑ b,
      chartChristoffel (I := 𝓘(ℝ, E)) g p a b k ((toEuclidean (E := E)).symm q.2.1) *
        (q.2.2 (EuclideanSpace.single j 1)) a *
        (q.2.2 (EuclideanSpace.single j 1)) b)) : H)
      = toEuclidean (E := E) (-∑ j : Fin 2,
          chartChristoffelContraction (I := 𝓘(ℝ, E)) g p
            ((toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
            ((toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
            ((toEuclidean (E := E)).symm q.2.1)) := by
  apply (toEuclidean (E := E)).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [toEuclidean_symm_toLp]
  apply (toEuclidean (E := E)).injective
  rw [map_neg]
  simp_rw [map_sum, map_smul]
  ext k
  simp only [WithLp.ofLp_neg, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, Pi.neg_apply]
  simp_rw [toEuclidean_chartChristoffelContraction]
  have hsingle : ∀ i : Fin (Module.finrank ℝ E),
      toEuclidean (E := E) (chartModelBasis E i) = EuclideanSpace.single i 1 := by
    intro i
    rw [chartModelBasis_apply, ContinuousLinearEquiv.apply_symm_apply]
  simp only [hsingle, ContinuousLinearEquiv.apply_symm_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    have hkb : k ≠ b := fun h => hbk h.symm
    simp [hkb]
  · intro hk
    simp at hk

theorem contDiffOn_chart_harmonic_map_source
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) :
    ContDiffOn ℝ ∞ (fun q : V × H × (V →L[ℝ] H) =>
      (WithLp.toLp 2 (fun k => -(∑ j : Fin 2, ∑ a, ∑ b,
        chartChristoffel g p a b k ((toEuclidean (E := E)).symm q.2.1) *
          (q.2.2 (EuclideanSpace.single j 1)) a *
          (q.2.2 (EuclideanSpace.single j 1)) b)) : H))
      (Set.univ ×ˢ (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ×ˢ Set.univ) := by
  classical
  let s : Set (V × H × (V →L[ℝ] H)) :=
    Set.univ ×ˢ (chartTargetEuclid (I := 𝓘(ℝ, E)) p) ×ˢ Set.univ
  have hbase : ContDiffOn ℝ ∞
      (fun q : V × H × (V →L[ℝ] H) => (toEuclidean (E := E)).symm q.2.1) s :=
    (toEuclidean (E := E)).symm.contDiff.comp_contDiffOn
      (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))
  have hvel : ∀ j : Fin 2, ContDiffOn ℝ ∞
      (fun q : V × H × (V →L[ℝ] H) =>
        (toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1))) s := by
    intro j
    exact (toEuclidean (E := E)).symm.contDiff.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).clm_apply contDiff_const).contDiffOn)
  have hterm : ∀ j : Fin 2, ContDiffOn ℝ ∞
      (fun q : V × H × (V →L[ℝ] H) =>
        chartChristoffelContraction (I := 𝓘(ℝ, E)) g p
          ((toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
          ((toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
          ((toEuclidean (E := E)).symm q.2.1)) s := by
    intro j
    let φ : V × H × (V →L[ℝ] H) → E × E := fun q =>
      ((toEuclidean (E := E)).symm q.2.1,
        (toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
    have hφ : ContDiffOn ℝ ∞ φ s := hbase.prodMk (hvel j)
    have hφmaps : MapsTo φ s ((interior (extChartAt 𝓘(ℝ, E) p).target) ×ˢ Set.univ) := by
      intro q hq
      refine ⟨?_, Set.mem_univ _⟩
      have htarget := toEuclidean_symm_mem_target (I := 𝓘(ℝ, E)) hq.2.1
      simpa [φ, (chartAt E p).open_target.interior_eq] using htarget
    have hcomp := (contDiffOn_chartChristoffelContraction (I := 𝓘(ℝ, E)) g p).comp hφ hφmaps
    simpa [φ, Function.comp_def] using hcomp
  have hsum : ContDiffOn ℝ ∞
      (fun q : V × H × (V →L[ℝ] H) => ∑ j : Fin 2,
        chartChristoffelContraction (I := 𝓘(ℝ, E)) g p
          ((toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
          ((toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
          ((toEuclidean (E := E)).symm q.2.1)) s :=
    ContDiffOn.sum (fun j _ => hterm j)
  have hmain : ContDiffOn ℝ ∞
      (fun q : V × H × (V →L[ℝ] H) =>
        toEuclidean (E := E) (-∑ j : Fin 2,
          chartChristoffelContraction (I := 𝓘(ℝ, E)) g p
            ((toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
            ((toEuclidean (E := E)).symm (q.2.2 (EuclideanSpace.single j 1)))
            ((toEuclidean (E := E)).symm q.2.1))) s :=
    (toEuclidean (E := E)).contDiff.comp_contDiffOn hsum.neg
  exact hmain.congr (fun q _ => chartSource_eq g p q)

end DifferentialGeometry.Geometry

end
