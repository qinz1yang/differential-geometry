import DifferentialGeometry.Geometry.HarmonicMap.ChartRegularity
import DifferentialGeometry.Geometry.HarmonicMap.ChartTension
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.ChartMinimality
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Regularity.NoncompactContinuousRepresentative
import DifferentialGeometry.Topology.Manifold.EuclideanBoundaryCoordinates
import DifferentialGeometry.Geometry.HarmonicMap.InteriorRegularity

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
local notation "D" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_smooth_canonical_chart_of_continuous_component_limit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M)))
    (b : D) (hb : ‖b‖ < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let p : M := V (e b)
    let w : D → H := fun x => toEuclidean (extChartAt 𝓘(ℝ, E) p (V (e (b + x)) : M))
    ∃ r : ℝ, 0 < r ∧ ‖b‖ + r < 1 ∧
      MapsTo (fun x => (V (e (b + x)) : M)) (ball (0 : D) r) (extChartAt 𝓘(ℝ, E) p).source ∧
      ContDiffOn ℝ ∞ w (ball (0 : D) r) ∧
      ∃ hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (ball (0 : D) r),
        ∀ k, DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ i, ∑ l,
          chartChristoffel g p i l k ((toEuclidean (E := E)).symm (w x)) *
            (hw i).weakGrad x j * (hw l).weakGrad x j)) (hw k).weakGrad (ball (0 : D) r) := by
  exact exists_smooth_canonical_chart_of_minimizing_disk_limit g γ u hu hmin V hV hae b hb
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem contMDiffOn_of_continuous_component_minimizing_limit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M))) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun y => (V y : M)) (ball (0 : ℂ) 1) := by
  exact (contMDiffOn_and_diskMapTension_eq_zero_of_minimizing_disk_limit
    g γ u hu hmin V hV hae).1
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem diskMapTension_eq_zero_of_continuous_component_minimizing_limit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M))) :
    ∀ y ∈ ball (0 : ℂ) 1, diskMapTension g (fun x => (V x : M)) y = 0 := by
  exact (contMDiffOn_and_diskMapTension_eq_zero_of_minimizing_disk_limit
    g γ u hu hmin V hV hae).2
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_smooth_harmonic_component_limit_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (v : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (v y : M))) :
    ∃ V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0),
      V =ᵐ[volume.restrict (ball (0 : ℂ) 1)] v ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun y => (V y : M)) (ball (0 : ℂ) 1) ∧
      ∀ y ∈ ball (0 : ℂ) 1, diskMapTension g (fun x => (V x : M)) y = 0 := by
  obtain ⟨V, hV, hVae⟩ := exists_continuous_component_representative_of_minimizing_sequence
    g hg hregular γ u hu hmin v hae
  have haeV : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M)) := by
    filter_upwards [hae, hVae] with y hy hyeq
    rwa [hyeq]
  obtain ⟨hsm, hten⟩ := contMDiffOn_and_diskMapTension_eq_zero_of_minimizing_disk_limit
    g γ u hu hmin V hV haeV
  exact ⟨V, hVae, hsm, hten⟩

end DifferentialGeometry.Geometry

end
