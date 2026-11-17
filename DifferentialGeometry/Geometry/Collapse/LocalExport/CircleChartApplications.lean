module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.CircleChart

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Topology.Ehresmann DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem CircleChart.exists_circle_product (c : CircleChart I M) (hdim : Module.finrank ℝ E = 3)
    (R : ℝ) (hR : 0 < R) (hRr : R < 100) :
    let f := diskPreimageMap (ball c.center 200) isOpen_ball c.coord
      c.contMDiffOn_coord.continuousOn 100
    let U : TopologicalSpace.Opens
        (diskPreimageOpens (ball c.center 200) isOpen_ball c.coord
          c.contMDiffOn_coord.continuousOn 100) :=
      ⟨f ⁻¹' normedBallInner (F := ℝ²) 100 R,
        (normedBallInner (F := ℝ²) 100 R).isOpen.preimage (continuous_diskPreimageMap isOpen_ball _ 100)⟩
    ∃ Ψ : Diffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ²)) I (Circle × normedBallInner (F := ℝ²) 100 R) U ∞,
      ∀ q, f (Ψ q).1 = q.2.1 := by
  intro f U
  let := regularFiberChartedSpace f ⟨0, zero_mem_normedBallOpens (hR.trans hRr)⟩
    (contMDiff_diskPreimageMap isOpen_ball c.contMDiffOn_coord 100)
    (fun x _ ↦ surjective_mfderiv_diskPreimageMap isOpen_ball c.contMDiffOn_coord c.rank 100 x)
  obtain ⟨hy, Θ, hΘ, -⟩ := c.trivial R hR hRr
  obtain ⟨e⟩ := c.nonempty_circle_diffeomorph hdim ⟨0, zero_mem_normedBallOpens (hR.trans hRr)⟩
  refine ⟨(Diffeomorph.prodCongr e (Diffeomorph.refl 𝓘(ℝ, ℝ²) (normedBallInner (F := ℝ²) 100 R) ∞)).trans Θ,
    fun q => hΘ _⟩

end DifferentialGeometry.Geometry.Collapse
