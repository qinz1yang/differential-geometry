module

public import DifferentialGeometry.Topology.Manifold.LocalSliceManifold
public import DifferentialGeometry.Topology.Manifold.Submersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]

variable {E F K H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} [I.Boundaryless]
  {f : M → N} {x : M}


def projectionChart (h : Manifold.IsSubmersionAtOfComplement K I J ∞ f x) :
    OpenPartialHomeomorph M (F × K) :=
  (h.domChart.trans I.toHomeomorph.toOpenPartialHomeomorph).trans
    h.equiv.toHomeomorph.toOpenPartialHomeomorph

private theorem projectionChart_source (h : Manifold.IsSubmersionAtOfComplement K I J ∞ f x) :
    (projectionChart h).source = h.domChart.source := by
  simp [projectionChart]

private theorem projectionChart_apply_fst
    (h : Manifold.IsSubmersionAtOfComplement K I J ∞ f x)
    {z : M} (hz : z ∈ (projectionChart h).source) :
    (projectionChart h z).1 = (h.codChart.extend J) (f z) := by
  have hzφ : z ∈ (h.domChart.extend I).source := by
    simpa only [OpenPartialHomeomorph.extend_source, projectionChart_source] using hz
  have he := h.writtenInCharts ((h.domChart.extend I).map_source hzφ)
  dsimp only [Function.comp_def] at he
  rw [(h.domChart.extend I).left_inv hzφ] at he
  exact he.symm

private theorem projectionChart_fiber_iff
    (h : Manifold.IsSubmersionAtOfComplement K I J ∞ f x)
    {z : M} (hz : z ∈ (projectionChart h).source) :
    f z = f x ↔ (projectionChart h z).1 = (h.codChart.extend J) (f x) := by
  rw [projectionChart_apply_fst h hz]
  constructor
  · intro he
    rw [he]
  · intro he
    apply (h.codChart.extend J).injOn _ _ he
    · rw [OpenPartialHomeomorph.extend_source]
      exact h.source_subset_preimage_source (by simpa only [projectionChart_source] using hz)
    · simpa only [OpenPartialHomeomorph.extend_source] using h.mem_codChart_source

def fiberChart (y : N) (x₀ : {z : M // f z = y})
    (h : Manifold.IsSubmersionAtOfComplement K I J ∞ f x₀.1) :
    OpenPartialHomeomorph {z : M // f z = y} K :=
  subsetSliceChart {z : M | f z = y} x₀ (projectionChart h) ((h.codChart.extend J) y)
    (fun z hz ↦ by
      change f z = y ↔ _
      simpa only [x₀.2] using projectionChart_fiber_iff h hz)

@[reducible]
def submersionFiberChartedSpace (f : M → N) (y : N)
    (h : ∀ x, f x = y → Manifold.IsSubmersionAtOfComplement K I J ∞ f x) :
    ChartedSpace K {x : M // f x = y} where
  atlas := Set.range (fun x : {x : M // f x = y} ↦ fiberChart y x (h x.1 x.2))
  chartAt := fun x ↦ fiberChart y x (h x.1 x.2)
  mem_chart_source := by
    intro x
    change x.1 ∈ (projectionChart (h x.1 x.2)).source
    rw [projectionChart_source]
    exact (h x.1 x.2).mem_domChart_source
  chart_mem_atlas := fun x ↦ ⟨x, rfl⟩

section FiniteDimensional

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [J.Boundaryless] [IsManifold I ∞ M] [IsManifold J ∞ N]

@[reducible]
def regularFiberChartedSpace (f : M → N) (y : N) (hf : ContMDiff I J ∞ f)
    (hreg : ∀ x, f x = y → Function.Surjective (mfderiv I J f x)) :
    ChartedSpace (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
      {x : M // f x = y} :=
  submersionFiberChartedSpace f y
    (fun x hx ↦ isSubmersionAtOfComplement_of_surjective_mfderiv f hf x (hreg x hx))

end FiniteDimensional

end DifferentialGeometry.Topology.Manifold
