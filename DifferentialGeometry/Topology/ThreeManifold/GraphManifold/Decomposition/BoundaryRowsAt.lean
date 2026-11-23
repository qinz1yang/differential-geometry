module

public import DifferentialGeometry.Geometry.Collapse.StaticRegisterValidity
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryCollarAlternative
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryEdgeFamilyCentreClosure
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace BoundaryRowsAt

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {T : BoundaryThresholds D}
  {R : BoundaryRegister D T} {m : ℕ} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar m)}
  {E : BoundaryTori W B.count}

theorem internal_eq_level (model : BoundaryModel W g B) (rows : Rows W E)
    (collar : letI := model.connected₀
      BoundaryCollarWithProductOrSeparation model.W₀ model.g₀ K A
        (boundaryCounterexampleRatio D.δStar m) R.famεB)
    (collar_cusp : collar.cusp = model.B₀)
    (cusp_fn : ∀ b : Fin B.count, ∀ x ∈ rows.cusp.near b, rows.cusp.cuspFn b x =
      collar.level (Fin.cast (by rw [collar_cusp]; exact model.count_eq.symm) b)
        (model.ψ.symm x) - 90)
    (b : Fin B.count) :
    (range fun t => (rows.cusp.piece b).map (rows.cusp.product b (t, iccEnd true))) =
      {x | x ∈ rows.cusp.near b ∧
        collar.level (Fin.cast (by rw [collar_cusp]; exact model.count_eq.symm) b)
          (model.ψ.symm x) = 90} := by
  rw [rows.cusp.internal_eq b]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h0⟩
    exact ⟨hx, by rw [cusp_fn b x hx] at h0; linarith⟩
  · rintro ⟨hx, h90⟩
    exact ⟨hx, by rw [cusp_fn b x hx]; linarith⟩

end BoundaryRowsAt

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
