module

public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterValidity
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

structure BoundaryRowsAt (K : ℕ) (A : ℝ → ℝ) {D : BoundaryEarlyData} {T : BoundaryThresholds D}
    (R : BoundaryRegister D T) (m : ℕ) (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar m))
    (E : BoundaryTori W B.count) : Type (u + 1) where
  model : BoundaryModel W g B
  δ : ℝ
  εr : ℝ
  δ_pos : 0 < δ
  εr_pos : 0 < εr
  εr_lt : εr < 1 / 4
  collar : letI := model.connected₀
    BoundaryCollarWithProductOrSeparation model.W₀ model.g₀ K A (boundaryCounterexampleRatio D.δStar m) R.famεB
  collar_cusp : collar.cusp = model.B₀
  rest : letI := model.connected₀
    BoundaryCollarLocalModel model.W₀ model.g₀ K A (boundaryCounterexampleRatio D.δStar m) R.famεB collar
      R.later.scale.Λ R.later.scale.w R.toClosedRegister.famβ R.later.excl.Δ
      R.toClosedRegister.famσs R.toClosedRegister.famσc R.later.err.μ R.later.split.b
      R.toClosedRegister.fams R.toClosedRegister.famb' R.toClosedRegister.fams'
      R.toClosedRegister.famε R.toClosedRegister.famγc R.toClosedRegister.famβc
      R.toClosedRegister.famLmax R.later.err.τ R.later.circle.γ δ εr R.later.err.e₀
      R.later.split.T₀ R.later.split.V
  rows : Rows W E
  ports : ∀ i, range (E.torusMap i) = B.component i
  cusp_piece : ∀ b : Fin B.count, range (rows.cusp.piece b).map =
    model.ψ '' {y | collar.level (Fin.cast (by rw [collar_cusp]; exact model.count_eq.symm) b) y ≤
      90}
  cusp_fn : ∀ b : Fin B.count, ∀ x ∈ rows.cusp.near b, rows.cusp.cuspFn b x =
    collar.level (Fin.cast (by rw [collar_cusp]; exact model.count_eq.symm) b) (model.ψ.symm x) -
      90

namespace BoundaryRowsAt

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {T : BoundaryThresholds D}
  {R : BoundaryRegister D T} {m : ℕ} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar m)}
  {E : BoundaryTori W B.count}

def toRows (P : BoundaryRowsAt K A R m W g B E) : Rows W E :=
  P.rows

theorem internal_eq_level (P : BoundaryRowsAt K A R m W g B E) (b : Fin B.count) :
    (range fun t => (P.rows.cusp.piece b).map (P.rows.cusp.product b (t, iccEnd true))) =
      {x | x ∈ P.rows.cusp.near b ∧
        P.collar.level (Fin.cast (by rw [P.collar_cusp]; exact P.model.count_eq.symm) b)
          (P.model.ψ.symm x) = 90} := by
  rw [P.rows.cusp.internal_eq b]
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h0⟩
    exact ⟨hx, by rw [P.cusp_fn b x hx] at h0; linarith⟩
  · rintro ⟨hx, h90⟩
    exact ⟨hx, by rw [P.cusp_fn b x hx]; linarith⟩

end BoundaryRowsAt

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
