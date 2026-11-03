module

public import DifferentialGeometry.Geometry.Collapse.BoundaryCollarResidual
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterWithDetailedErrors
public import DifferentialGeometry.Geometry.Collapse.BoundaryRegisterValidity
public import DifferentialGeometry.Geometry.Collapse.StaticRegisterRealization
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Collapse DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Hyperbolic
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

structure BoundaryRowsAtRefinedErrors (K : ℕ) (A : ℝ → ℝ) {D : BoundaryEarlyData}
    {T : BoundaryThresholdsWithDetailedErrors D} (R : BoundaryRegisterWithRefinedErrors D T) (n : ℕ) (W : CompactCarrier.{u})
    (g : SmoothRiemannianMetric W.model W.Carrier)
    (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar (n + 1)))
    (E : BoundaryTori W B.count) (εr Λz δ : ℝ) : Type (u + 1) where
  model : BoundaryModel W g B
  collar : letI := model.connected₀
    BoundaryCollarWithProductOrSeparation model.W₀ model.g₀ K A (boundaryCounterexampleRatio D.δStar (n + 1))
      (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) R.cuspQuality
        R.cuspQuality)
  collar_cusp : collar.cusp = model.B₀
  rest : letI := model.connected₀
    BoundaryCollarCompletionResidual model.W₀ model.g₀ K A (boundaryCounterexampleRatio D.δStar (n + 1))
      ((n + 1 : ℕ) : ℝ) R.later.scale.Λ R.later.scale.w (closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.excl.Δ R.later.err.co.qs R.later.err.co.qe R.later.err.bd.μ R.later.split.b
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀
      R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz R.cuspQuality
      R.cuspQuality collar
  rows : Rows W E
  ports : ∀ i, range (E.torusMap i) = B.component i
  cusp_piece : ∀ b : Fin B.count, range (rows.cusp.piece b).map =
    model.ψ '' {y | collar.level (Fin.cast (by rw [collar_cusp]; exact model.count_eq.symm) b) y ≤
      90}
  cusp_fn : ∀ b : Fin B.count, ∀ x ∈ rows.cusp.near b, rows.cusp.cuspFn b x =
    collar.level (Fin.cast (by rw [collar_cusp]; exact model.count_eq.symm) b) (model.ψ.symm x) -
      90

namespace BoundaryRowsAtRefinedErrors

variable {K : ℕ} {A : ℝ → ℝ} {D : BoundaryEarlyData} {T : BoundaryThresholdsWithDetailedErrors D}
  {R : BoundaryRegisterWithRefinedErrors D T} {n : ℕ} {W : CompactCarrier.{u}}
  {g : SmoothRiemannianMetric W.model W.Carrier}
  {B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar (n + 1))}
  {E : BoundaryTori W B.count} {εr Λz δ : ℝ}

def toRows (P : BoundaryRowsAtRefinedErrors K A R n W g B E εr Λz δ) : Rows W E :=
  P.rows

theorem internal_eq_level (P : BoundaryRowsAtRefinedErrors K A R n W g B E εr Λz δ)
    (b : Fin B.count) :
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

theorem collar_alternative (P : BoundaryRowsAtRefinedErrors K A R n W g B E εr Λz δ) :
    letI := P.model.connected₀
    (∃ (i j : Fin P.collar.cusp.count), i ≠ j ∧
      ∃ Df : Diffeomorph (torusModel.prod (𝓡∂ 1)) P.model.W₀.model (Torus × Icc (0 : ℝ) 1)
          P.model.W₀.Carrier ∞,
        (∀ p, Df p ∈ P.collar.cusp.component i ↔ p.2.1 = 0) ∧
          ∀ p, Df p ∈ P.collar.cusp.component j ↔ p.2.1 = 1) ∨
    (∀ i j : Fin P.collar.cusp.count, i ≠ j →
      Disjoint ((P.collar.cusp.collar i).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92})
        ((P.collar.cusp.collar j).toFun '' {q : CuspHalfSpace | q.2.val 0 < 92}) ∧
      Disjoint {x | P.collar.level i x ≤ 90} {y | P.collar.level j y ≤ 90} ∧
      ∀ x y, P.collar.level i x ≤ 90 → P.collar.level j y ≤ 90 →
        ENNReal.ofReal 1 ≤ riemannianEDistOf P.model.g₀ x y) :=
  letI := P.model.connected₀
  P.rest.alternative

end BoundaryRowsAtRefinedErrors

theorem exists_boundaryCollar_with_cusp_and_residual (K : ℕ) (A : ℝ → ℝ) {D : BoundaryEarlyData}
    {T : BoundaryThresholdsWithDetailedErrors D} (R : BoundaryRegisterWithRefinedErrors D T) (n : ℕ) (W₀ : CompactCarrier.{0})
    [ConnectedSpace W₀.Carrier] (g₀ : SmoothRiemannianMetric W₀.model W₀.Carrier)
    (B₀ : NearlyCuspidalBoundary W₀ g₀ K (boundaryCounterexampleRatio D.δStar (n + 1)))
    (εr Λz δ : ℝ)
    (h : BoundaryCollarCompletion W₀ g₀ K A (boundaryCounterexampleRatio D.δStar (n + 1)) B₀
      ((n + 1 : ℕ) : ℝ) R.later.scale.Λ R.later.scale.w (closedBetaByDimension R.later.split.β₁ R.later.excl)
      R.later.excl.Δ R.later.err.co.qs R.later.err.co.qe R.later.err.bd.μ R.later.split.b
      R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
      R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀
      R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz R.cuspQuality
      R.cuspQuality) :
    ∃ P : BoundaryCollarWithProductOrSeparation W₀ g₀ K A (boundaryCounterexampleRatio D.δStar (n + 1))
        (cuspTolerance (closedBetaByDimension R.later.split.β₁ R.later.excl 1) R.cuspQuality
          R.cuspQuality),
      P.cusp = B₀ ∧
      BoundaryCollarCompletionResidual W₀ g₀ K A (boundaryCounterexampleRatio D.δStar (n + 1))
        ((n + 1 : ℕ) : ℝ) R.later.scale.Λ R.later.scale.w (closedBetaByDimension R.later.split.β₁ R.later.excl)
        R.later.excl.Δ R.later.err.co.qs R.later.err.co.qe R.later.err.bd.μ R.later.split.b
        R.later.err.s R.later.err.wk.b' R.later.err.wk.s' R.later.err.co.ε R.later.circle.γc
        R.later.circle.βc R.later.Lmax R.later.err.bd.τ R.later.circle.γ δ εr R.later.err.co.e₀
        R.later.split.T₀ R.later.split.V R.later.err.co.ve R.later.err.co.ζ Λz R.cuspQuality
        R.cuspQuality P :=
  boundaryCollarCompletion_iff_residual.mp h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
