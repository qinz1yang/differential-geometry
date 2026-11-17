module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.BaseMorse
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Topology.Morse.RegularLevel.Bicollar
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.GDelta.MetrizableSpace
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Separation.GDelta
import all Mathlib.Topology.Separation.Regular

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set Metric Function Bundle
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

private theorem eq_affine_of_hasDerivAt {φ : ℝ → ℝ} {K : NNReal} (hφ : LipschitzWith K φ)
    {ℓ r κ : ℝ} (hκ : 0 < κ) (hφ1 : ∀ y, |y - ℓ| < r → φ y = κ) {h : ℝ → ℝ}
    (hh : ∀ s, HasDerivAt h (φ (h s)) s) (h0 : |h 0 - ℓ| < r) {s : ℝ}
    (hs : |h 0 + κ * s - ℓ| < r) : h s = h 0 + κ * s :=
  DifferentialGeometry.Analysis.ODE.eq_affine_of_hasDerivAt_of_eventually_eq
    (φ := φ) (h := h) (K := K) (l := ℓ) (r := r) (κ := κ)
    hφ hκ hφ1 hh h0 hs

namespace BaseMorseData

variable {B : CompactSurface.{u}}

theorem mfderiv_ne_zero_of_near_level (D : BaseMorseData B) (i : Fin (D.m + 1)) {x : B.Carrier}
    (hx : |D.f x - D.level i| < 2 * D.κ) :
    mfderiv (SurfaceModel.model B.kind) 𝓘(ℝ, ℝ) D.f x ≠ 0 := by
  intro hz
  have hu := D.field_unit i x hx
  rw [hz] at hu
  have h01 : (0 : ℝ) = 1 := hu
  norm_num at h01

theorem isInteriorPoint_of_near_level (D : BaseMorseData B) (i : Fin (D.m + 1)) {x : B.Carrier}
    (hx : |D.f x - D.level i| < 2 * D.κ) : (SurfaceModel.model B.kind).IsInteriorPoint x := by
  have h0 : D.level 0 ≤ D.level i := D.level_strictMono.monotone (Fin.zero_le i)
  exact D.isInteriorPoint_of_pos (by linarith [(abs_lt.mp hx).1, D.two_κ_lt_level])

theorem exists_levelBicollar (D : BaseMorseData B) (i : Fin (D.m + 1)) {x₀ : B.Carrier}
    (hx₀ : D.f x₀ = D.level i) :
    ∃ c : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (SurfaceModel.model B.kind) (Circle × ℝ)
        B.Carrier ∞,
      c.source = {p | -1 < p.2 ∧ p.2 < 1} ∧
      range (fun t => c (t, 0)) = connectedComponentIn (D.f ⁻¹' {D.level i}) x₀ ∧
      (∀ t s, -1 < s → s < 1 → D.f (c (t, s)) = D.level i + D.κ * s) ∧
      ∀ t, IsMIntegralCurveOn (fun s => c (t, s)) (fun x => D.κ • D.field x) (Ioo (-1) 1) := by
  classical
  have hcompact : IsCompact (D.f ⁻¹' {D.level i}) :=
    (isClosed_singleton.preimage D.smooth.continuous).isCompact
  have hint : ∀ x, |D.f x - D.level i| ≤ 2 * D.κ →
      (SurfaceModel.model B.kind).IsInteriorPoint x := by
    intro x hx
    apply D.isInteriorPoint_of_pos
    have hx1 := (abs_le.mp hx).1
    have h2κ : 2 * D.κ < D.level 0 := D.two_κ_lt_level
    have hlev : D.level 0 ≤ D.level i := D.level_strictMono.monotone (Fin.zero_le i)
    linarith
  exact DifferentialGeometry.Topology.Morse.exists_level_bicollar
    (f := D.f) (l := D.level i) (κ := D.κ) (x₀ := x₀) (X := D.field)
    D.smooth D.κ_pos hcompact hint
    (fun x hx => D.mfderiv_ne_zero_of_near_level i (by
      rw [hx, sub_self, abs_zero]
      linarith [D.κ_pos]))
    hx₀ D.field_smooth (fun x hx => D.field_unit i x hx)

end BaseMorseData

end DifferentialGeometry.Topology.ThreeManifold.Seifert
