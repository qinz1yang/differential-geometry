module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormRestriction
public import DifferentialGeometry.Geometry.Measure.BallMetricLocality
public import DifferentialGeometry.Geometry.Metric.Pullback.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Convergence
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
public import DifferentialGeometry.Geometry.Curvature.CurvatureRadius.Balls
public import DifferentialGeometry.Geometry.Metric.LocalAllOrdersScaled
public import DifferentialGeometry.Geometry.Metric.NoncollapseLocalization
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Curvature.Metric.DerivativeNormScaling
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Order.IsLocallyClosed
public import Mathlib.Topology.UniformSpace.Ascoli
public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.CurvatureScaleGeometry
public import DifferentialGeometry.Geometry.Metric.Comparison.IsometricBalls
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.ENNReal.Operations
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Set.BooleanAlgebra
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.Order.Real
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Measure

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

section Region

variable (W : CompactCarrier.{u}) (g : SmoothRiemannianMetric W.model W.Carrier)

theorem isOpen_lt_distanceToBoundary (c : ℝ) :
    IsOpen {x : W.Carrier | ENNReal.ofReal c < distanceToBoundary W g x} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨r, hr0, hcr, hrx⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  have hmax : ENNReal.ofReal (max c 0) = ENNReal.ofReal c := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  have hcr' : max c 0 < r :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right c 0)).mp (hmax ▸ hcr)
  set ε := r - max c 0 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  refine ⟨riemannianBallOf g x ε, fun y hy => ?_,
    isOpen_lt (Distance.continuous_riemannianEDist g x) continuous_const, ?_⟩
  · change ENNReal.ofReal c < distanceToBoundary W g y
    by_contra hle
    push Not at hle
    have hxy : riemannianEDistOf g x y < ENNReal.ofReal ε := hy
    have htri := distanceToBoundary_le_add W g x y
    have hlt : distanceToBoundary W g y + riemannianEDistOf g x y <
        ENNReal.ofReal (max c 0) + ENNReal.ofReal ε := by
      rw [hmax]
      exact ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle)
        hle hxy
    rw [← ENNReal.ofReal_add (le_max_right c 0) hεpos.le, hε, add_sub_cancel] at hlt
    exact (lt_irrefl _) ((hrx.trans_le htri).trans hlt)
  · change riemannianEDistOf g x x < ENNReal.ofReal ε
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hεpos

theorem riemannianBallOf_subset_lt_distanceToBoundary {p : W.Carrier} {r c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hp : ENNReal.ofReal (r + c) ≤ distanceToBoundary W g p) :
    riemannianBallOf g p r ⊆ {x | ENNReal.ofReal c < distanceToBoundary W g x} := by
  intro x hx
  change ENNReal.ofReal c < distanceToBoundary W g x
  by_contra hle
  push Not at hle
  have hpx : riemannianEDistOf g p x < ENNReal.ofReal r := hx
  have htri := distanceToBoundary_le_add W g p x
  have hlt : distanceToBoundary W g x + riemannianEDistOf g p x <
      ENNReal.ofReal c + ENNReal.ofReal r :=
    ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle) hle hpx
  rw [← ENNReal.ofReal_add hc hr, add_comm c r] at hlt
  exact (lt_irrefl _) ((hp.trans htri).trans_lt hlt)

end Region

section Completion

attribute [local instance] DifferentialGeometry.Geometry.Boundary.interiorCharted DifferentialGeometry.Geometry.Boundary.interiorManifold

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

def regionFive : TopologicalSpace.Opens W.Carrier :=
  ⟨{x | ENNReal.ofReal 5 < distanceToBoundary W g x}, isOpen_lt_distanceToBoundary W g 5⟩

theorem completion_isometric_region
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x) :
    have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
    ((regionFive W g : Set W.Carrier) ⊆ (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm.source) ∧
    ∀ x ∈ (regionFive W g : Set W.Carrier), ∀ v w : TangentSpace W.model x,
      g.inner x v w = ĝ.inner ((DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x)
        (mfderiv W.model (𝓡 3) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x v)
        (mfderiv W.model (𝓡 3) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm x w) := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  refine ⟨fun x hx => DifferentialGeometry.Geometry.Boundary.mem_interiorInclusion_target W
    (mem_interior_of_distanceToBoundary_pos W g (lt_of_le_of_lt zero_le hx)),
    fun x hx v w => (DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_isometric_of_eq W g ĝ heq hx v w).symm⟩

theorem sectionalBoundedBelowAt_completion_iff
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    {ρ : ℝ} (hρ : 0 < ρ) (x : W.pieceInterior ⊤)
    (hx : ENNReal.ofReal 5 < distanceToBoundary W g x) (κ : ℝ) :
    (SectionalBoundedBelowAt ĝ x κ ↔ SectionalBoundedBelowAt g x.val κ) ∧
      (SectionalBoundedBelowAt (normalizedCenterMetric ĝ ρ hρ) x κ ↔
        SectionalBoundedBelowAt (normalizedCenterMetric g ρ hρ) x.val κ) := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_region W g ĝ heq
  have hx' : x.val ∈ (regionFive W g : Set W.Carrier) := hx
  have hΦx := DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W x
  have h1 := Naturality.Pullback.sectionalBoundedBelowAt_iff_of_isometricOnOpen g ĝ
    (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm (regionFive W g).isOpen hsrc hiso hx' (κ := κ)
  have h2 := Naturality.Pullback.sectionalBoundedBelowAt_iff_of_isometricOnOpen (normalizedCenterMetric g ρ hρ)
    (normalizedCenterMetric ĝ ρ hρ) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm
    (regionFive W g).isOpen hsrc
    (scaleMetric_isometricOn g ĝ _ hiso (inv_pos.mpr (sq_pos_of_pos hρ))) hx' (κ := κ)
  rw [hΦx] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem curvatureDerivativeNorm_completion_eq
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    {ρ : ℝ} (hρ : 0 < ρ) (x : W.pieceInterior ⊤)
    (hx : ENNReal.ofReal 5 < distanceToBoundary W g x) (k : ℕ) :
    curvatureDerivativeNorm ĝ k x = curvatureDerivativeNorm g k x.val ∧
      curvatureDerivativeNorm (normalizedCenterMetric ĝ ρ hρ) k x =
        curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k x.val := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_region W g ĝ heq
  have hx' : x.val ∈ (regionFive W g : Set W.Carrier) := hx
  have hΦx := DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W x
  have h1 := curvatureDerivativeNorm_of_isometricOnOpen g ĝ
    (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm (regionFive W g) hsrc hiso k hx'
  have h2 := curvatureDerivativeNorm_of_isometricOnOpen (normalizedCenterMetric g ρ hρ)
    (normalizedCenterMetric ĝ ρ hρ) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm (regionFive W g) hsrc
    (scaleMetric_isometricOn g ĝ _ hiso (inv_pos.mpr (sq_pos_of_pos hρ))) k hx'
  rw [hΦx] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem ballVolume_completion_eq
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (Volume.BishopGromovBoundaryBuffer.pieceInteriorMetric W g ⊤).inner x)
    {ρ : ℝ} (hρ : 0 < ρ) (q : W.pieceInterior ⊤) {r : ℝ} (hr : 0 ≤ r)
    (hq : ENNReal.ofReal (r * ρ + 5) ≤ distanceToBoundary W g q) :
    ballVolume ĝ q (r * ρ) = ballVolume g q.val (r * ρ) ∧
      ballVolume (normalizedCenterMetric ĝ ρ hρ) q r =
        ballVolume (normalizedCenterMetric g ρ hρ) q.val r := by
  have := GraphManifold.Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_region W g ĝ heq
  have hΦx := DifferentialGeometry.Geometry.Boundary.interiorInclusion_symm_val W q
  have hball : riemannianBallOf g q.val (r * ρ) ⊆ (regionFive W g : Set W.Carrier) :=
    riemannianBallOf_subset_lt_distanceToBoundary W g (mul_nonneg hr hρ.le)
      (by norm_num) hq
  have hballN : riemannianBallOf (normalizedCenterMetric g ρ hρ) q.val r ⊆
      (regionFive W g : Set W.Carrier) := by
    rw [normalizedCenterMetric_ball]
    exact hball
  have h1 := ballVolume_of_isometricOnOpen g ĝ (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm
    (regionFive W g).isOpen hsrc hiso hball
  have h2 := ballVolume_of_isometricOnOpen (normalizedCenterMetric g ρ hρ)
    (normalizedCenterMetric ĝ ρ hρ) (DifferentialGeometry.Geometry.Boundary.interiorInclusion W).symm
    (regionFive W g).isOpen hsrc
    (scaleMetric_isometricOn g ĝ _ hiso (inv_pos.mpr (sq_pos_of_pos hρ))) hballN
  rw [hΦx] at h1 h2
  exact ⟨h1, h2⟩

end Completion

end DifferentialGeometry.Geometry.Collapse
