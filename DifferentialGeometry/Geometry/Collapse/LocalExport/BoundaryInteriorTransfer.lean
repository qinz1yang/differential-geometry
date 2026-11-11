module

public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryInteriorCompletion
public import DifferentialGeometry.Geometry.Collapse.NormalizedCenterData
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
import all Mathlib.Data.FunLike.Basic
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

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold Bundle
open scoped ContDiff Manifold Topology ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

section OpenIsometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space N] [T2Space M] in
theorem restrict_isometric (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hS : IsOpen S)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w)) :
    ∀ x ∈ (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS).source,
      ∀ v w : TangentSpace I x,
        g₁.inner x v w = h₁.inner (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS x)
          (mfderiv I J (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS) x v)
          (mfderiv I J (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS) x w) :=
  fun x hx v w => hiso x hx.2 v w

theorem sectionalBoundedBelowAt_iff_of_isometricOnOpen (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hS : IsOpen S) (hSs : S ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {x : N} (hx : x ∈ S) {κ : ℝ} :
    SectionalBoundedBelowAt g₁ x κ ↔ SectionalBoundedBelowAt h₁ (Φ x) κ :=
  sectionalBoundedBelowAt_iff_of_isometricOn g₁ h₁
    (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS)
    (restrict_isometric g₁ h₁ Φ hS hiso) ⟨hSs hx, hx⟩

omit [FiniteDimensional ℝ F] in
theorem image_riemannianBallOf_of_isometricOnOpen [CompactSpace N]
    (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hSs : S ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {p : N} {r : ℝ} (hball : riemannianBallOf g₁ p r ⊆ S) :
    Φ '' riemannianBallOf g₁ p r = riemannianBallOf h₁ (Φ p) r :=
  DifferentialGeometry.Geometry.image_riemannianBallOf_eq_of_isometricOn g₁ h₁ Φ (hball.trans hSs)
    (fun x hx v => (hiso x (hball hx) v v).symm)

omit [FiniteDimensional ℝ F] in
theorem riemannianEDistOf_of_isometricOnOpen [CompactSpace N]
    (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hSs : S ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {p : N} {r : ℝ} (hball : riemannianBallOf g₁ p r ⊆ S) {x y : N}
    (hx : x ∈ riemannianBallOf g₁ p (r / 4)) (hy : y ∈ riemannianBallOf g₁ p (r / 4)) :
    riemannianEDistOf h₁ (Φ x) (Φ y) = riemannianEDistOf g₁ x y :=
  DifferentialGeometry.Geometry.riemannianEDistOf_map_eq_of_isometricOn g₁ h₁ Φ (hball.trans hSs)
    (fun z hz v => (hiso z (hball hz) v v).symm) hx hy

theorem ballVolume_of_isometricOnOpen [CompactSpace N] [J.Boundaryless]
    [SigmaCompactSpace N] [SigmaCompactSpace M] (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hS : IsOpen S) (hSs : S ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {p : N} {r : ℝ} (hball : riemannianBallOf g₁ p r ⊆ S) :
    ballVolume h₁ (Φ p) r = ballVolume g₁ p r :=
  ballVolume_eq_of_isometricOn g₁ h₁
    (DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ S hS)
    (restrict_isometric g₁ h₁ Φ hS hiso) (fun _ hz => ⟨hSs (hball hz), hball hz⟩)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space N] [T2Space M] in
theorem scaleMetric_isometric (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞) {S : Set N}
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    {c : ℝ} (hc : 0 < c) :
    ∀ x ∈ S, ∀ v w : TangentSpace I x,
      (scaleMetric c hc g₁).inner x v w =
        (scaleMetric c hc h₁).inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w) := by
  intro x hx v w
  rw [scaleMetric_inner, scaleMetric_inner, hiso x hx v w]

theorem curvatureDerivativeNorm_of_isometricOnOpen [SigmaCompactSpace N]
    (g₁ : SmoothRiemannianMetric I N)
    (h₁ : SmoothRiemannianMetric J M) (Φ : PartialDiffeomorph I J N M ∞)
    (S : TopologicalSpace.Opens N) (hSs : (S : Set N) ⊆ Φ.source)
    (hiso : ∀ x ∈ S, ∀ v w : TangentSpace I x,
      g₁.inner x v w = h₁.inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w))
    (k : ℕ) {x : N} (hx : x ∈ S) :
    curvatureDerivativeNorm g₁ k x = curvatureDerivativeNorm h₁ k (Φ x) := by
  have : SigmaCompactSpace S := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I S.isOpen)
  have hf : IsLocalDiffeomorph I J ∞ (fun y : S => Φ y.val) :=
    isLocalDiffeomorph_restrict_open S (fun y => ⟨Φ, hSs y.2, fun _ _ => rfl⟩)
  have hinj : Injective (fun y : S => Φ y.val) := fun a b hab =>
    Subtype.ext (Φ.injOn (hSs a.2) (hSs b.2) hab)
  have hd : ∀ (y : S) (v : TangentSpace I y),
      mfderiv I J (fun y : S => Φ y.val) y v = mfderiv I J Φ y.val v := by
    intro y v
    have hΦd : MDifferentiableAt I J Φ y.val :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds (hSs y.2))).mdifferentiableAt
        (by decide)
    have hval : MDifferentiableAt I I (Subtype.val : S → N) y :=
      ((contMDiff_subtype_val (I := I) (U := S)).contMDiffAt).mdifferentiableAt
        (by decide : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp := mfderiv_comp (I' := I) y hΦd hval
    change mfderiv I J (Φ ∘ Subtype.val) y v = _
    rw [hcomp, ContinuousLinearMap.comp_apply, mfderiv_subtype_val_apply]
  have hmet : ∀ (y : S) (v w : TangentSpace I y),
      (g₁.restrictOpen S).inner y v w =
        h₁.inner ((fun y : S => Φ y.val) y) (mfderiv I J (fun y : S => Φ y.val) y v)
          (mfderiv I J (fun y : S => Φ y.val) y w) := by
    intro y v w
    rw [hd y v, hd y w]
    exact hiso y.val y.2 v w
  have h1 := curvatureDerivativeNorm_of_injective_local_isometry (g₁.restrictOpen S) h₁
    (fun y : S => Φ y.val) hf hinj hmet k ⟨x, hx⟩
  refine Eq.trans ?_ h1
  symm
  apply curvatureDerivativeNorm_restrictOpen

end OpenIsometry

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
    isOpen_lt (continuous_riemannianEDist g x) continuous_const, ?_⟩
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

attribute [local instance] interiorCharted interiorManifold

variable (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
  (g : SmoothRiemannianMetric W.model W.Carrier)
  (ĝ : SmoothRiemannianMetric (𝓡 3) (W.pieceInterior ⊤))

def regionFive : TopologicalSpace.Opens W.Carrier :=
  ⟨{x | ENNReal.ofReal 5 < distanceToBoundary W g x}, isOpen_lt_distanceToBoundary W g 5⟩

theorem completion_isometric_region
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x) :
    have := Seifert.connectedSpace_pieceInterior_top W
    ((regionFive W g : Set W.Carrier) ⊆ (interiorInclusion W).symm.source) ∧
    ∀ x ∈ (regionFive W g : Set W.Carrier), ∀ v w : TangentSpace W.model x,
      g.inner x v w = ĝ.inner ((interiorInclusion W).symm x)
        (mfderiv W.model (𝓡 3) (interiorInclusion W).symm x v)
        (mfderiv W.model (𝓡 3) (interiorInclusion W).symm x w) := by
  have := Seifert.connectedSpace_pieceInterior_top W
  refine ⟨fun x hx => mem_interiorInclusion_target W
    (mem_interior_of_distanceToBoundary_pos W g (lt_of_le_of_lt zero_le hx)),
    fun x hx v w => (interiorInclusion_symm_isometric_of_eq W g ĝ heq hx v w).symm⟩

theorem sectionalBoundedBelowAt_completion_iff
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    {ρ : ℝ} (hρ : 0 < ρ) (x : W.pieceInterior ⊤)
    (hx : ENNReal.ofReal 5 < distanceToBoundary W g x) (κ : ℝ) :
    (SectionalBoundedBelowAt ĝ x κ ↔ SectionalBoundedBelowAt g x.val κ) ∧
      (SectionalBoundedBelowAt (normalizedCenterMetric ĝ ρ hρ) x κ ↔
        SectionalBoundedBelowAt (normalizedCenterMetric g ρ hρ) x.val κ) := by
  have := Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_region W g ĝ heq
  have hx' : x.val ∈ (regionFive W g : Set W.Carrier) := hx
  have hΦx := interiorInclusion_symm_val W x
  have h1 := sectionalBoundedBelowAt_iff_of_isometricOnOpen g ĝ
    (interiorInclusion W).symm (regionFive W g).isOpen hsrc hiso hx' (κ := κ)
  have h2 := sectionalBoundedBelowAt_iff_of_isometricOnOpen (normalizedCenterMetric g ρ hρ)
    (normalizedCenterMetric ĝ ρ hρ) (interiorInclusion W).symm
    (regionFive W g).isOpen hsrc
    (scaleMetric_isometric g ĝ _ hiso (inv_pos.mpr (sq_pos_of_pos hρ))) hx' (κ := κ)
  rw [hΦx] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem curvatureDerivativeNorm_completion_eq
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    {ρ : ℝ} (hρ : 0 < ρ) (x : W.pieceInterior ⊤)
    (hx : ENNReal.ofReal 5 < distanceToBoundary W g x) (k : ℕ) :
    curvatureDerivativeNorm ĝ k x = curvatureDerivativeNorm g k x.val ∧
      curvatureDerivativeNorm (normalizedCenterMetric ĝ ρ hρ) k x =
        curvatureDerivativeNorm (normalizedCenterMetric g ρ hρ) k x.val := by
  have := Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_region W g ĝ heq
  have hx' : x.val ∈ (regionFive W g : Set W.Carrier) := hx
  have hΦx := interiorInclusion_symm_val W x
  have h1 := curvatureDerivativeNorm_of_isometricOnOpen g ĝ
    (interiorInclusion W).symm (regionFive W g) hsrc hiso k hx'
  have h2 := curvatureDerivativeNorm_of_isometricOnOpen (normalizedCenterMetric g ρ hρ)
    (normalizedCenterMetric ĝ ρ hρ) (interiorInclusion W).symm (regionFive W g) hsrc
    (scaleMetric_isometric g ĝ _ hiso (inv_pos.mpr (sq_pos_of_pos hρ))) k hx'
  rw [hΦx] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

theorem ballVolume_completion_eq
    (heq : ∀ x : W.pieceInterior ⊤, ENNReal.ofReal 5 ≤ distanceToBoundary W g x →
      ĝ.inner x = (pieceInteriorMetric W g ⊤).inner x)
    {ρ : ℝ} (hρ : 0 < ρ) (q : W.pieceInterior ⊤) {r : ℝ} (hr : 0 ≤ r)
    (hq : ENNReal.ofReal (r * ρ + 5) ≤ distanceToBoundary W g q) :
    ballVolume ĝ q (r * ρ) = ballVolume g q.val (r * ρ) ∧
      ballVolume (normalizedCenterMetric ĝ ρ hρ) q r =
        ballVolume (normalizedCenterMetric g ρ hρ) q.val r := by
  have := Seifert.connectedSpace_pieceInterior_top W
  obtain ⟨hsrc, hiso⟩ := completion_isometric_region W g ĝ heq
  have hΦx := interiorInclusion_symm_val W q
  have hball : riemannianBallOf g q.val (r * ρ) ⊆ (regionFive W g : Set W.Carrier) :=
    riemannianBallOf_subset_lt_distanceToBoundary W g (mul_nonneg hr hρ.le)
      (by norm_num) hq
  have hballN : riemannianBallOf (normalizedCenterMetric g ρ hρ) q.val r ⊆
      (regionFive W g : Set W.Carrier) := by
    rw [normalizedCenterMetric_ball]
    exact hball
  have h1 := ballVolume_of_isometricOnOpen g ĝ (interiorInclusion W).symm
    (regionFive W g).isOpen hsrc hiso hball
  have h2 := ballVolume_of_isometricOnOpen (normalizedCenterMetric g ρ hρ)
    (normalizedCenterMetric ĝ ρ hρ) (interiorInclusion W).symm
    (regionFive W g).isOpen hsrc
    (scaleMetric_isometric g ĝ _ hiso (inv_pos.mpr (sq_pos_of_pos hρ))) hballN
  rw [hΦx] at h1 h2
  exact ⟨h1, h2⟩

end Completion

end DifferentialGeometry.Geometry.Collapse
