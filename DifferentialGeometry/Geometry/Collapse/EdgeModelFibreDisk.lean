module

public import DifferentialGeometry.Topology.Manifold.SmoothApproximation.Boundary.AffineInterpolationBundleTrivialization
public import DifferentialGeometry.Geometry.Manifold.Submersion.Criteria
public import DifferentialGeometry.Topology.Manifold.RegularLevel.SublevelDiffeomorph
public import DifferentialGeometry.Topology.Embedding.Lift
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Geometry.Manifold.Sheaf.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Topology.Handle.Manifold
public import DifferentialGeometry.Topology.UniformSpace.Periodic
public import DifferentialGeometry.Topology.Attachment.Basic
public import DifferentialGeometry.Geometry.Metric.Splitting.ProductDistance
public import DifferentialGeometry.Geometry.Collapse.FiniteSurface.SurfaceFactor
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import DifferentialGeometry.Geometry.Metric.Splitting.SurfaceFactor
public import DifferentialGeometry.Geometry.Geodesic.Convergence.FiniteDirectionNeighbourhood
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Analysis.Order.ENatWithTop

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Manifold.RegularLevel DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Manifold.SmoothApproximation

section Cylinder

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}

theorem nonempty_diffeomorph_cylinderFibre_of_embedding [J.Boundaryless] {Z : Type*}
    [TopologicalSpace Z] [ChartedSpace H' Z] [IsManifold J ∞ Z] {d : ℕ} {P : Type*}
    [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace (d + 1)) P]
    (hdim : Module.finrank ℝ (ℝ × F) = d + 1 + Module.finrank ℝ ℝ)
    (U : TopologicalSpace.Opens (ℝ × Z)) {g : Z → ℝ} {Δ e : ℝ}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (fun x : U => (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).1))
    (hB : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (fun x : U => e - (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).2))
    (hreg : ∀ x : U, (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 →
      0 ≤ e - (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).2 →
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
        (fun x : U => (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).1) x))
    (hregb : ∀ x : U, (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 →
      e - (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).2 = 0 →
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
        (fun y : U => ((((y : ℝ × Z).1, Δ * g (y : ℝ × Z).2) : ℝ × ℝ).1,
          e - (((y : ℝ × Z).1, Δ * g (y : ℝ × Z).2) : ℝ × ℝ).2)) x))
    {b : P → Z} (hb : IsSmoothEmbedding (𝓡∂ (d + 1)) J ∞ b)
    (hrange : range b = {z | ((0 : ℝ), z) ∈ U ∧ Δ * g z ≤ e}) :
    letI := regularSublevelChartedSpace hdim hΨ hB hreg hregb
    Nonempty (P ≃ₘ⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯
      {x : U // (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
        0 ≤ e - (((x : ℝ × Z).1, Δ * g (x : ℝ × Z).2) : ℝ × ℝ).2}) := by
  have hmem : ∀ c, ((0 : ℝ), b c) ∈ U ∧ Δ * g (b c) ≤ e := fun c => by
    have h := mem_range_self (f := b) c
    rw [hrange] at h
    exact h
  let σ : P → U := fun c => ⟨((0 : ℝ), b c), (hmem c).1⟩
  have hσ : ContMDiff (𝓡∂ (d + 1)) (𝓘(ℝ, ℝ).prod J) ∞ σ :=
    (ContMDiff.subtypeVal_comp_iff U σ).mp (contMDiff_const.prodMk hb.contMDiff)
  refine DifferentialGeometry.Manifold.RegularLevel.nonempty_diffeomorph_regular_sublevel_of_lift
    hdim hΨ hB hreg hregb hb
    (π := fun x : U => (x : ℝ × Z).2) (contMDiff_snd.comp contMDiff_subtype_val) hσ
    (fun c => ⟨rfl, sub_nonneg.mpr (hmem c).2⟩) (fun c => rfl) ?_
  intro x hx1 hx2
  have hx1' : (x : ℝ × Z).1 = 0 := hx1
  have hx2' : Δ * g (x : ℝ × Z).2 ≤ e := sub_nonneg.mp hx2
  have hz : (x : ℝ × Z).2 ∈ range b := by
    rw [hrange]
    refine ⟨?_, hx2'⟩
    have hxe : (((0 : ℝ), (x : ℝ × Z).2) : ℝ × Z) = (x : ℝ × Z) := Prod.ext hx1'.symm rfl
    rw [hxe]
    exact x.2
  obtain ⟨c, hc⟩ := hz
  exact ⟨c, Subtype.ext (Prod.ext hx1'.symm hc)⟩

def edgeModelCylinder {Z : Type*} [PseudoMetricSpace Z] (z₀ : Z) (Δ : ℝ) :
    TopologicalSpace.Opens (ℝ × Z) :=
  ⟨{p | p.1 ∈ Ioo (-(6 * Δ)) (6 * Δ) ∧ dist p.2 z₀ < 9},
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)⟩

variable {Z : Type*} [MetricSpace Z] [ChartedSpace H' Z]

omit [FiniteDimensional ℝ F] in
variable (J) in
theorem edgeModelCylinder_contMDiff_time (z₀ : Z) (Δ : ℝ) (h : Z → ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (fun x : edgeModelCylinder z₀ Δ => (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1) := by
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (fun x : edgeModelCylinder z₀ Δ => (x : ℝ × Z).1) :=
    contMDiff_fst.comp contMDiff_subtype_val
  exact hf

omit [FiniteDimensional ℝ F] in
theorem edgeModelCylinder_contMDiffAt_height {z₀ : Z} {h : Z → ℝ} {W : Set Z} (hW : IsOpen W)
    (hW9 : closedBall z₀ 9 ⊆ W) (hh : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ h W) {Δ : ℝ}
    (x : edgeModelCylinder z₀ Δ) : ContMDiffAt J 𝓘(ℝ, ℝ) ∞ h (x : ℝ × Z).2 := by
  have hx : (x : ℝ × Z).2 ∈ W := hW9 (mem_closedBall.mpr x.2.2.le)
  exact (hh _ hx).contMDiffAt (hW.mem_nhds hx)

omit [FiniteDimensional ℝ F] in
theorem edgeModelCylinder_contMDiff_height {z₀ : Z} {h : Z → ℝ} {W : Set Z} (hW : IsOpen W)
    (hW9 : closedBall z₀ 9 ⊆ W) (hh : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ h W) (Δ e : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (fun x : edgeModelCylinder z₀ Δ =>
        e - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2) := by
  intro x
  have hhx := edgeModelCylinder_contMDiffAt_height hW hW9 hh x
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod J) J ∞
      (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × Z).2) x :=
    (contMDiff_snd.comp contMDiff_subtype_val).contMDiffAt
  have hl : ContDiff ℝ ∞ (fun s : ℝ => e - Δ * s) :=
    contDiff_const.sub (contDiff_const.mul contDiff_id)
  exact hl.contMDiff.contMDiffAt.comp x (hhx.comp x hs)

omit [FiniteDimensional ℝ F] in
variable (J) in
theorem edgeModelCylinder_regular (z₀ : Z) (Δ e : ℝ) (h : Z → ℝ) :
    ∀ x : edgeModelCylinder z₀ Δ, (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 →
      0 ≤ e - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2 →
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
        (fun x : edgeModelCylinder z₀ Δ =>
          (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1) x) := by
  intro x _ _
  have hd : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × Z).1) x
      ((ContinuousLinearMap.fst ℝ ℝ F).comp (ContinuousLinearMap.id ℝ (ℝ × F))) :=
    (hasMFDerivAt_fst (x : ℝ × Z)).comp x (hasMFDerivAt_subtype_val _ x)
  change Surjective (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
    (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × Z).1) x)
  rw [hd.mfderiv]
  intro y
  exact ⟨((y : ℝ), (0 : F)), rfl⟩

omit [FiniteDimensional ℝ F] in
theorem edgeModelCylinder_contMDiff_map {z₀ : Z} {h : Z → ℝ} {W : Set Z} (hW : IsOpen W)
    (hW9 : closedBall z₀ 9 ⊆ W) (hh : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ h W) (Δ : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun x : edgeModelCylinder z₀ Δ => (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ)) := by
  intro x
  have hhx := edgeModelCylinder_contMDiffAt_height hW hW9 hh x
  have hs : ContMDiffAt (𝓘(ℝ, ℝ).prod J) J ∞
      (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × Z).2) x :=
    (contMDiff_snd.comp contMDiff_subtype_val).contMDiffAt
  have ht : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
      (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × Z).1) x :=
    (contMDiff_fst.comp contMDiff_subtype_val).contMDiffAt
  have hl : ContDiff ℝ ∞ (fun s : ℝ => Δ * s) := contDiff_const.mul contDiff_id
  exact ht.prodMk_space (hl.contMDiff.contMDiffAt.comp x (hhx.comp x hs))

omit [FiniteDimensional ℝ F] in
theorem edgeModelCylinder_regular_boundary {z₀ : Z} {h : Z → ℝ} {W : Set Z} (hW : IsOpen W)
    (hW9 : closedBall z₀ 9 ⊆ W) (hh : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ h W)
    (h4 : ∀ x, dist x z₀ < 9 → h x = 4 → mvfderiv J h x ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∀ x : edgeModelCylinder z₀ Δ, (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 →
      4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2 = 0 →
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
        (fun y : edgeModelCylinder z₀ Δ => ((((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ).1,
          4 * Δ - (((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ).2)) x) := by
  intro x _ hx2
  have hx2' : 4 * Δ - Δ * h (x : ℝ × Z).2 = 0 := hx2
  have hx4 : h (x : ℝ × Z).2 = 4 := by
    have : Δ * (4 - h (x : ℝ × Z).2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hΔ.ne'
    · linarith
  obtain ⟨w, hw⟩ : ∃ w, mvfderiv J h (x : ℝ × Z).2 w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h4 _ x.2.2 hx4 (ContinuousLinearMap.ext hcon)
  have hhx := (edgeModelCylinder_contMDiffAt_height hW hW9 hh x).mdifferentiableAt (by simp)
  have hs : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) J
      (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × Z).2) x
      ((ContinuousLinearMap.snd ℝ ℝ F).comp (ContinuousLinearMap.id ℝ (ℝ × F))) :=
    (hasMFDerivAt_snd (x : ℝ × Z)).comp x (hasMFDerivAt_subtype_val _ x)
  have hf : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun y : edgeModelCylinder z₀ Δ => (y : ℝ × Z).1) x
      ((ContinuousLinearMap.fst ℝ ℝ F).comp (ContinuousLinearMap.id ℝ (ℝ × F))) :=
    (hasMFDerivAt_fst (x : ℝ × Z)).comp x (hasMFDerivAt_subtype_val _ x)
  have hg := (hhx.hasMFDerivAt.comp x hs).const_smul Δ
  have hv : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
      (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ)) x
      (((ContinuousLinearMap.fst ℝ ℝ F).comp (ContinuousLinearMap.id ℝ (ℝ × F))).prod
        (Δ • (mfderiv J 𝓘(ℝ, ℝ) h (x : ℝ × Z).2).comp
          ((ContinuousLinearMap.snd ℝ ℝ F).comp (ContinuousLinearMap.id ℝ (ℝ × F))))) :=
    ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩
  refine DifferentialGeometry.Geometry.Manifold.surjective_mfderiv_fst_sub_snd_of_apply
    (e := 4 * Δ) hv ((1 : ℝ), (0 : F))
    ((0 : ℝ), w) ?_
  change 1 * (Δ * mvfderiv J h (x : ℝ × Z).2 w) -
    0 * (Δ * mvfderiv J h (x : ℝ × Z).2 (0 : F)) ≠ 0
  rw [zero_mul, sub_zero, one_mul]
  exact mul_ne_zero hΔ.ne' hw

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem edgeModelCylinder_fibre_closedCell [J.Boundaryless] [IsManifold J ∞ Z]
    (hF : Module.finrank ℝ (ℝ × F) = 1 + 1 + Module.finrank ℝ ℝ)
    {z₀ : Z} {h : Z → ℝ} {W : Set Z} (hW : IsOpen W) (hW9 : closedBall z₀ 9 ⊆ W)
    (hh : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ h W) (h4 : ∀ x, dist x z₀ < 9 → h x = 4 → mvfderiv J h x ≠ 0)
    {b : ClosedCell 2 → Z} (hb : IsSmoothEmbedding (𝓡∂ 2) J ∞ b)
    (hrange : range b = {x | dist x z₀ < 9 ∧ h x ≤ 4}) {Δ : ℝ} (hΔ : 0 < Δ) :
    letI := regularSublevelChartedSpace hF (edgeModelCylinder_contMDiff_time J z₀ Δ h)
      (edgeModelCylinder_contMDiff_height hW hW9 hh Δ (4 * Δ))
      (edgeModelCylinder_regular J z₀ Δ (4 * Δ) h)
      (edgeModelCylinder_regular_boundary hW hW9 hh h4 hΔ)
    Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ {x : edgeModelCylinder z₀ Δ //
        (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
        0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2}) ∧
    CompactSpace {x : edgeModelCylinder z₀ Δ //
        (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
        0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2} ∧
    ConnectedSpace {x : edgeModelCylinder z₀ Δ //
        (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
        0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2} ∧
    ∀ y : {x : edgeModelCylinder z₀ Δ //
        (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1 = 0 ∧
        0 ≤ 4 * Δ - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2},
      (𝓡∂ (1 + 1)).IsBoundaryPoint y ↔ h ((y : edgeModelCylinder z₀ Δ) : ℝ × Z).2 = 4 := by
  let _ := regularSublevelChartedSpace hF (edgeModelCylinder_contMDiff_time J z₀ Δ h)
    (edgeModelCylinder_contMDiff_height hW hW9 hh Δ (4 * Δ))
    (edgeModelCylinder_regular J z₀ Δ (4 * Δ) h)
    (edgeModelCylinder_regular_boundary hW hW9 hh h4 hΔ)
  have hrange' : range b = {z | ((0 : ℝ), z) ∈ edgeModelCylinder z₀ Δ ∧ Δ * h z ≤ 4 * Δ} := by
    rw [hrange]
    ext z
    constructor
    · rintro ⟨hz, h4z⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, hz⟩, by nlinarith⟩
    · rintro ⟨⟨-, hz⟩, h4z⟩
      exact ⟨hz, le_of_mul_le_mul_left (by linarith) hΔ⟩
  obtain ⟨φ⟩ := nonempty_diffeomorph_cylinderFibre_of_embedding hF (edgeModelCylinder z₀ Δ)
    (edgeModelCylinder_contMDiff_time J z₀ Δ h)
    (edgeModelCylinder_contMDiff_height hW hW9 hh Δ (4 * Δ))
    (edgeModelCylinder_regular J z₀ Δ (4 * Δ) h)
    (edgeModelCylinder_regular_boundary hW hW9 hh h4 hΔ) hb hrange'
  have hcell : IsCompact ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [show ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set (EuclideanSpace ℝ (Fin 2))) =
      closedBall 0 1 by
      ext x
      simp]
    exact isCompact_closedBall 0 1
  have _ : CompactSpace (ClosedCell 2) := isCompact_iff_compactSpace.mp hcell
  have _ := closedCellConnectedSpace 2
  refine ⟨⟨φ⟩, φ.toHomeomorph.compactSpace,
    φ.toHomeomorph.surjective.connectedSpace φ.toHomeomorph.continuous, fun y => ?_⟩
  refine (regularSublevel_isBoundaryPoint_iff hF (edgeModelCylinder_contMDiff_time J z₀ Δ h)
    (edgeModelCylinder_contMDiff_height hW hW9 hh Δ (4 * Δ))
    (edgeModelCylinder_regular J z₀ Δ (4 * Δ) h)
    (edgeModelCylinder_regular_boundary hW hW9 hh h4 hΔ)).trans ?_
  change 4 * Δ - Δ * h ((y : edgeModelCylinder z₀ Δ) : ℝ × Z).2 = 0 ↔
    h ((y : edgeModelCylinder z₀ Δ) : ℝ × Z).2 = 4
  constructor
  · intro h0
    have : Δ * (4 - h ((y : edgeModelCylinder z₀ Δ) : ℝ × Z).2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hΔ.ne'
    · linarith
  · intro h0
    rw [h0]
    ring

end Cylinder

section DiskBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {Z : Type} [MetricSpace Z] [ChartedSpace H' Z] [IsManifold J ∞ Z] [LocallyCompactSpace Z]
  [SecondCountableTopology Z]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (ModelProd ℝ H') Y]
  [IsManifold (𝓘(ℝ, ℝ).prod J) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]

attribute [local instance] Handle.closedCellChartedSpaceSucc Handle.closedCellIsManifold

theorem edgeModelCylinder_disk_bundle
    (hF : Module.finrank ℝ (ℝ × F) = 1 + 1 + Module.finrank ℝ ℝ)
    {z₀ : Z} {h : Z → ℝ} {W : Set Z} (hW : IsOpen W) (hW9 : closedBall z₀ 9 ⊆ W)
    (hh : ContMDiffOn J 𝓘(ℝ, ℝ) ∞ h W) (h4 : ∀ x, dist x z₀ < 9 → h x = 4 → mvfderiv J h x ≠ 0)
    {b : ClosedCell 2 → Z} (hb : IsSmoothEmbedding (𝓡∂ 2) J ∞ b)
    (hrange : range b = {x | dist x z₀ < 9 ∧ h x ≤ 4}) {Δ : ℝ} (hΔ : 0 < Δ)
    {r : ℕ} (hr : 3 ≤ r)
    (j : PartialDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (edgeModelCylinder z₀ Δ) Y r)
    (hj : j.source = univ)
    {u : Y → ℝ × ℝ} (hu : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) ∞ u) {β δ : ℝ}
    (hval : ∀ x : edgeModelCylinder z₀ Δ,
      |(u (j x)).1 - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1| ≤ δ ∧
      |(u (j x)).2 - (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2| ≤ δ)
    (hrow : ∀ x : edgeModelCylinder z₀ Δ,
      |(((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1| ≤ β + δ →
      (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2 ≤ 4 * Δ + δ →
      ∃ X : TangentSpace (𝓘(ℝ, ℝ).prod J) x,
        (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
          (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ))
          x X).1 = 1 ∧
        |(mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) (fun z => u (j z)) x X).1 - 1| ≤ 1 / 1000)
    (hpair : ∀ x : edgeModelCylinder z₀ Δ,
      |(((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1| ≤ β + δ →
      |(((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2 - 4 * Δ| ≤ δ →
      ∃ X₁ X₂ : TangentSpace (𝓘(ℝ, ℝ).prod J) x,
        (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
          (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ))
          x X₁).1 = 1 ∧
        (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
          (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ))
          x X₂).1 = 0 ∧
        (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
          (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ))
          x X₁).2 = 0 ∧
        1 / 2 ≤ (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
          (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ))
          x X₂).2 ∧
        |(mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) (fun z => u (j z)) x X₁).1 - 1| ≤ 1 / 1000 ∧
        |(mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) (fun z => u (j z)) x X₂).1| ≤ 1 / 1000 ∧
        |(mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) (fun z => u (j z)) x X₁).2| ≤ 1 / 1000 ∧
        |(mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ) (fun z => u (j z)) x X₂).2 -
          (mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × ℝ)
            (fun y : edgeModelCylinder z₀ Δ => (((y : ℝ × Z).1, Δ * h (y : ℝ × Z).2) : ℝ × ℝ))
            x X₂).2| ≤ 1 / 1000)
    {Q : Set (edgeModelCylinder z₀ Δ)} (hQ : IsCompact Q)
    (hQw : ∀ x : edgeModelCylinder z₀ Δ,
      |(((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).1| ≤ δ →
      (((x : ℝ × Z).1, Δ * h (x : ℝ × Z).2) : ℝ × ℝ).2 ≤ 4 * Δ + δ → x ∈ Q)
    (henc : ∀ y, |(u y).1| < β → (u y).2 ≤ 4 * Δ → y ∈ j.target)
    (hprop : ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo (-β) β →
      IsCompact ((fun y => (u y).1) ⁻¹' K ∩ {y | 0 ≤ 4 * Δ - (u y).2}))
    {a₀ b₀ : ℝ} (ha₀ : -β < a₀) (h0 : (0 : ℝ) ∈ Ioo a₀ b₀) (hb₀ : b₀ < β) :
    letI := regularSublevelChartedSpace (Ψ := fun y : Y => (u y).1)
      (B := fun y => 4 * Δ - (u y).2) hF (contDiff_fst.contMDiff.comp hu)
      ((contDiff_const.sub contDiff_snd).contMDiff.comp hu)
      (fun y hy hB => affineInterp_source_regular (by omega) j hj hu hval hrow henc y
        (by rw [hy]; exact ⟨by linarith [h0.1, h0.2], by linarith [h0.1, h0.2]⟩) hB)
      (fun y hy hB => affineInterp_source_regular_boundary (by omega) j hj hu hval hpair henc y
        (by rw [hy]; exact ⟨by linarith [h0.1, h0.2], by linarith [h0.1, h0.2]⟩) hB)
    let Q₀ : TopologicalSpace.Opens ℝ := ⟨Ioo a₀ b₀, isOpen_Ioo⟩
    Nonempty (ClosedCell 2 ≃ₘ⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯
      {y : Y // (u y).1 = 0 ∧ 0 ≤ 4 * Δ - (u y).2}) ∧
    CompactSpace {y : Y // (u y).1 = 0 ∧ 0 ≤ 4 * Δ - (u y).2} ∧
    ConnectedSpace {y : Y // (u y).1 = 0 ∧ 0 ≤ 4 * Δ - (u y).2} ∧
    (∃ Θ : {y : Y // (u y).1 = 0 ∧ 0 ≤ 4 * Δ - (u y).2} × Q₀ → Y,
      ContMDiff ((𝓡∂ (1 + 1)).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod J) ∞ Θ ∧
      (∀ p, (u (Θ p)).1 = p.2 ∧ 0 ≤ 4 * Δ - (u (Θ p)).2) ∧
      (∀ x, Θ (x, ⟨0, h0⟩) = x) ∧ Injective Θ ∧
      ∃ O : Set Y, IsOpen O ∧ (∀ y, (u y).1 ∈ Ioo a₀ b₀ → 0 ≤ 4 * Δ - (u y).2 → y ∈ O) ∧
        ∃ R : Y → Y, ContMDiffOn (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ R O ∧
          ∀ y (hy : (u y).1 ∈ Ioo a₀ b₀), 0 ≤ 4 * Δ - (u y).2 →
            ∃ hR : (u (R y)).1 = 0 ∧ 0 ≤ 4 * Δ - (u (R y)).2,
              Θ (⟨R y, hR⟩, ⟨(u y).1, hy⟩) = y) ∧
    ∀ y : {y : Y // (u y).1 = 0 ∧ 0 ≤ 4 * Δ - (u y).2},
      (𝓡∂ (1 + 1)).IsBoundaryPoint y ↔ (u y).2 = 4 * Δ := by
  have _ : LocallyCompactSpace (edgeModelCylinder z₀ Δ) :=
    (edgeModelCylinder z₀ Δ).isOpen.locallyCompactSpace
  let _ := regularSublevelChartedSpace hF (edgeModelCylinder_contMDiff_time J z₀ Δ h)
    (edgeModelCylinder_contMDiff_height hW hW9 hh Δ (4 * Δ))
    (edgeModelCylinder_regular J z₀ Δ (4 * Δ) h)
    (edgeModelCylinder_regular_boundary hW hW9 hh h4 hΔ)
  have hβ0 : (0 : ℝ) ∈ Ioo (-β) β :=
    ⟨lt_trans ha₀ h0.1, lt_trans h0.2 hb₀⟩
  let _ := regularSublevelChartedSpace (Ψ := fun y : Y => (u y).1)
    (B := fun y => 4 * Δ - (u y).2) hF (contDiff_fst.contMDiff.comp hu)
    ((contDiff_const.sub contDiff_snd).contMDiff.comp hu)
    (fun y hy hB => affineInterp_source_regular (by omega) j hj hu hval hrow henc y
      (hy.symm ▸ hβ0) hB)
    (fun y hy hB => affineInterp_source_regular_boundary (by omega) j hj hu hval hpair henc y
      (hy.symm ▸ hβ0) hB)
  obtain ⟨⟨e₀⟩, hΘ, hbd⟩ := affineInterp_disk_bundle hr hF j hj
    (edgeModelCylinder_contMDiff_map hW hW9 hh Δ) hu hval hrow hpair hQ hQw henc hprop ha₀ h0 hb₀
  obtain ⟨⟨e₁⟩, -, -, -⟩ := edgeModelCylinder_fibre_closedCell hF hW hW9 hh h4 hb hrange hΔ
  let φ := e₁.trans e₀
  have hcell : IsCompact ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [show ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ≤ 1} : Set (EuclideanSpace ℝ (Fin 2))) =
      closedBall 0 1 by
      ext x
      simp]
    exact isCompact_closedBall 0 1
  have _ : CompactSpace (ClosedCell 2) := isCompact_iff_compactSpace.mp hcell
  have _ := closedCellConnectedSpace 2
  exact ⟨⟨φ⟩, φ.toHomeomorph.compactSpace,
    φ.toHomeomorph.surjective.connectedSpace φ.toHomeomorph.continuous, hΘ, hbd⟩

end DiskBundle

end DifferentialGeometry.Geometry.Collapse

section VerticalDirection

open Bundle Set Filter WithLp Manifold Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Geometry.Metric.Splitting
open DifferentialGeometry.Geometry.Geodesic.Convergence

attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "P" => Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - Module.finrank ℝ ℝ) → ℝ

theorem exists_edgeCylinderProductChart_vertical {N W S : Type} [MetricSpace N] [ChartedSpace E3 N]
    [IsManifold 𝓘(ℝ, E3) ∞ N] [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ, E3) x)]
    [IsRiemannianManifold 𝓘(ℝ, E3) N] [CompleteSpace N] [ConnectedSpace N] [MetricSpace W]
    [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S] {k : ℕ}
    (G : ContMDiffRiemannianMetric 𝓘(ℝ, E3) (((k : ℕ∞) : ℕ∞ω) + 1) E3
      (TangentSpace 𝓘(ℝ, E3) : N → Type _))
    (hk : 2 ≤ (k : ℕ∞))
    (hnorm : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E3) x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (G.inner x v v)))
    (hsec : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E3) x), 0 ≤ G.sectionalCurvature x v w)
    (e : N ≃ᵢ WithLp 2 (ℝ × W)) :
    letI := splittingFactorChartedSpace G hk hnorm e
    letI := splittingFactor_isManifold_one G hk hnorm e
    ∀ (φ : S ≃ₜ {x : N // (e x).fst = 0}),
      ContMDiff (𝓡 2) 𝓘(ℝ, P) ((k + 2 : ℕ) : ℕ∞ω) φ →
      ContMDiff 𝓘(ℝ, P) (𝓡 2) ((k + 2 : ℕ) : ℕ∞ω) φ.symm →
      ∀ {n : ℕ∞ω} (κ : ContMDiffRiemannianMetric (𝓡 2) n E2 (TangentSpace (𝓡 2) : S → Type _)),
      (∀ (x : S) (v w : TangentSpace (𝓡 2) x),
        κ.inner x v w = (inducedMetric G hk hnorm e).inner (φ x)
          (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x v) (mfderiv (𝓡 2) 𝓘(ℝ, P) φ x w)) →
      ∃ Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N ((k + 2 : ℕ) : ℕ∞ω),
        (∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, (e (φ p.2 : N)).snd)) ∧
        (∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
          G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
            (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2) ∧
        ∀ (p : ℝ × S) (ℓ : ℝ), 0 < ℓ →
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p ((1 : ℝ), (0 : E2)) ∈
            G.finiteMinimizingDirectionsTo
              {e.symm (WithLp.toLp 2 ((e (Θ p)).fst + ℓ, (e (Θ p)).snd))} (Θ p) := by
  let _ := splittingFactorChartedSpace G hk hnorm e
  let _ := splittingFactor_isManifold_one G hk hnorm e
  intro φ hφ hφs n κ hκ
  rcases surfaceFactor_of_exactSplitting_noncompact G hk hnorm hsec e with
    ⟨-, -, -, -, -, -, hΨ, hΨs, hpullΨ⟩
  set Ψ := splittingProductDiffeomorph G hk hnorm e with hΨdef
  have hn : (((k : ℕ∞) : ℕ∞ω) + 2) = ((k + 2 : ℕ) : ℕ∞ω) :=
    DifferentialGeometry.Analysis.withTop_natCast_add_two k
  replace hΨ := hΨ.of_le hn.symm.le
  replace hΨs := hΨs.of_le hn.symm.le
  let Θ : Diffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (ℝ × S) N ((k + 2 : ℕ) : ℕ∞ω) :=
    { toEquiv := (Equiv.prodCongr (Equiv.refl ℝ) φ.toEquiv).trans Ψ.toEquiv
      contMDiff_toFun := hΨ.comp (contMDiff_fst.prodMk (hφ.comp contMDiff_snd))
      contMDiff_invFun := (contMDiff_fst.comp hΨs).prodMk (hφs.comp (contMDiff_snd.comp hΨs)) }
  have hΘ : ∀ p : ℝ × S, Θ p = Ψ (p.1, φ p.2) := fun _ => rfl
  clear_value Θ
  have he : ∀ p : ℝ × S, e (Θ p) = WithLp.toLp 2 (p.1, (e (φ p.2 : N)).snd) := by
    intro p
    rw [hΘ, hΨdef, DifferentialGeometry.Geometry.Metric.Approximation.splittingProductDiffeomorph_apply, splittingFactorProductEquiv_apply,
      IsometryEquiv.apply_symm_apply]
    rfl
  have hk1 : ((k + 2 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  have hD : ∀ (p : ℝ × S) (u : ℝ × E2), mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p u =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) Ψ (p.1, φ p.2)
        ((u.1, mfderiv (𝓡 2) 𝓘(ℝ, P) φ p.2 u.2) : ℝ × P) := by
    intro p u
    have hφd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, P) φ p.2 := (hφ p.2).mdifferentiableAt hk1
    have hΨd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) Ψ (p.1, φ p.2) :=
      (hΨ (p.1, φ p.2)).mdifferentiableAt hk1
    have hpr : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P))
        (fun q : ℝ × S => (q.1, φ q.2)) p
        ((ContinuousLinearMap.fst ℝ ℝ E2).prod
          ((mfderiv (𝓡 2) 𝓘(ℝ, P) φ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E2))) :=
      (hasMFDerivAt_fst p).prodMk (hφd.hasMFDerivAt.comp p (hasMFDerivAt_snd p))
    have hcomp := hΨd.hasMFDerivAt.comp p hpr
    have hmf : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) (fun q : ℝ × S => Ψ (q.1, φ q.2)) p =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, P)) 𝓘(ℝ, E3) Ψ (p.1, φ p.2)).comp
          ((ContinuousLinearMap.fst ℝ ℝ E2).prod
            ((mfderiv (𝓡 2) 𝓘(ℝ, P) φ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E2))) :=
      hcomp.mfderiv
    have hΘfun : (Θ : ℝ × S → N) = fun q : ℝ × S => Ψ (q.1, φ q.2) := funext hΘ
    rw [hΘfun, hmf]
    rfl
  have hpull : ∀ (p : ℝ × S) (v w : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p),
      G.inner (Θ p) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p v)
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p w) = v.1 * w.1 + κ.inner p.2 v.2 w.2 := by
    intro p v w
    rw [hD p v, hD p w, hΘ]
    refine (hpullΨ (p.1, φ p.2) _ _).trans ?_
    rw [← hκ p.2 v.2 w.2]
    dsimp only
    rw [RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨Θ, he, hpull, fun p ℓ hℓ => ⟨?_, ?_⟩⟩
  · rw [hpull p ((1 : ℝ), (0 : E2)) ((1 : ℝ), (0 : E2))]
    dsimp only
    have hz : κ.inner p.2 (0 : E2) = 0 := (κ.inner p.2).map_zero
    rw [hz]
    change (1 : ℝ) * 1 + 0 = 1
    norm_num
  · rw [Metric.infDist_singleton, dist_vertical_shift e ℓ (Θ p), abs_of_pos hℓ]
    have hfr : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) Θ p ((1 : ℝ), (0 : E2)) =
        splittingFrame G e (Ψ (p.1, φ p.2)) (1 : ℝ) := by
      rw [hD p ((1 : ℝ), (0 : E2))]
      have h0 : mfderiv (𝓡 2) 𝓘(ℝ, P) φ p.2 (0 : E2) = 0 :=
        (mfderiv (𝓡 2) 𝓘(ℝ, P) φ p.2).map_zero
      dsimp only
      rw [h0]
      exact DifferentialGeometry.Geometry.Metric.Approximation.mfderiv_splittingProductDiffeomorph_fst G hk hnorm e (p.1, φ p.2) (1 : ℝ)
    rw [hfr, hΘ, ← DifferentialGeometry.Geometry.Metric.Approximation.splittingProductDiffeomorph_vertical G hk hnorm e (p.1, φ p.2) (1 : ℝ) ℓ]
    apply Set.mem_singleton_iff.mpr
    apply e.injective
    rw [e.apply_symm_apply, hΨdef, DifferentialGeometry.Geometry.Metric.Approximation.splittingProductDiffeomorph_apply,
      DifferentialGeometry.Geometry.Metric.Approximation.splittingProductDiffeomorph_apply, splittingFactorProductEquiv_apply,
      splittingFactorProductEquiv_apply, e.apply_symm_apply, e.apply_symm_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, smul_eq_mul, mul_one]

end DifferentialGeometry.Geometry.Collapse

end VerticalDirection
