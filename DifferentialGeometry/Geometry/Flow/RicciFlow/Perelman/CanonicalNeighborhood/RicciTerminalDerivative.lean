module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Equation.Lichnerowicz
public import DifferentialGeometry.Analysis.Calculus.DerivativeTest

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

local instance ricciTerminalC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem ricciPair_hasDerivWithinAt_terminal_of_rhsContinuous
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (x : M) (v w : TangentSpace I x)
    (hrhs : ContinuousWithinAt (fun s => ricciPairRHS S s x v w) (Set.Iio b) b) :
    HasDerivWithinAt (fun s => S.ricci s x (vec2 v w))
      (ricciPairRHS S b x v w) (Set.Iic b) b := by
  have hint (t : ℝ) (ht : t ∈ Set.Ioo a b) :
      HasDerivAt (fun s => S.ricci s x (vec2 v w)) (ricciPairRHS S t x v w) t :=
    (ricciPairCoord S hS x ⟨t, hreg ht⟩ v w).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht)
        (Set.Ioo_subset_Icc_self.trans hslab))
  have hcont : ContinuousOn (fun s => S.ricci s x (vec2 v w)) D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.ricciCont.eval_continuous (P := {s : ℝ // s ∈ D.carrier})
      (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
      (fun s => s.2) continuous_const (v := fun i _ => vec2 v w i)
      (fun _ => continuous_const)
  refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Set.Ioo a b)
    (fun t ht => (hint t ht).differentiableAt.differentiableWithinAt)
    ((hcont b (hslab ⟨hab.le, le_rfl⟩)).mono
      (Set.Ioo_subset_Icc_self.trans hslab)) (Ioo_mem_nhdsLT hab) ?_
  exact hrhs.tendsto.congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hab) fun t ht => (hint t ht).deriv).symm

theorem ricciPair_terminal_nonpos_of_nonnegative_of_rhsContinuous
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hslab : Set.Icc a b ⊆ D.carrier) (hreg : Set.Ioo a b ⊆ D.regular)
    (x : M) (v : TangentSpace I x)
    (hrhs : ContinuousWithinAt (fun s => ricciPairRHS S s x v v) (Set.Iio b) b)
    (hnonneg : ∀ s ∈ Set.Icc a b, 0 ≤ S.ricci s x (vec2 v v))
    (hzero : S.ricci b x (vec2 v v) = 0) :
    ricciPairRHS S b x v v ≤ 0 := by
  have hcontD : ContinuousOn (fun s => S.ricci s x (vec2 v v)) D.carrier := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hS.ricciCont.eval_continuous (P := {s : ℝ // s ∈ D.carrier})
      (τ := Subtype.val) (b := fun _ => x) continuous_subtype_val
      (fun s => s.2) continuous_const (v := fun i _ => vec2 v v i)
      (fun _ => continuous_const)
  have hcont : ContinuousOn (fun s => S.ricci s x (vec2 v v)) (Set.Icc a b) :=
    hcontD.mono hslab
  have hderiv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt (fun s => S.ricci s x (vec2 v v)) (ricciPairRHS S t x v v) t := by
    intro t ht
    exact (ricciPairCoord S hS x ⟨t, hreg ht⟩ v v).hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) (Set.Ioo_subset_Icc_self.trans hslab))
  exact DifferentialGeometry.Analysis.hasDerivWithinAt_nonpos_of_nonnegative_of_eq_zero
    hab hcont hderiv hrhs.tendsto hnonneg hzero
end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
