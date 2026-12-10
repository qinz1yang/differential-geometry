module

public import DifferentialGeometry.Analysis.Elliptic.Regularity.DiffChart.TwiceDifferentiated.DerivedData
public import DifferentialGeometry.Analysis.Sobolev.Euclidean.IteratedSobolevSpace.IteratedWeakPartial
public import DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.RightHandSide.Differentiated.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Countable.Defs
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Elliptic

open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [CompactSpace M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] in
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma fin_initial_cons
    {a : Fin (Module.finrank ℝ E)} {m : ℕ}
    (dirs : Fin (m + 1) → Fin (Module.finrank ℝ E)) :
    Fin.init (Fin.cons a dirs : Fin (m + 2) → Fin (Module.finrank ℝ E)) =
      Fin.cons a (Fin.init dirs) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp [Fin.init]
  · intro k
    simp [Fin.init, Fin.cons_succ]

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_eq_iterWeakPartial
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∀ (m : ℕ) (dirs : Fin m → Fin (Module.finrank ℝ E)),
      RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m dirs =
        iterWeakPartial 2 m dirs
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
          (chartTargetEuclid (I := I) (M := M) α) := by
  intro m
  induction m with
  | zero =>
      intro dirs
      simp [iterWeakPartial_zero]
  | succ m ih =>
      intro dirs
      rw [RightHandSide.Differentiated.eigenvectorChartIteratedPartial_succ]
      rw [ih (Fin.init dirs)]
      rw [show dirs =
          Fin.snoc (Fin.init dirs) (dirs (Fin.last m)) from
        (Fin.snoc_init_self dirs).symm]
      rw [iterWeakPartial_snoc_eq_chosenWeakPartial]
      simp

omit [CompleteSpace E] in
theorem eigenvectorChartIteratedPartial_cons_eq_chosenWeakPartial_ae
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∀ (m : ℕ) (dirs : Fin m → Fin (Module.finrank ℝ E))
      (a : Fin (Module.finrank ℝ E)),
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 1) 2
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
        (chartTargetEuclid (I := I) (M := M) α) →
      RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ (m + 1) (Fin.cons a dirs)
        =ᵐ[(volume : Measure EuclN).restrict
          (chartTargetEuclid (I := I) (M := M) α)]
      chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
        (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ m dirs)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro m dirs a h_parent
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_bridge := eigenvectorChartIteratedPartial_eq_iterWeakPartial
    (I := I) (M := M) g r s i α P₀
  have h1 : RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
        g r s i α P₀ (m + 1) (Fin.cons a dirs) =ᵐ[volume.restrict Ω]
      iterWeakPartial 2 (m + 1) (Fin.cons a dirs)
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀) Ω :=
    Filter.EventuallyEq.of_eq (h_bridge (m + 1) (Fin.cons a dirs))
  have h2 : iterWeakPartial 2 (m + 1) (Fin.cons a dirs)
        (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀) Ω
      =ᵐ[volume.restrict Ω]
        chosenWeakPartialOrZero 2 a
          (iterWeakPartial 2 m dirs
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀) Ω) Ω :=
    iterWeakPartial_cons_eq_chosenWeakPartial_ae (d := Module.finrank ℝ E)
      hΩ_open h_parent dirs a
  have h3 : chosenWeakPartialOrZero 2 a
        (iterWeakPartial 2 m dirs
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀) Ω) Ω
      =ᵐ[volume.restrict Ω]
        chosenWeakPartialOrZero 2 a
          (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m dirs) Ω := by
    rw [h_bridge m dirs]
  exact h1.trans (h2.trans h3)

omit [CompleteSpace E] in
private theorem eigenvectorIteratedPartial_memWkp_of_chartH_at_all_indices
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) :
    ∀ (m : ℕ) (j : ℕ) (dirs : Fin j → Fin (Module.finrank ℝ E)),
      (∀ idx_all : Fin j → Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 2
          (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j idx_all)
          (chartTargetEuclid (I := I) (M := M) α)) →
      (∀ idx_next : Fin (j + 1) → Fin (Module.finrank ℝ E),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) (m + 1) 2
          (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (j + 1) idx_next)
          (chartTargetEuclid (I := I) (M := M) α)) →
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
        (d := Module.finrank ℝ E) (m + 2) 2
        (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
          g r s i α P₀ j dirs)
        (chartTargetEuclid (I := I) (M := M) α) := by
  intro m j dirs h_w1p_j h_memWkp_succ
  rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp_succ]
  refine ⟨?_, fun a => ?_⟩
  · have h := h_w1p_j dirs
    rw [DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp.one_iff_memW1p] at h
    exact h
  · have h_succ_eq :
        RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ (j + 1) (Fin.snoc dirs a) =
          chosenWeakPartialOrZero (d := Module.finrank ℝ E) 2 a
            (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
              g r s i α P₀ j dirs)
            (chartTargetEuclid (I := I) (M := M) α) := by
      rw [RightHandSide.Differentiated.eigenvectorChartIteratedPartial_succ]
      have h_last : (Fin.snoc dirs a :
          Fin (j + 1) → Fin (Module.finrank ℝ E)) (Fin.last j) = a :=
        Fin.snoc_last _ _
      have h_initial : Fin.init (Fin.snoc dirs a :
          Fin (j + 1) → Fin (Module.finrank ℝ E)) = dirs := Fin.init_snoc _ _
      rw [h_last, h_initial]
    have h_next := h_memWkp_succ (Fin.snoc dirs a)
    rw [h_succ_eq] at h_next
    exact h_next

omit [CompleteSpace E] in
theorem eigenvectorChartComponent_memWkp_m_plus_two_of_iterated
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : ChartPartial.TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : DifferentialGeometry.Geometry.Coordinates.Tensor.Components.TensorCompIdx (E := E) r s) (m : ℕ)
    (h_intermediate_w1p :
      ∀ (j : ℕ), j ≤ m → ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 1 2
          (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ j idx)
          (chartTargetEuclid (I := I) (M := M) α))
    (h_top_memWkp_two :
      ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
        DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
          (d := Module.finrank ℝ E) 2 2
          (RightHandSide.Differentiated.eigenvectorChartIteratedPartial (I := I) (M := M)
            g r s i α P₀ m idx)
          (chartTargetEuclid (I := I) (M := M) α)) :
    DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp
      (d := Module.finrank ℝ E) (m + 2) 2
      (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀)
      (chartTargetEuclid (I := I) (M := M) α) := by
  classical
  set Ω : Set EuclN := chartTargetEuclid (I := I) (M := M) α with hΩ_def
  have hΩ_open : IsOpen Ω := chartTargetEuclid_isOpen (I := I) (M := M) α
  have h_bridge := eigenvectorChartIteratedPartial_eq_iterWeakPartial
    (I := I) (M := M) g r s i α P₀
  have h1' : ∀ (j : ℕ), j ≤ m →
      ∀ (idx : Fin j → Fin (Module.finrank ℝ E)),
        MemWkp (d := Module.finrank ℝ E) 1 2
          (iterWeakPartial 2 j idx
            (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀) Ω) Ω := by
    intro j hj idx
    rw [← h_bridge j idx]
    exact h_intermediate_w1p j hj idx
  have h2' : ∀ (idx : Fin m → Fin (Module.finrank ℝ E)),
      MemWkp (d := Module.finrank ℝ E) 2 2
        (iterWeakPartial 2 m idx
          (RightHandSide.Chart.eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀) Ω) Ω := by
    intro idx
    rw [← h_bridge m idx]
    exact h_top_memWkp_two idx
  exact memWkp_add_two_of_iterated_partials (d := Module.finrank ℝ E)
    h1' h2'




end DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.IteratedRegularity

end
