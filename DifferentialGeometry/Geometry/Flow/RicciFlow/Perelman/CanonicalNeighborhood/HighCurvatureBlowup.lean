module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.AncientExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelLimit

public section

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

universe u

section

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)]

theorem exists_high_curvature_model_approximations
    {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ (x : ℕ → M) (t : ℕ → ℝ),
      (∀ i, t i ∈ Ico 0 T) →
      Tendsto (fun i => S.scalar (t i) (x i)) atTop atTop →
      ∀ epsilon : ℕ → ℝ, (∀ i, epsilon i ∈ Ioo (0 : ℝ) 1) →
        ∃ phi : ℕ → ℕ, StrictMono phi ∧
          ∀ i, OrientedWitness S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) o (epsilon i) kappa (x (phi i)) (t (phi i)) := by
  classical
  obtain ⟨kappa, hkappa, hmodels⟩ := closed_flow_models hT S hS o
  refine ⟨kappa, hkappa, ?_⟩
  intro x t ht hscalar epsilon hepsilon
  have heventually : ∀ n, ∃ N, ∀ i ≥ N,
      OrientedWitness S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) o (epsilon n) kappa (x i) (t i) := by
    intro n
    obtain ⟨Q, _hQ, hQmodels⟩ := hmodels (epsilon n) (hepsilon n).1 (hepsilon n).2
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hscalar.eventually_ge_atTop Q)
    exact ⟨N, fun i hi => hQmodels (x i) (t i) (ht i) (hN i hi)⟩
  choose N hN using heventually
  let phi : ℕ → ℕ := Nat.rec (N 0) (fun n j => max (j + 1) (N (n + 1)))
  have hphi : StrictMono phi := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self (phi n)).trans_le (le_max_left _ _)
  have hge : ∀ n, N n ≤ phi n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  exact ⟨phi, hphi, fun n => hN n (phi n) (hge n)⟩

end

section

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem arbitrary_high_curvature_blowup [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)] {T : ℝ} (hT : 0 < T)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M))
    (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT)) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) :
    ∃ kappa : ℝ, 0 < kappa ∧ ∀ (x : ℕ → M) (t : ℕ → ℝ),
      (∀ i, t i ∈ Set.Ico 0 T) →
      Filter.Tendsto (fun i => S.scalar (t i) (x i)) Filter.atTop Filter.atTop →
        Nonempty (BlowupLimit S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) o kappa x t) := by
  classical
  obtain ⟨kappa, hkappa, hmodels⟩ := exists_high_curvature_model_approximations hT S hS o
  refine ⟨kappa, hkappa, ?_⟩
  intro x t ht hscalar
  let epsilon : ℕ → ℝ := fun n => ((n : ℝ) + 2)⁻¹
  have hepsilon : ∀ n, epsilon n ∈ Ioo (0 : ℝ) 1 := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ⟨inv_pos.mpr hn, (inv_lt_one₀ hn).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hepszero : Tendsto epsilon atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  obtain ⟨phi, hphi, hW⟩ := hmodels x t ht hscalar epsilon hepsilon
  let W : ∀ i, WindowedModelWitness (epsilon i) kappa S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT) (x (phi i)) (t (phi i)) :=
    fun i => (hW i).choose
  have hregular : interior (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).carrier ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT).regular := by
    simp only [Analysis.TimeInterval.RealTimeInterval.closedOpen, interior_Ico]
    exact subset_rfl
  obtain ⟨L⟩ := WindowedModelWitness.exists_blowup_limit hS o W hepszero hregular
  exact ⟨L.ofSubsequence phi hphi⟩

end

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
