import DifferentialGeometry.Analysis.Calculus.DiskTraceApproximation
import DifferentialGeometry.Geometry.Measure.Area.SpanningCompetitors
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension
import DifferentialGeometry.Topology.Manifold.Embedding.CompactRetraction

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.LongTime

theorem exists_contDiff_diskTrace_approx_of_continuous
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℂ → F} (hv : Continuous v)
    (γ : freeLoop F) (hγ : ContDiff ℝ ∞ (fun t : ℝ => γ (t : loopCircle)))
    (htr : ∀ θ, v (diskBoundary θ : ℂ) = γ θ) :
    ∃ u : ℕ → ℂ → F, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j θ, u j (diskBoundary θ : ℂ) = γ θ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖u j z - v z‖ ≤ ε := by
  obtain ⟨q, hqs, hqtr⟩ := exists_contDiff_diskTrace_extension γ hγ
  have hw (j : ℕ) : ∃ w : ℂ → F, ContDiff ℝ ∞ w ∧
      ∀ z, dist (w z) (v z) < 1 / ((j : ℝ) + 1) := by
    obtain ⟨w, hws, hwv, -⟩ := hv.exists_contDiff_approx (⊤ : ℕ∞)
      (ε := fun _ => 1 / ((j : ℝ) + 1)) continuous_const (fun _ => by positivity)
    exact ⟨w, hws, hwv⟩
  choose w hws hwv using hw
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 4)
  have hδ (j : ℕ) : 0 < δ j := by dsimp only [δ]; positivity
  have hδ' (j : ℕ) : δ j < 1 / 2 := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (j : ℝ) + 4) (by norm_num)]
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 3)
    simpa only [δ, Function.comp_def, Nat.cast_add, Nat.cast_ofNat, add_assoc,
      show (3 : ℝ) + 1 = 4 by norm_num] using ht
  have hχ (j : ℕ) := isDiskCollarCutoff_diskCollarCutoff (hδ j) (hδ' j).le
  have hwlim : ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖w j z - v z‖ ≤ ε := by
    intro ε hε
    obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
    refine ⟨J, fun j hj z _ => ?_⟩
    have h1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((J : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1)
    rw [← dist_eq_norm]
    exact ((hwv j z).trans_le h1).le.trans hJ.le
  have hqb : ∀ θ : loopCircle, q ((diskBoundary θ : closedDisk) : ℂ) = γ θ := hqtr
  have hvb : ∀ θ : loopCircle, v ((diskBoundary θ : closedDisk) : ℂ) = γ θ := htr
  refine ⟨diskCollarFamily (fun j => diskCollarCutoff (δ j)) w q, fun j => ?_,
    diskCollarFamily_diskBoundary hχ hqb, ?_⟩
  · exact diskCollarInterpolation_contDiff (hχ j) (hδ' j) (diskCollarCutoff_contDiff _)
      (hws j) hqs.contDiffOn
  · exact tendstoUniformly_diskCollarFamily hv hqs.continuous hvb hqb hwlim hδlim hχ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem exists_smoothDiskExtension_diskTrace_of_continuous {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (q : C(closedDisk, M)) (hq : diskTrace q = γ) {W : Set M} (hW : IsOpen W)
    (hqW : range q ⊆ W) :
    ∃ (v : C(closedDisk, M)) (V : ℂ → M),
      SmoothDiskExtension (E := E) v V ∧ diskTrace v = γ ∧ range v ⊆ W := by
  exact DifferentialGeometry.Geometry.exists_smoothDiskExtension_diskTrace_of_continuous
    hγ q hq hW hqW

theorem spanningDiskCompetitors_nonempty_of_filling
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (hfill : ∃ q : C(closedDisk, M), diskTrace q = γ) :
    (spanningDiskCompetitors g γ).Nonempty := by
  obtain ⟨q, hq⟩ := hfill
  obtain ⟨v, V, hV, hvtr, -⟩ :=
    DifferentialGeometry.Geometry.exists_smoothDiskExtension_diskTrace_of_continuous
      hγ q hq isOpen_univ (subset_univ _)
  exact ⟨v, hvtr, hV.lipschitz g⟩

end DifferentialGeometry.RicciFlow.LongTime
