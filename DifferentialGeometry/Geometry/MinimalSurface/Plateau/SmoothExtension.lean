module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.SmoothExtension.Defs
public import DifferentialGeometry.Geometry.Measure.Area.Reparametrization
public import DifferentialGeometry.Geometry.Metric.CompactSourceDerivative
public import DifferentialGeometry.Geometry.Metric.ConvexSourceLipschitz
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
public import DifferentialGeometry.Topology.Manifold.ClosedDiskExtension
public import DifferentialGeometry.Analysis.Calculus.DiskTraceApproximation
public import DifferentialGeometry.Topology.Manifold.Embedding.CompactRetraction

public section

noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap Filter
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ComplexConjugate ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem SmoothDiskExtension.smoothUpToBoundary {u : C(closedDisk, M)} {U : ℂ → M}
    (h : SmoothDiskExtension (E := E) u U) : DiskSmoothUpToBoundary (E := E) u := by
  obtain ⟨heq, N, _, hDN, hU⟩ := h
  apply (hU.mono hDN).congr
  intro z hz
  exact (diskExtension_coe u ⟨z, hz⟩).trans (heq ⟨z, hz⟩).symm

theorem SmoothDiskExtension.comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    {u : C(closedDisk, M)} {U : ℂ → M} (hu : SmoothDiskExtension (E := E) u U)
    (f : C(M, N)) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f) :
    SmoothDiskExtension (E := F) (f.comp u) (f ∘ U) := by
  obtain ⟨heq, s, hs, hDs, hU⟩ := hu
  exact ⟨fun z => congrArg f (heq z), s, hs, hDs, hf.comp_contMDiffOn hU⟩

theorem SmoothDiskExtension.eventuallyEq_diskExtension {u : C(closedDisk, M)} {U : ℂ → M}
    (h : SmoothDiskExtension (E := E) u U) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    U =ᶠ[𝓝 z] diskExtension u := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := h
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  have hwD : w ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hw
  rw [diskExtension_coe u ⟨w, hwD⟩]
  exact heq ⟨w, hwD⟩

theorem SmoothDiskExtension.comp_diskReflection {u : C(closedDisk, M)} {U : ℂ → M}
    (h : SmoothDiskExtension (E := E) u U) :
    SmoothDiskExtension (E := E) (u.comp ⟨diskReflection, diskReflection.continuous⟩) (U ∘ conj) := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := h
  refine ⟨fun z => ?_, conj ⁻¹' N, hN.preimage Complex.continuous_conj, fun z hz => ?_, ?_⟩
  · have hc : conj (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using z.property
    have hz' : (⟨conj (z : ℂ), hc⟩ : closedDisk) = diskReflection z := Subtype.ext rfl
    have huse := heq ⟨conj (z : ℂ), hc⟩
    rw [hz'] at huse
    change U (conj (z : ℂ)) = u (diskReflection z)
    exact huse
  · exact hDN (by simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using hz)
  · exact hU.comp ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.contMDiffOn) (fun z hz => hz)

variable [IsManifold 𝓘(ℝ, E) ∞ M]

theorem exists_smoothDiskExtension_of_locally_extendable
    (u : C(closedDisk, M))
    (hloc : ∀ x : closedDisk, ∃ U : ℂ → M, ∃ V : Set ℂ,
      IsOpen V ∧ (x : ℂ) ∈ V ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ U V ∧
        ∀ y : closedDisk, (y : ℂ) ∈ V → U y = u y) :
    ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U := by
  obtain ⟨U, _, heq, N, hN, hKN, hUs⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffOn_extension_closedBall
      (I := 𝓘(ℝ, E)) (n := ⊤) (0 : ℂ) (by norm_num : (0 : ℝ) ≤ 1) u hloc
  exact ⟨U, heq, N, hN, hKN, hUs⟩

theorem exists_smoothDiskExtension_of_diskSmoothUpToBoundary [CompleteSpace E]
    {u : C(closedDisk, M)} (hu : DiskSmoothUpToBoundary (E := E) u) :
    ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U := by
  obtain ⟨g, _, heq, N, hN, hKN, hgs⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffOn_extension_closedDisk
      (I := 𝓘(ℝ, E)) (show ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
        (diskExtension u) (Metric.closedBall (0 : ℂ) 1) from hu)
  exact ⟨g, fun z => (heq z.property).trans (diskExtension_coe u z), N, hN, hKN, hgs⟩

theorem diskSmoothUpToBoundary_iff_exists_smoothDiskExtension [CompleteSpace E]
    (u : C(closedDisk, M)) :
    DiskSmoothUpToBoundary (E := E) u ↔ ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U :=
  ⟨exists_smoothDiskExtension_of_diskSmoothUpToBoundary,
    fun ⟨_, hU⟩ => hU.smoothUpToBoundary⟩

theorem exists_contDiff_diskTrace_approx
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℂ → F} (hv : Continuous v)
    (γ : freeLoop F) (hγ : ContDiff ℝ ∞ (fun t : ℝ => γ (t : loopCircle)))
    (htr : ∀ θ, v (diskBoundary θ : ℂ) = γ θ) :
    ∃ u : ℕ → ℂ → F, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j θ, u j (diskBoundary θ : ℂ) = γ θ) ∧
      ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j ≥ J, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖u j z - v z‖ ≤ ε := by
  obtain ⟨q, hqs, hqtr⟩ := Analysis.Calculus.exists_contDiff_diskTrace_extension γ hγ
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
  have hχ (j : ℕ) := Analysis.Calculus.isDiskCollarCutoff_diskCollarCutoff (hδ j) (hδ' j).le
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
  refine ⟨Analysis.Calculus.diskCollarFamily (fun j => Analysis.Calculus.diskCollarCutoff (δ j)) w q, fun j => ?_,
    Analysis.Calculus.diskCollarFamily_diskBoundary hχ hqb, ?_⟩
  · exact Analysis.Calculus.diskCollarInterpolation_contDiff (hχ j) (hδ' j) (Analysis.Calculus.diskCollarCutoff_contDiff _)
      (hws j) hqs.contDiffOn
  · exact Analysis.Calculus.tendstoUniformly_diskCollarFamily hv hqs.continuous hvb hqb hwlim hδlim hχ

theorem exists_smoothDiskExtension_diskTrace_of_continuous
    [FiniteDimensional ℝ E] [T2Space M]
    {γ : freeLoop M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ (t : loopCircle)))
    (q : C(closedDisk, M)) (hq : diskTrace q = γ) {W : Set M} (hW : IsOpen W)
    (hqW : Set.range q ⊆ W) :
    ∃ (v : C(closedDisk, M)) (V : ℂ → M),
      SmoothDiskExtension (E := E) v V ∧ diskTrace v = γ ∧ Set.range v ⊆ W := by
  let _ : Nonempty M := ⟨q ⟨0, by simp⟩⟩
  obtain ⟨N, n, e, r, U, hKN, he, -, -, -, hU, heNU, hr, hleftN⟩ :=
    DifferentialGeometry.Topology.Manifold.Embedding.exists_contMDiff_embedding_retraction_near_isCompact (I := 𝓘(ℝ, E))
      (isCompact_range q.continuous) (range_nonempty q)
  have hleft (p : M) (hp : p ∈ Set.range q) : r (e p) = p := hleftN p (hKN hp)
  have hγq (θ : loopCircle) : γ θ = q (diskBoundary θ) :=
    (congrArg (fun η : freeLoop M => η θ) hq).symm
  let γe : freeLoop (EuclideanSpace ℝ (Fin n)) := ⟨e ∘ γ, he.continuous.comp γ.continuous⟩
  have hγe : ContDiff ℝ ∞ (fun t : ℝ => γe (t : loopCircle)) := (he.comp hγ).contDiff
  have hve : Continuous (e ∘ diskExtension q) :=
    he.continuous.comp (q.continuous.comp diskRetraction_lipschitz.continuous)
  have htre : ∀ θ, (e ∘ diskExtension q) (diskBoundary θ : ℂ) = γe θ := by
    intro θ
    change e (diskExtension q (diskBoundary θ : ℂ)) = e (γ θ)
    rw [diskExtension_coe, hγq]
  obtain ⟨u, hus, hutr, happrox⟩ :=
    exists_contDiff_diskTrace_approx hve γe hγe htre
  have hO : IsOpen (U ∩ r ⁻¹' W) := hr.continuousOn.isOpen_inter_preimage hU hW
  have hS : IsCompact (e '' Set.range q) := (isCompact_range q.continuous).image he.continuous
  have hSO : e '' Set.range q ⊆ U ∩ r ⁻¹' W := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨heNU ⟨p, hKN hp, rfl⟩, by simpa only [Set.mem_preimage, hleft p hp] using hqW hp⟩
  obtain ⟨η, hη, hηO⟩ := hS.exists_cthickening_subset_open hO hSO
  obtain ⟨J, hJ⟩ := happrox η hη
  have hmem (z : ℂ) (hz : ‖z‖ ≤ 1) : u J z ∈ U ∩ r ⁻¹' W := by
    apply hηO
    refine Metric.mem_cthickening_of_dist_le (u J z) ((e ∘ diskExtension q) z) η
      (e '' Set.range q) ⟨diskExtension q z, ⟨diskRetraction z, rfl⟩, rfl⟩ ?_
    rw [dist_eq_norm]
    exact hJ J le_rfl z hz
  have hmem' (z : closedDisk) : u J z ∈ U ∩ r ⁻¹' W :=
    hmem z (by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property)
  have hcont : Continuous (fun z : closedDisk => r (u J z)) :=
    hr.continuousOn.comp_continuous ((hus J).continuous.comp continuous_subtype_val)
      (fun z => (hmem' z).1)
  refine ⟨⟨fun z => r (u J z), hcont⟩, fun z => r (u J z), ⟨fun _ => rfl, u J ⁻¹' (U ∩ r ⁻¹' W),
    hO.preimage (hus J).continuous, fun z hz => hmem z (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz), ?_⟩, ?_, ?_⟩
  · exact hr.comp (hus J).contMDiff.contMDiffOn (fun _ hz => hz.1)
  · ext θ
    change r (u J (diskBoundary θ : ℂ)) = γ θ
    rw [hutr J θ]
    exact hleft _ ⟨diskBoundary θ, (hγq θ).symm⟩
  · rintro _ ⟨z, rfl⟩
    exact (hmem' z).2

theorem SmoothDiskExtension.lipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : C(closedDisk, M)} {U : ℂ → M} (h : SmoothDiskExtension (E := E) u U) :
    ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := h
  have hU1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 1 U N := hU.of_le (by simp)
  obtain ⟨L, hL⟩ := exists_compact_source_mfderiv_bound g hN hU1
    (isCompact_closedBall (0 : ℂ) 1) hDN
  refine ⟨L, fun z w => ?_⟩
  rw [← heq z, ← heq w]
  exact riemannian_edist_le_on_convex_source g hN hU1 hDN
    (convex_closedBall (0 : ℂ) 1) hL z.property w.property

end DifferentialGeometry.Geometry
