module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

@[expose] public section

noncomputable section

open Bundle Filter Manifold Set
open scoped Manifold Topology ContDiff NNReal

namespace DifferentialGeometry.Analysis.Calculus

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [CompactSpace M] [FiniteDimensional ℝ V] in
private theorem continuous_partialFderiv
    (F : V → M → W) {R r : ℝ} (hrr : r < R)
    (hF : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) (1 : ℕ∞)
      (fun p : V × M ↦ F p.1 p.2)
      (Metric.ball 0 R ×ˢ (Set.univ : Set M))) :
    ContinuousOn
      (fun p : V × M ↦ fderiv ℝ (fun u : V ↦ F u p.2) p.1)
      (Metric.closedBall 0 r ×ˢ (Set.univ : Set M)) := by
  intro p hp
  let IV : ModelWithCorners ℝ V V := 𝓘(ℝ, V)
  let IW : ModelWithCorners ℝ W W := 𝓘(ℝ, W)
  let P := IV.prod I
  have hpD : p ∈ Metric.ball (0 : V) R ×ˢ (Set.univ : Set M) := by
    refine ⟨?_, Set.mem_univ _⟩
    rw [Metric.mem_ball, dist_zero_right]
    simpa only [dist_comm, dist_zero_right] using
      (Metric.mem_closedBall.mp hp.1).trans_lt hrr
  have hopen : IsOpen
      (Metric.ball (0 : V) R ×ˢ (Set.univ : Set M)) :=
    Metric.isOpen_ball.prod isOpen_univ
  have hFAt : ContMDiffAt P IW (1 : ℕ∞)
      (fun z : V × M ↦ F z.1 z.2) p :=
    (hF p hpD).contMDiffAt (hopen.mem_nhds hpD)
  let f : (V × M) → V → W := fun z u ↦ F u z.2
  have hf : ContMDiffAt (P.prod IV) IW (1 : ℕ∞)
      (Function.uncurry f) (p, p.1) := by
    have hpre : ContMDiffAt (P.prod IV) P (1 : ℕ∞)
        (fun z : (V × M) × V ↦ (z.2, z.1.2)) (p, p.1) :=
      contMDiffAt_snd.prodMk (contMDiffAt_fst.snd)
    with_unfolding_all
      exact hFAt.comp (p, p.1) hpre
  have hD := ContMDiffAt.mfderiv
    (I := IV) (I' := IW) (n := (1 : ℕ∞)) (m := (0 : ℕ∞))
    (f := f) (g := fun z : V × M ↦ z.1) hf contMDiffAt_fst
    (by norm_num)
  have hD' : ContMDiffAt P 𝓘(ℝ, V →L[ℝ] W) (0 : ℕ∞)
      (fun z : V × M ↦ fderiv ℝ (fun u : V ↦ F u z.2) z.1) p := by
    convert hD using 1
    funext z
    simp only [f, IV, IW, inTangentCoordinates, mfderiv_eq_fderiv]
    dsimp only [ContinuousLinearMap.inCoordinates]
    simp only [TangentBundle.continuousLinearMapAt_model_space,
      TangentBundle.symmL_model_space]
    ext v
    change fderiv ℝ (fun u : V ↦ F u z.2) z.1 v =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z.1 z.2))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (F z.1 z.2)).symm
          (fderiv ℝ (fun u : V ↦ F u z.2) z.1
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.1).symm v))))
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact hD'.continuousAt.continuousWithinAt

theorem exists_forall_lipschitzOn_closedBall_of_contMDiffOn
    (F : V → M → W) {R : ℝ} (hR : 0 < R)
    (hF : ContMDiffOn (𝓘(ℝ, V).prod I) 𝓘(ℝ, W) (1 : ℕ∞)
      (fun p : V × M ↦ F p.1 p.2)
      (Metric.ball 0 R ×ˢ (Set.univ : Set M))) :
    ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ≥0,
      (∀ x : M, LipschitzOnWith L (fun v : V ↦ F v x)
        (Metric.closedBall 0 r)) ∧
      ContinuousOn (fun p : V × M ↦ F p.1 p.2)
        (Metric.closedBall 0 r ×ˢ (Set.univ : Set M)) := by
  let : SeminormedAddCommGroup (V →L[ℝ] W) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := by dsimp only [r]; linarith
  let K : Set (V × M) :=
    Metric.closedBall 0 r ×ˢ (Set.univ : Set M)
  have hDK : ContinuousOn
      (fun p : V × M ↦ fderiv ℝ (fun u : V ↦ F u p.2) p.1) K :=
    continuous_partialFderiv F hrR hF
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : V) r).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hDK.norm
  let L : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  have hsub : Metric.closedBall (0 : V) r ⊆ Metric.ball 0 R := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    simpa only [dist_comm, dist_zero_right] using
      (Metric.mem_closedBall.mp hu).trans_lt hrR
  have hdiff : ∀ x : M, ∀ u ∈ Metric.closedBall (0 : V) r,
      DifferentiableAt ℝ (fun z : V ↦ F z x) u := by
    intro x u hu
    have hp : (u, x) ∈ Metric.ball (0 : V) R ×ˢ (Set.univ : Set M) :=
      ⟨hsub hu, Set.mem_univ _⟩
    have hopen : IsOpen
        (Metric.ball (0 : V) R ×ˢ (Set.univ : Set M)) :=
      Metric.isOpen_ball.prod isOpen_univ
    have hjoint := (hF (u, x) hp).contMDiffAt (hopen.mem_nhds hp)
    have hincl : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod I) (1 : ℕ∞)
        (fun z : V ↦ (z, x)) u := contMDiffAt_id.prodMk contMDiffAt_const
    have hslice : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, W) (1 : ℕ∞)
        (fun z : V ↦ F z x) u := hjoint.comp u hincl
    exact (contMDiffAt_iff_contDiffAt.mp hslice).differentiableAt
      (by norm_num)
  have hlip : ∀ x : M, LipschitzOnWith L (fun u : V ↦ F u x)
      (Metric.closedBall 0 r) := by
    intro x
    apply Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun u hu ↦ hdiff x u hu)
    · intro u hu
      change ‖fderiv ℝ (fun z : V ↦ F z x) u‖ ≤ max C 0
      simpa only [norm_norm] using
        (hC (u, x) ⟨hu, Set.mem_univ _⟩).trans (le_max_left C 0)
    · exact convex_closedBall (0 : V) r
  refine ⟨r, hr, L, hlip, ?_⟩
  exact hF.continuousOn.mono (Set.prod_mono hsub Set.Subset.rfl)

end DifferentialGeometry.Analysis.Calculus
