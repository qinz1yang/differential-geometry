import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.LocalExistence
import DifferentialGeometry.Topology.FunctionSpace.JetTopology

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem continuous_smoothImmersion_of_continuous_jets
    {N : ℕ} (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    {P : Type*} [TopologicalSpace P]
    (c : P → SmoothImmersion (I := I) (M := M))
    (hjets : ∀ m : ℕ, Continuous (fun q : P × ℝ =>
      iteratedDeriv m (fun x : ℝ => e.map ((c q.1).map x)) q.2)) :
    @Continuous P (SmoothImmersion (I := I) (M := M)) inferInstance
      (smoothImmersionTopology e) c := by
  let jet : ℕ → SmoothImmersion (I := I) (M := M) →
      Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin N) :=
    fun m d x => iteratedDeriv m (fun y : ℝ => e.map (d.map y)) x.1
  have hbasic : ∀ (d0 : SmoothImmersion (I := I) (M := M)) (m : ℕ) (ε : ℝ), 0 < ε →
      {d | ∀ x ∈ Icc (0 : ℝ) 1,
        ‖iteratedDeriv m (fun y : ℝ => e.map (d.map y)) x -
          iteratedDeriv m (fun y : ℝ => e.map (d0.map y)) x‖ < ε} =
      {d | ∃ ρ : ℝ, ρ < ε ∧ ∀ x : Set.Icc (0 : ℝ) 1,
        ‖jet m d x - jet m d0 x‖ ≤ ρ} := by
    intro d0 m ε hε
    ext d
    constructor
    · intro h
      have hd : ContDiff ℝ ∞ (fun y : ℝ => e.map (d.map y)) :=
        (e.smooth.comp d.smooth).contDiff
      have hd0 : ContDiff ℝ ∞ (fun y : ℝ => e.map (d0.map y)) :=
        (e.smooth.comp d0.smooth).contDiff
      have hcont : Continuous (fun x : ℝ =>
          ‖iteratedDeriv m (fun y : ℝ => e.map (d.map y)) x -
            iteratedDeriv m (fun y : ℝ => e.map (d0.map y)) x‖) := by
        have h1 : Continuous (fun x : ℝ =>
            iteratedDeriv m (fun y : ℝ => e.map (d.map y)) x) :=
          ContDiff.continuous_iteratedDeriv' m (contDiff_infty.mp hd m)
        have h2 : Continuous (fun x : ℝ =>
            iteratedDeriv m (fun y : ℝ => e.map (d0.map y)) x) :=
          ContDiff.continuous_iteratedDeriv' m (contDiff_infty.mp hd0 m)
        exact (h1.sub h2).norm
      obtain ⟨x0, hx0, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (s := Icc (0 : ℝ) 1) ⟨0, by norm_num⟩ hcont.continuousOn
      refine ⟨‖iteratedDeriv m (fun y : ℝ => e.map (d.map y)) x0 -
        iteratedDeriv m (fun y : ℝ => e.map (d0.map y)) x0‖, h x0 hx0, fun x => hmax x.2⟩
    · rintro ⟨ρ, hρ, hle⟩ x hx
      exact lt_of_le_of_lt (hle ⟨x, hx⟩) hρ
  have htop : smoothImmersionTopology e = TopologicalSpace.generateFrom
      {U | ∃ m d0 ε, 0 < ε ∧ U = {d | ∃ ρ : ℝ, ρ < ε ∧
        ∀ x : Set.Icc (0 : ℝ) 1, ‖jet m d x - jet m d0 x‖ ≤ ρ}} := by
    unfold smoothImmersionTopology
    congr 1
    ext U
    constructor
    · rintro ⟨d0, m, ε, hε, rfl⟩
      exact ⟨m, d0, ε, hε, hbasic d0 m ε hε⟩
    · rintro ⟨m, d0, ε, hε, rfl⟩
      exact ⟨d0, m, ε, hε, (hbasic d0 m ε hε).symm⟩
  rw [htop]
  refine DifferentialGeometry.continuous_of_continuous_iteratedDeriv
    (F := fun _ => EuclideanSpace ℝ (Fin N))
    (hK := isCompact_iff_isCompact_univ.mp isCompact_Icc) jet _ rfl c ?_
  intro m
  exact (hjets m).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
