module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.RicciSoliton
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Rigidity.HeatPotential

public section

section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.RicciFlow.Entropy
open scoped ContDiff

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}

theorem perelmanPotential_redDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M)
    {tau : ℝ} (htau : 0 < tau) :
    perelmanPotential (Module.finrank ℝ E) tau (fun y => redDensity S T x y tau) =
      fun y => redLength S T x y tau := by
  funext y
  dsimp only [perelmanPotential, redDensity]
  rw [Real.log_div (Real.exp_ne_zero _)
    (prefactor_pos (Module.finrank ℝ E) htau).ne']
  simp only [Real.log_exp]
  rw [log_prefactor (Module.finrank ℝ E) htau,
    Real.log_mul (by positivity : (4 * Real.pi : ℝ) ≠ 0) htau.ne']
  ring

theorem redDensity_eq_perelmanDensity
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (x : M)
    {tau : ℝ} (htau : 0 < tau) :
    (fun y => redDensity S T x y tau) =
      perelmanDensity (Module.finrank ℝ E) tau (fun y => redLength S T x y tau) := by
  rw [← perelmanPotential_redDensity S T x htau]
  exact (density_potential (Module.finrank ℝ E)
    (fun y => redDensity S T x y tau) htau (fun _ => Real.exp_pos _)).symm

end DifferentialGeometry.RicciFlow.Perelman
end
end

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow.Entropy
open scoped ContDiff _root_.Manifold _root_.Topology

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M] {D : Analysis.TimeInterval.RealTimeInterval}

theorem gradientRicciSoliton_and_hamiltonNormalized_of_redVolume_eq_one
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (T : ℝ) (hg : RiemannianMetricComplete (S.metric T)) (x : M)
    (hRm : ∀ sigma : ℝ, 0 < sigma → Icc (T - sigma) T ⊆ D.regular →
      ∃ K : ℝ, ∀ t ∈ Icc (T - sigma) T, ∀ y : M,
        normSq0S (S.metric t) y 4 (S.rm04 t y) ≤ K)
    {tau s : ℝ} (hs : 0 < s) (hstau : s < tau)
    (hslab : Icc (T - tau) T ⊆ D.regular)
    (hvol : redVolume S T x tau = 1) :
    ∃ hf : ContMDiff I 𝓘(ℝ) ∞ (fun y => redLength S T x y s),
      gradientRicciSoliton (I := I) (S.metric (T - s))
        ⟨fun y => redLength S T x y s, hf⟩ (1 / s) ∧
      hamiltonNormalized (I := I) (S.metric (T - s))
        ⟨fun y => redLength S T x y s, hf⟩ (1 / s) := by
  let a := s / 2
  let b := (s + tau) / 2
  have ha : 0 < a := by dsimp only [a]; linarith only [hs]
  have has : a < s := by dsimp only [a]; linarith only [hs]
  have hsb : s < b := by dsimp only [b]; linarith only [hstau]
  have hbtau : b < tau := by dsimp only [b]; linarith only [hstau]
  have hab : a < b := has.trans hsb
  let Dr := Analysis.TimeInterval.RealTimeInterval.closed a b hab.le
  let u := fun r y => redDensity S T x y r
  have hu := isHeatPotOn_redDensity_of_redVolume_eq_one
    S hS T hg x hRm ha hab hbtau hslab hvol
  have hpos : ∀ r, r ∈ Dr.regular ∩ Ioi (0 : ℝ) → ∀ y, 0 < u r y := by
    intro r _hr y
    exact Real.exp_pos _
  have hHJ : ∀ r, r ∈ Dr.regular → 0 < r → ∀ y : M,
      2 * deriv (fun q => perelmanPotential (Module.finrank ℝ E) q (u q) y) r +
        ((reverseFamily (DifferentialGeometry.Geometry.Metric.Family.flowG S) T).metric r).inner y
          (gradientFun (I := I) ((reverseFamily (DifferentialGeometry.Geometry.Metric.Family.flowG S) T).metric r)
            (perelmanPotential (Module.finrank ℝ E) r (u r)) y)
          (gradientFun (I := I) ((reverseFamily (DifferentialGeometry.Geometry.Metric.Family.flowG S) T).metric r)
            (perelmanPotential (Module.finrank ℝ E) r (u r)) y) -
        S.scalar (T - r) y + perelmanPotential (Module.finrank ℝ E) r (u r) y / r = 0 := by
    intro r hr hrpos y
    have hrtau : r < tau := hr.2.trans hbtau
    have hcoverage := lExp_inj_image_eq_univ_of_redVolume_eq_one
      S hS T hg x hRm hrpos hrtau hslab hvol
    have hy : y ∈ (fun Z : E => lExp S D T x Z r) '' lInjDomain S D T x r := by
      rw [hcoverage]
      exact mem_univ y
    obtain ⟨W, hW, hend⟩ := hy
    change lExp S D T x W r = y at hend
    have hJ := redLength_hamilton_jacobi_of_rm S hS T hg x hRm hrpos hW
    rw [hend] at hJ
    have he : (fun q => perelmanPotential (Module.finrank ℝ E) q (u q) y) =ᶠ[𝓝 r]
        (fun q => redLength S T x y q) := by
      filter_upwards [eventually_gt_nhds hrpos] with q hq
      exact congrFun (perelmanPotential_redDensity S T x hq) y
    rw [he.deriv_eq, perelmanPotential_redDensity S T x hrpos]
    change 2 * deriv (fun q => redLength S T x y q) r +
      (S.metric (T - r)).inner y
        (gradientFun (I := I) (S.metric (T - r))
          (fun z => redLength S T x z r) y)
        (gradientFun (I := I) (S.metric (T - r))
          (fun z => redLength S T x z r) y) -
      S.scalar (T - r) y + redLength S T x y r / r = 0
    have hquot : redLength S T x y r / (2 * r) =
        (1 / 2 : ℝ) * (redLength S T x y r / r) := by ring
    rw [hquot] at hJ
    linarith only [hJ]
  have hsDr : s ∈ Dr.regular := ⟨has, hsb⟩
  have hTs : T - s ∈ D.regular :=
    hslab ⟨sub_le_sub_left hstau.le T, sub_le_self T hs.le⟩
  have h := Entropy.gradientRicciSoliton_and_hamiltonNormalized_of_hamilton_jacobi
    S hS T u hu hpos hsDr hs hTs hHJ
  have he : perelmanPotential (Module.finrank ℝ E) s (u s) =
      fun y => redLength S T x y s := perelmanPotential_redDensity S T x hs
  have hf := potential_slice Dr (reverseFamily (DifferentialGeometry.Geometry.Metric.Family.flowG S) T)
    (fun r y => -S.scalar (T - r) y) u (Module.finrank ℝ E) hu hsDr hs
    (hpos s ⟨hsDr, hs⟩)
  have hf' : ContMDiff I 𝓘(ℝ) ∞ (fun y => redLength S T x y s) := he ▸ hf
  refine ⟨hf', ?_⟩
  have hb : (⟨perelmanPotential (Module.finrank ℝ E) s (u s), hf⟩ :
      ContMDiffMap I 𝓘(ℝ) M ℝ ∞) = ⟨fun y => redLength S T x y s, hf'⟩ := by
    ext y
    exact congrFun he y
  change gradientRicciSoliton (I := I) (S.metric (T - s))
      ⟨perelmanPotential (Module.finrank ℝ E) s (u s), hf⟩ (1 / s) ∧
    hamiltonNormalized (I := I) (S.metric (T - s))
      ⟨perelmanPotential (Module.finrank ℝ E) s (u s), hf⟩ (1 / s) at h
  rw [hb] at h
  exact h

end DifferentialGeometry.RicciFlow.Perelman
