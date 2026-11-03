module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold Topology ContDiff ENNReal NNReal Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace IntrinsicH1Lp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance instMeasurableSpaceH1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Module.Finite ℝ E] in
private lemma g_norm_const_smul
    (g : SmoothRiemannianMetric I M) (x : M) (c : ℝ) (v : TangentSpace I x) :
    Real.sqrt (g.inner x (c • v) (c • v)) =
      |c| * Real.sqrt (g.inner x v v) := by
  rw [IntrinsicLp.inner_smul_left g x c v (c • v),
    map_smul (g.inner x v), smul_eq_mul]
  rw [show c * (c * g.inner x v v) = c ^ 2 * g.inner x v v from by ring]
  rw [Real.sqrt_mul (sq_nonneg c)]
  rw [Real.sqrt_sq_eq_abs]

theorem hasWeakRiemannianGradLp_congr_ae
    [hcompact : CompactSpace M] [T2Space M] [SigmaCompactSpace M]
    [hboundaryless : I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {u u' : M → ℝ} {G G' : M → E}
    (hu : u =ᵐ[riemannianVolumeMeasure I M g] u')
    (hG : G =ᵐ[riemannianVolumeMeasure I M g] G')
    (h : HasWeakRiemannianGradLp (I := I) (M := M) g u G) :
    HasWeakRiemannianGradLp (I := I) (M := M) g u' G' := by
  let _ := hcompact
  let _ := hboundaryless
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  refine ⟨?_, ?_⟩
  · intro Y
    have hcong : (fun x : M => g.inner x (G' x) (Y x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => g.inner x (G x) (Y x)) := by
      filter_upwards [hG] with x hx
      rw [hx]
    exact (h.1 Y).congr hcong.symm
  · intro X hX
    have hLHS : (fun x : M => g.inner x (G' x) (X x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => g.inner x (G x) (X x)) := by
      filter_upwards [hG] with x hx
      rw [hx]
    have hRHS : (fun x : M => u' x * divergenceG (I := I) g X x)
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => u x * divergenceG (I := I) g X x) := by
      filter_upwards [hu] with x hx
      rw [hx]
    rw [integral_congr_ae hLHS, integral_congr_ae hRHS]
    exact h.2 X hX

theorem memLp_g_norm_congr_ae
    [T2Space M] [SigmaCompactSpace M]
    {g : SmoothRiemannianMetric I M} {G G' : M → E} {p : ℝ≥0∞}
    (hG : G =ᵐ[riemannianVolumeMeasure I M g] G')
    (h : MemLp (fun x : M => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g)) :
    MemLp (fun x : M => Real.sqrt (g.inner x (G' x) (G' x))) p
      (riemannianVolumeMeasure I M g) := by
  refine (memLp_congr_ae ?_).mp h
  filter_upwards [hG] with x hx
  rw [hx]

def PairAEMeasurable
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (G : M → E) : Prop :=
  ∀ V : M → E, AEStronglyMeasurable V (riemannianVolumeMeasure I M g) →
    AEStronglyMeasurable (fun x : M => g.inner x (G x) (V x))
      (riemannianVolumeMeasure I M g)

namespace PairAEMeasurable

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem zero (g : SmoothRiemannianMetric I M) :
    PairAEMeasurable (I := I) (M := M) g (fun _ : M => (0 : E)) := by
  intro V _
  have hcongr : (fun x : M =>
      g.inner x ((fun _ : M => (0 : E)) x) (V x)) =
      (fun _ : M => (0 : ℝ)) := by
    funext x
    change g.inner x (0 : TangentSpace I x) (V x) = 0
    exact IntrinsicLp.inner_zero_left g x (V x)
  rw [hcongr]
  exact aestronglyMeasurable_const

omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem add {g : SmoothRiemannianMetric I M} {G G' : M → E}
    (hG : PairAEMeasurable (I := I) (M := M) g G)
    (hG' : PairAEMeasurable (I := I) (M := M) g G') :
    PairAEMeasurable (I := I) (M := M) g (fun x => G x + G' x) := by
  intro V hV
  have hcongr : (fun x : M =>
      g.inner x ((fun y : M => G y + G' y) x) (V x)) =
      (fun x : M => g.inner x (G x) (V x) + g.inner x (G' x) (V x)) := by
    funext x
    exact IntrinsicLp.inner_add_left g x (G x) (G' x) (V x)
  rw [hcongr]
  exact (hG V hV).add (hG' V hV)

omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem const_smul {g : SmoothRiemannianMetric I M} {G : M → E} (c : ℝ)
    (hG : PairAEMeasurable (I := I) (M := M) g G) :
    PairAEMeasurable (I := I) (M := M) g (fun x => c • G x) := by
  intro V hV
  have hcongr : (fun x : M =>
      g.inner x ((fun y : M => c • G y) x) (V x)) =
      (fun x : M => c * g.inner x (G x) (V x)) := by
    funext x
    exact IntrinsicLp.inner_smul_left g x c (G x) (V x)
  rw [hcongr]
  exact (hG V hV).const_mul c

omit [CompactSpace M] [I.Boundaryless] in
theorem neg {g : SmoothRiemannianMetric I M} {G : M → E}
    (hG : PairAEMeasurable (I := I) (M := M) g G) :
    PairAEMeasurable (I := I) (M := M) g (fun x => -G x) := by
  have h := const_smul (I := I) (M := M) (-1 : ℝ) hG
  have heq : (fun x : M => (-1 : ℝ) • G x) = (fun x : M => -G x) := by
    funext x; rw [neg_one_smul]
  rw [heq] at h
  exact h

omit [CompactSpace M] in
omit [I.Boundaryless] in
theorem congr_ae {g : SmoothRiemannianMetric I M} {G G' : M → E}
    (hG : G =ᵐ[riemannianVolumeMeasure I M g] G')
    (h : PairAEMeasurable (I := I) (M := M) g G) :
    PairAEMeasurable (I := I) (M := M) g G' := by
  intro V hV
  have hcong : (fun x : M => g.inner x (G' x) (V x))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x : M => g.inner x (G x) (V x)) := by
    filter_upwards [hG] with x hx
    rw [hx]
  exact (h V hV).congr hcong.symm

end PairAEMeasurable

def MemH1Lp [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Prop :=
  ∃ G : Lp E 2 (riemannianVolumeMeasure I M g),
    HasWeakRiemannianGradLp (I := I) (M := M) g
      (fun x : M => (u : M → ℝ) x) (fun x : M => (G : M → E) x) ∧
    MemLp (fun x : M => Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x))) 2
      (riemannianVolumeMeasure I M g) ∧
    PairAEMeasurable (I := I) (M := M) g (fun x : M => (G : M → E) x)

namespace MemH1Lp

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

theorem zero (g : SmoothRiemannianMetric I M) :
    MemH1Lp (I := I) (M := M) g (0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) := by
  refine ⟨(0 : Lp E 2 (riemannianVolumeMeasure I M g)), ?_, ?_, ?_⟩
  · have h0u : (fun x : M => ((0 : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : ℝ)) := by
      have h := Lp.coeFn_zero (E := ℝ) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h0u.symm h0G.symm (HasWeakRiemannianGradLp.zero (I := I) (M := M) g)
  · have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h0G.symm ?_
    have hcongr : (fun x : M => Real.sqrt
          (g.inner x ((fun _ : M => (0 : E)) x) ((fun _ : M => (0 : E)) x))) =
        (fun _ : M => (0 : ℝ)) := by
      funext x
      change Real.sqrt (g.inner x (0 : TangentSpace I x) (0 : TangentSpace I x)) = 0
      rw [IntrinsicLp.inner_zero_left g x (0 : TangentSpace I x)]
      exact Real.sqrt_zero
    rw [hcongr]
    exact MemLp.zero
  · have h0G : (fun x : M => ((0 : Lp E 2 (riemannianVolumeMeasure I M g)) : M → E) x)
        =ᵐ[riemannianVolumeMeasure I M g] (fun _ : M => (0 : E)) := by
      have h := Lp.coeFn_zero (E := E) (μ := riemannianVolumeMeasure I M g)
        (p := (2 : ℝ≥0∞))
      filter_upwards [h] with x hx
      exact hx
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h0G.symm
      (PairAEMeasurable.zero (I := I) (M := M) g)

theorem const_smul (g : SmoothRiemannianMetric I M) (c : ℝ)
    {u : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemH1Lp (I := I) (M := M) g u) :
    MemH1Lp (I := I) (M := M) g (c • u) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  obtain ⟨G, hG_weak, hG_p, hG_pair⟩ := hu
  refine ⟨c • G, ?_, ?_, ?_⟩
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx
      exact hx
    have h_smul_u : (fun x : M => ((c • u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
          M → ℝ) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c * (u : M → ℝ) x) := by
      filter_upwards [Lp.coeFn_smul c u] with x hx
      simpa using hx
    have h_smul : HasWeakRiemannianGradLp (I := I) (M := M) g
        (fun x : M => c * (u : M → ℝ) x) (fun x : M => c • (G : M → E) x) :=
      HasWeakRiemannianGradLp.const_smul (I := I) (M := M) (p := 2) (by norm_num) c
        hG_weak (Lp.memLp u)
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h_smul_u.symm h_smul_G.symm h_smul
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx
      exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h_smul_G.symm ?_
    have hcongr : (fun x : M => Real.sqrt
        (g.inner x ((fun y : M => c • (G : M → E) y) x)
          ((fun y : M => c • (G : M → E) y) x))) =
        (fun x : M => |c| * Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x))) := by
      funext x
      exact g_norm_const_smul g x c ((G : M → E) x)
    rw [hcongr]
    exact hG_p.const_mul (|c|)
  · have h_smul_G : (fun x : M => ((c • G : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => c • (G : M → E) x) := by
      filter_upwards [Lp.coeFn_smul c G] with x hx
      exact hx
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h_smul_G.symm
      (PairAEMeasurable.const_smul (I := I) (M := M) c hG_pair)

theorem neg (g : SmoothRiemannianMetric I M)
    {u : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemH1Lp (I := I) (M := M) g u) :
    MemH1Lp (I := I) (M := M) g (-u) := by
  have h := const_smul (I := I) (M := M) g (-1 : ℝ) hu
  have h_eq : ((-1 : ℝ) • u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) = -u := by
    rw [neg_one_smul]
  rw [h_eq] at h
  exact h

end MemH1Lp

namespace MemH1Lp

variable [CompactSpace M] [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]

theorem add (g : SmoothRiemannianMetric I M)
    {u v : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemH1Lp (I := I) (M := M) g u)
    (hv : MemH1Lp (I := I) (M := M) g v) :
    MemH1Lp (I := I) (M := M) g (u + v) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (I := I) (M := M) g
  obtain ⟨G, hG_weak, hG_p, hG_pair⟩ := hu
  obtain ⟨G', hG'_weak, hG'_p, hG'_pair⟩ := hv
  refine ⟨G + G', ?_, ?_, ?_⟩
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx
      exact hx
    have h_sum_u : (fun x : M => ((u + v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
          M → ℝ) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (u : M → ℝ) x + (v : M → ℝ) x) := by
      filter_upwards [Lp.coeFn_add u v] with x hx
      exact hx
    have h_add : HasWeakRiemannianGradLp (I := I) (M := M) g
        (fun x : M => (u : M → ℝ) x + (v : M → ℝ) x)
        (fun x : M => (G : M → E) x + (G' : M → E) x) :=
      HasWeakRiemannianGradLp.add (I := I) (M := M) (p := 2) (by norm_num)
        hG_weak hG'_weak (Lp.memLp u) (Lp.memLp v) hG_p hG'_p
    exact hasWeakRiemannianGradLp_congr_ae (I := I) (M := M) (g := g)
      h_sum_u.symm h_sum_G.symm h_add
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx
      exact hx
    refine memLp_g_norm_congr_ae (I := I) (M := M) (g := g) (p := 2) h_sum_G.symm ?_
    have hAESM : AEStronglyMeasurable
        (fun x : M => Real.sqrt
          (g.inner x ((fun y : M => (G : M → E) y + (G' : M → E) y) x)
            ((fun y : M => (G : M → E) y + (G' : M → E) y) x)))
        (riemannianVolumeMeasure I M g) := by
      have hGG : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x) ((G : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG_pair (fun x : M => (G : M → E) x) (Lp.aestronglyMeasurable G)
      have hGG' : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x) ((G' : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG_pair (fun x : M => (G' : M → E) x) (Lp.aestronglyMeasurable G')
      have hG'G' : AEStronglyMeasurable
          (fun x : M => g.inner x ((G' : M → E) x) ((G' : M → E) x))
          (riemannianVolumeMeasure I M g) :=
        hG'_pair (fun x : M => (G' : M → E) x) (Lp.aestronglyMeasurable G')
      have hsum_aem : AEStronglyMeasurable
          (fun x : M => g.inner x ((G : M → E) x + (G' : M → E) x)
            ((G : M → E) x + (G' : M → E) x))
          (riemannianVolumeMeasure I M g) := by
        have hpt : ∀ x : M,
            g.inner x ((G : M → E) x + (G' : M → E) x)
              ((G : M → E) x + (G' : M → E) x) =
            g.inner x ((G : M → E) x) ((G : M → E) x) +
              (g.inner x ((G : M → E) x) ((G' : M → E) x) +
              (g.inner x ((G' : M → E) x) ((G : M → E) x) +
              g.inner x ((G' : M → E) x) ((G' : M → E) x))) := by
          intro x
          calc g.inner x ((G : M → E) x + (G' : M → E) x)
                ((G : M → E) x + (G' : M → E) x)
              = g.inner x ((G : M → E) x) ((G : M → E) x + (G' : M → E) x) +
                g.inner x ((G' : M → E) x) ((G : M → E) x + (G' : M → E) x) :=
                IntrinsicLp.inner_add_left g x ((G : M → E) x) ((G' : M → E) x)
                  ((G : M → E) x + (G' : M → E) x)
            _ = (g.inner x ((G : M → E) x) ((G : M → E) x) +
                  g.inner x ((G : M → E) x) ((G' : M → E) x)) +
                (g.inner x ((G' : M → E) x) ((G : M → E) x) +
                  g.inner x ((G' : M → E) x) ((G' : M → E) x)) := by
                congr 1
                · exact IntrinsicLp.inner_add_right g x ((G : M → E) x)
                    ((G : M → E) x) ((G' : M → E) x)
                · exact IntrinsicLp.inner_add_right g x ((G' : M → E) x)
                    ((G : M → E) x) ((G' : M → E) x)
            _ = g.inner x ((G : M → E) x) ((G : M → E) x) +
                  (g.inner x ((G : M → E) x) ((G' : M → E) x) +
                  (g.inner x ((G' : M → E) x) ((G : M → E) x) +
                  g.inner x ((G' : M → E) x) ((G' : M → E) x))) := by ring
        have hcong : (fun x : M => g.inner x ((G : M → E) x + (G' : M → E) x)
              ((G : M → E) x + (G' : M → E) x)) =
            (fun x : M => g.inner x ((G : M → E) x) ((G : M → E) x) +
              (g.inner x ((G : M → E) x) ((G' : M → E) x) +
              (g.inner x ((G' : M → E) x) ((G : M → E) x) +
              g.inner x ((G' : M → E) x) ((G' : M → E) x)))) := by
          funext x; exact hpt x
        rw [hcong]
        have hG'G : AEStronglyMeasurable
            (fun x : M => g.inner x ((G' : M → E) x) ((G : M → E) x))
            (riemannianVolumeMeasure I M g) := by
          have hcong2 : (fun x : M => g.inner x ((G' : M → E) x) ((G : M → E) x)) =
              (fun x : M => g.inner x ((G : M → E) x) ((G' : M → E) x)) := by
            funext x
            exact g.symm x ((G' : M → E) x) ((G : M → E) x)
          rw [hcong2]
          exact hGG'
        exact hGG.add (hGG'.add (hG'G.add hG'G'))
      exact Real.continuous_sqrt.comp_aestronglyMeasurable hsum_aem
    refine MemLp.of_le (g := fun x : M =>
        Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x)) +
          Real.sqrt (g.inner x ((G' : M → E) x) ((G' : M → E) x)))
      (hG_p.add hG'_p) hAESM ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    have htri := SmoothRiemannianMetric.gNorm_add_le (I := I) (M := M) g x
      ((G : M → E) x) ((G' : M → E) x)
    have hLHS_nn : 0 ≤ Real.sqrt
        (g.inner x ((fun y : M => (G : M → E) y + (G' : M → E) y) x)
          ((fun y : M => (G : M → E) y + (G' : M → E) y) x)) :=
      Real.sqrt_nonneg _
    have hRHS_nn : 0 ≤ Real.sqrt (g.inner x ((G : M → E) x) ((G : M → E) x)) +
        Real.sqrt (g.inner x ((G' : M → E) x) ((G' : M → E) x)) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.norm_eq_abs (Real.sqrt _),
      Real.norm_eq_abs (Real.sqrt _ + Real.sqrt _),
      abs_of_nonneg hLHS_nn, abs_of_nonneg hRHS_nn]
    exact htri
  · have h_sum_G : (fun x : M => ((G + G' : Lp E 2 (riemannianVolumeMeasure I M g)) :
          M → E) x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x : M => (G : M → E) x + (G' : M → E) x) := by
      filter_upwards [Lp.coeFn_add G G'] with x hx
      exact hx
    have hsum_pair : PairAEMeasurable (I := I) (M := M) g
        (fun x : M => (G : M → E) x + (G' : M → E) x) :=
      PairAEMeasurable.add (I := I) (M := M) (g := g) hG_pair hG'_pair
    exact PairAEMeasurable.congr_ae (I := I) (M := M) (g := g) h_sum_G.symm hsum_pair

theorem sub (g : SmoothRiemannianMetric I M)
    {u v : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (hu : MemH1Lp (I := I) (M := M) g u)
    (hv : MemH1Lp (I := I) (M := M) g v) :
    MemH1Lp (I := I) (M := M) g (u - v) := by
  have h := add (I := I) (M := M) g hu (neg (I := I) (M := M) g hv)
  rw [show (u + -v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) = u - v from by
    rw [sub_eq_add_neg]] at h
  exact h

end MemH1Lp

end IntrinsicH1Lp
end Sobolev
end Analysis
end DifferentialGeometry

end
