module

public import DifferentialGeometry.Geometry.Bundle.TangentSpace
public import DifferentialGeometry.Topology.Morse.NormalCharts
public import DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField

@[expose] public section

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology
open Set Filter DifferentialGeometry
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm
  morseNorm_piNorm_le)

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

def cutoff (r₁ r₂ : ℝ) (y : Fin n → ℝ) : ℝ :=
  Real.smoothTransition ((r₂ ^ 2 - morseNorm n y ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

def dfV (I : ModelWithCorners ℝ (Fin n → ℝ) H) (f : M → ℝ) (V : (x : M) → TangentSpace I x)
    (x : M) : ℝ :=
  (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x))

namespace MorseNormalChart

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {p : M} (d : MorseNormalChart I f p)

theorem R_pos : 0 < d.R := by linarith [d.hr₀, d.hr₀R]

def push (Y : (Fin n → ℝ) → Fin n → ℝ) : (x : M) → TangentSpace I x :=
  fun x => (Set.indicator (M := Fin n → ℝ) (d.χ '' Metric.ball 0 d.R')
    (fun x => tangentLinearMapToModel (mfderiv 𝓘(ℝ, Fin n → ℝ) I d.χ (d.χ.symm x))
      (Y (d.χ.symm x))) x : Fin n → ℝ)

protected def pushFun (b : (Fin n → ℝ) → ℝ) : M → ℝ :=
  Set.indicator (d.χ '' Metric.ball 0 d.R') (fun x => b (d.χ.symm x))

variable {d}

variable [IsManifold I ∞ M]

end MorseNormalChart

namespace MorseNormalChart

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {p : M} {d : MorseNormalChart I f p}

def modelY : (Fin n → ℝ) → Fin n → ℝ :=
  fun y => cutoff (3 * d.R / 4) d.R y • Morse.Strip.Foundations.modelField d.k d.r₀ y

def bumpY : (Fin n → ℝ) → ℝ := cutoff (d.R / 2) (3 * d.R / 4)

end MorseNormalChart

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} {f : M → ℝ} {a b : ℝ}

structure GradientLikeStrip (I : ModelWithCorners ℝ (Fin n → ℝ) H) [IsManifold I ∞ M]
    (f : M → ℝ) (a b : ℝ) (crit : Finset M) where
  V : (x : M) → TangentSpace I x
  smooth : ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle I M))
  compact : IsCompact (tsupport V)
  rate : ∀ x, -1 ≤ (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ∧
    (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) ≤ 0
  chart : ∀ p ∈ crit, MorseNormalChart I f p
  disjoint : ∀ p hp q hq, p ≠ q →
    Disjoint ((chart p hp).χ '' Metric.ball 0 (chart p hp).R')
      ((chart q hq).χ '' Metric.ball 0 (chart q hq).R')
  inStrip : ∀ p hp, (chart p hp).χ '' Metric.ball 0 (chart p hp).R' ⊆ f ⁻¹' Ioo a b
  unit : ∀ x ∈ f ⁻¹' Icc a b,
    (∀ p hp, x ∉ (chart p hp).χ '' {y | morseNorm n y < (chart p hp).r₀}) →
    (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) = -1
  neg : ∀ x ∈ f ⁻¹' Icc a b, x ∉ crit →
    (NormedSpace.fromTangentSpace (f x)) ((mfderiv I 𝓘(ℝ, ℝ) f x) (V x)) < 0
  rm : ∀ p ∈ crit, ℝ
  hrm : ∀ p hp, 2 * (chart p hp).r₀ < rm p hp ∧ rm p hp ≤ (chart p hp).R
  model : ∀ p hp, ∀ y, morseNorm n y < rm p hp →
    mfderiv I 𝓘(ℝ, Fin n → ℝ) (chart p hp).χ.symm ((chart p hp).χ y) (V ((chart p hp).χ y)) =
      Morse.Strip.Foundations.modelField (chart p hp).k (chart p hp).r₀ y

namespace GradientLikeStrip

variable [IsManifold I ∞ M] {crit : Finset M} (D : GradientLikeStrip I f a b crit)

end GradientLikeStrip

section Construction

variable {crit : Finset M} (chart : ∀ p ∈ crit, MorseNormalChart I f p)

def bumpFun (q : {q // q ∈ crit}) : M → ℝ :=
  (chart q.1 q.2).pushFun (chart q.1 q.2).bumpY

def modelPart (q : {q // q ∈ crit}) : (x : M) → TangentSpace I x :=
  (chart q.1 q.2).push (chart q.1 q.2).modelY

def glued (Vr : (x : M) → TangentSpace I x) : (x : M) → TangentSpace I x :=
  fun x => ∑ q : {q // q ∈ crit}, bumpFun chart q x • modelPart chart q x +
    (1 - ∑ q : {q // q ∈ crit}, bumpFun chart q x) • Vr x

def dfL (I : ModelWithCorners ℝ (Fin n → ℝ) H) (f : M → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  ((NormedSpace.fromTangentSpace (f x)).toContinuousLinearMap).comp (mfderiv I 𝓘(ℝ, ℝ) f x)

variable {chart}

end Construction

def MorseNormalChart.halve {p : M} (d : MorseNormalChart I f p) (h : 8 * d.r₀ < d.R) :
    MorseNormalChart I f p :=
  { d with
    R := d.R / 2
    hr₀R := by linarith
    normalFormRadius_lt_chartBallRadius := (div_lt_self d.R_pos (by norm_num : (1 : ℝ) < 2)).trans d.normalFormRadius_lt_chartBallRadius
    hsrc := fun y hy => d.hsrc y (hy.trans (half_le_self d.R_pos.le))
    hnorm := fun y hy => d.hnorm y (hy.trans (half_le_self d.R_pos.le)) }

end

end DifferentialGeometry.Topology
