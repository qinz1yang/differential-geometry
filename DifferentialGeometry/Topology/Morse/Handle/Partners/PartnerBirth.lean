import Mathlib.Geometry.Manifold.Instances.Icc
import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerPi1
import DifferentialGeometry.Topology.Morse.Handle.Partners.PartnerSard
import DifferentialGeometry.Topology.Morse.SeparableHessian
import DifferentialGeometry.Topology.Morse.TwoCriticalModel
import DifferentialGeometry.Topology.Morse.Chart
import DifferentialGeometry.Topology.Morse.FlowBox
import DifferentialGeometry.Topology.Morse.Handle.AttachingCircle
import DifferentialGeometry.Topology.Morse.LevelAnnulus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.LocalInverse
import DifferentialGeometry.Bundle.SectionExtension
import DifferentialGeometry.Topology.Morse.IsotopyExtension
import DifferentialGeometry.Topology.Morse.Handle.PairInsertion

set_option autoImplicit false

open Set Filter Function

namespace DifferentialGeometry.Topology

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Topology.Morse.CellAttachment (morseNorm morseNormalForm negPart posPart)

namespace IndexOnePartner

noncomputable section

variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

section Birth

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ} {a b : ℝ} {crit : Finset M}

theorem exists_flowBox_of_levelChart (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit) {x₀ : M} {c L ρ : ℝ} (hx₀ : f x₀ = c) (hL : 0 < L)
    (hρ : 0 < ρ) (hab : a < c - ρ ∧ c + L + ρ < b)
    (ψ₀ : OpenPartialHomeomorph (Fin n → ℝ) M) (i₀ : Fin n)
    (hψ₀ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ₀ ψ₀.source)
    (hψ₀s : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ₀.symm ψ₀.target) (hψ₀0 : ψ₀ 0 = x₀)
    (hψ₀f : ∀ y ∈ ψ₀.source, f (ψ₀ y) = c + y i₀) (hface : bottomFace i₀ ρ ⊆ ψ₀.source)
    (htube : ∀ y ∈ bottomFace i₀ ρ, ∀ s ∈ Icc (-(L + ρ)) ρ, ∀ p (hp : p ∈ crit),
      D.flow s (ψ₀ y) ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R') :
    Nonempty (FlowBox D x₀ c L ρ) := by
  exact DifferentialGeometry.Topology.Morse.exists_flowBox_of_levelChart hf D hx₀ hL hρ hab ψ₀ i₀ hψ₀ hψ₀s hψ₀0 hψ₀f hface htube

theorem exists_flowBox (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit) {x₀ : M}
    {c L : ℝ} (hx₀ : f x₀ = c) (hL : 0 < L) (hab : a < c ∧ c + L < b)
    (hfree : ∀ s ∈ Icc (-L) 0, ∀ p (hp : p ∈ crit),
      D.flow s x₀ ∉ closure ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ a < c - ρ ∧ c + L + ρ < b ∧ Nonempty (FlowBox D x₀ c L ρ) := by
  exact DifferentialGeometry.Topology.Morse.exists_level_flow_box hf D hx₀ hL hab hfree hρ₀

theorem exists_model_pair_fat {l : ℕ} (hl : l < n) (i₀ : Fin n) {α β : ℝ} (hαβ : α < β) :
    ∃ (F : (Fin n → ℝ) → ℝ) (K : Set (Fin n → ℝ)) (t₁ t₂ : ℝ),
      ContDiff ℝ ∞ F ∧ IsCompact K ∧ K ⊆ {y | α < y i₀ ∧ y i₀ < β} ∧
      (∀ y, y ∉ K → F y = y i₀) ∧ (∀ y ∈ K, α < F y ∧ F y < β) ∧ t₁ < t₂ ∧
      t₁ • Pi.single i₀ (1 : ℝ) ∈ K ∧ t₂ • Pi.single i₀ (1 : ℝ) ∈ K ∧
      F (t₂ • Pi.single i₀ (1 : ℝ)) < F (t₁ • Pi.single i₀ (1 : ℝ)) ∧
      (∀ y, fderiv ℝ F y = 0 ↔
        y = t₁ • Pi.single i₀ (1 : ℝ) ∨ y = t₂ • Pi.single i₀ (1 : ℝ)) ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₁ • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₂ • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₁ • Pi.single i₀ (1 : ℝ))) = l + 1 ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₂ • Pi.single i₀ (1 : ℝ))) = l := by
  obtain ⟨F, K, t₁, t₂, hF, hK, hKsub, hoff, hKimg, ht, ht₁, ht₂, hgap, hcr, hsep₁, hsep₂,
    hsig₁, hsig₂⟩ :=
    DifferentialGeometry.Topology.Morse.exists_smooth_two_critical_model (ρ := 1) hl i₀ one_pos hαβ
  exact ⟨F, K, t₁, t₂, hF, hK, fun y hy => (hKsub hy).2, hoff, hKimg, ht, ht₁, ht₂, hgap, hcr,
    hsep₁, hsep₂, hsig₁, hsig₂⟩

theorem exists_model_pair {l : ℕ} (hl : l < n) (i₀ : Fin n) {α β ρ : ℝ} (hρ : 0 < ρ)
    (hαβ : α < β) :
    ∃ (F : (Fin n → ℝ) → ℝ) (K : Set (Fin n → ℝ)) (t₁ t₂ : ℝ),
      ContDiff ℝ ∞ F ∧ IsCompact K ∧
      K ⊆ {y | (∀ j, j ≠ i₀ → |y j| < ρ) ∧ α < y i₀ ∧ y i₀ < β} ∧
      (∀ y, y ∉ K → F y = y i₀) ∧ (∀ y ∈ K, α < F y ∧ F y < β) ∧ t₁ < t₂ ∧
      t₁ • Pi.single i₀ (1 : ℝ) ∈ K ∧ t₂ • Pi.single i₀ (1 : ℝ) ∈ K ∧
      F (t₂ • Pi.single i₀ (1 : ℝ)) < F (t₁ • Pi.single i₀ (1 : ℝ)) ∧
      (∀ y, fderiv ℝ F y = 0 ↔
        y = t₁ • Pi.single i₀ (1 : ℝ) ∨ y = t₂ • Pi.single i₀ (1 : ℝ)) ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₁ • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₂ • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₁ • Pi.single i₀ (1 : ℝ))) = l + 1 ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t₂ • Pi.single i₀ (1 : ℝ))) = l := by
  exact DifferentialGeometry.Topology.Morse.exists_smooth_two_critical_model hl i₀ hρ hαβ

theorem morseIndex_of_chart {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (ψ : OpenPartialHomeomorph (Fin n → ℝ) M) (hψ : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) I ∞ ψ ψ.source)
    (hψs : ContMDiffOn I 𝓘(ℝ, Fin n → ℝ) ∞ ψ.symm ψ.target) {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∈ ψ.source) :
    (DifferentialGeometry.Topology.Morse.IsCriticalPointAt I g (ψ y₀) ↔ fderiv ℝ (g ∘ ψ) y₀ = 0) ∧
      (fderiv ℝ (g ∘ ψ) y₀ = 0 →
        (DifferentialGeometry.Topology.Morse.IsNondegenerateCriticalPointAt I g (ψ y₀) ↔
          (QuadraticMap.associated (R := ℝ) (DifferentialGeometry.Topology.Morse.chartHessianAt (g ∘ ψ) y₀)).SeparatingLeft) ∧
        morseIndex I g (ψ y₀) = sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt (g ∘ ψ) y₀)) := by
  exact DifferentialGeometry.Topology.Morse.morseIndex_eq_sigNeg_chartHessian hg ψ hψ hψs hy₀

theorem exists_insert_pair (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {x₀ : M} {c L ρ : ℝ}
    (B : FlowBox D x₀ c L ρ) (hL : 0 < L) (hρ : 0 < ρ) (hab : a < c - ρ ∧ c + L + ρ < b)
    {l : ℕ} (hl : l < n) :
    ∃ (f₁ : M → ℝ) (q r : M) (K : Set (Fin n → ℝ)), IsCompact K ∧ K ⊆ innerBox B.i₀ ρ L ∧
      (∀ x, x ∉ B.ψ '' K → f₁ x = f x) ∧
      (∀ y ∈ K, c + L / 4 < f₁ (B.ψ y) ∧ f₁ (B.ψ y) < c + 3 * L / 4) ∧
      ModifiedWithin f c (c + L) f₁ ∧ MorseStrip I f₁ a b ∧ q ∈ B.ψ '' K ∧ r ∈ B.ψ '' K ∧
      f₁ q < f₁ r ∧ (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r) ∧
      morseIndex I f₁ q = l ∧ morseIndex I f₁ r = l + 1 ∧
      ∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → morseIndex I f₁ x = morseIndex I f x := by
  exact DifferentialGeometry.Topology.Morse.exists_critical_pair_in_flow_box hf D hcrit B hL hρ hab hl

theorem exists_gradientLike_insert [SigmaCompactSpace M] [DecidableEq M]
    (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {x₀ : M} {c L ρ : ℝ}
    (B : FlowBox D x₀ c L ρ) (hL : 0 < L) (hρ : 0 < ρ) (hab : a < c - ρ ∧ c + L + ρ < b)
    {f₁ : M → ℝ} (hf₁ : MorseStrip I f₁ a b) {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKin : K ⊆ innerBox B.i₀ ρ L) (hf₁K : ∀ x, x ∉ B.ψ '' K → f₁ x = f x)
    {q r : M} (hqK : q ∈ B.ψ '' K) (hrK : r ∈ B.ψ '' K) (hqr : q ≠ r)
    (hf₁Kv : ∀ y ∈ K, c + L / 4 < f₁ (B.ψ y) ∧ f₁ (B.ψ y) < c + 3 * L / 4)
    (hcrit₁ : ∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit)),
      (∀ x (hx : x ∈ crit),
        (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).χ =
            (D.chart x hx).χ ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).k =
            (D.chart x hx).k ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R =
            (D.chart x hx).R ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R' =
            (D.chart x hx).R' ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).r₀ =
            (D.chart x hx).r₀ ∧
          D₁.rm x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) = D.rm x hx) ∧
      (∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → D₁.V x = D.V x) ∧
      (∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' ⊆ B.ψ '' midBox B.i₀ ρ L ∧
        ∀ y ∈ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R', |f₁ y - f₁ x| < ε) ∧
      ∃ ε' : ℝ, 0 < ε' ∧ ε' ≤ ε ∧ ∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).r₀ ^ 2 < 2 * ε' ∧ 8 * ε' < D₁.rm x hx ^ 2 := by
  exact DifferentialGeometry.Topology.Morse.exists_gradientLike_add_two_critical_points hf D hcrit B hL hρ hab hf₁ hK hKin hf₁K hqK hrK hqr hf₁Kv hcrit₁ hε

theorem leftLoop_mem_bottomFace {f₁ : M → ℝ} {crit₁ : Finset M} (hf₁ : MorseStrip I f₁ a b)
    (D : GradientLikeStrip I f a b crit) (D₁ : GradientLikeStrip I f₁ a b crit₁) {x₀ : M}
    {c L ρ : ℝ} (B : FlowBox D x₀ c L ρ) (hL : 0 < L) (hρ : 0 < ρ)
    (hab : a < c - ρ ∧ c + L + ρ < b)
    (hf₁eq : ∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → f₁ x = f x)
    (hf₁mid : ∀ y ∈ midBox B.i₀ ρ L, c < f₁ (B.ψ y))
    (hV : ∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → D₁.V x = D.V x) {q : M} (hq : q ∈ crit₁) {ε : ℝ}
    (hε : 0 < ε) (hεq : (D₁.chart q hq).r₀ ^ 2 < 2 * ε ∧ 8 * ε < D₁.rm q hq ^ 2)
    (hchart : (D₁.chart q hq).χ '' Metric.ball 0 (D₁.chart q hq).R' ⊆ B.ψ '' midBox B.i₀ ρ L)
    (hothers : ∀ x (hx : x ∈ crit₁), x ≠ q → ∀ y ∈ D₁.closedSmallBall x hx,
      y ∈ B.ψ '' boxSet B.i₀ ρ L → f₁ q - ε < f₁ y) :
    ∀ y ∈ (D₁.chart q hq).leftModelSphere ε,
      (∀ s ∈ Icc 0 (f₁ q - ε - c), ∀ x (hx : x ∈ crit₁),
        D₁.flow s ((D₁.chart q hq).χ y) ∉ D₁.closedSmallBall x hx) ∧
      D₁.flow (f₁ q - ε - c) ((D₁.chart q hq).χ y) ∈ B.ψ '' bottomFace B.i₀ ρ := by
  exact DifferentialGeometry.Topology.Morse.leftLoop_mem_bottomFace hf₁ D D₁ B hL hρ hab hf₁eq hf₁mid hV hq hε hεq hchart hothers

theorem isLevelLoop_leftLoop (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (D : GradientLikeStrip I f a b crit) {q : M} (hq : q ∈ crit) (hk : (D.chart q hq).k = 2)
    {ε c : ℝ} (hε : 0 < ε) (hεR : 2 * ε ≤ (D.chart q hq).R ^ 2) (hc : a ≤ c)
    (hcq : c ≤ f q - ε)
    (hfree : ∀ y ∈ (D.chart q hq).leftModelSphere ε, ∀ s ∈ Icc 0 (f q - ε - c),
      ∀ x (hx : x ∈ crit), D.flow s ((D.chart q hq).χ y) ∉ D.closedSmallBall x hx) :
    isLevelLoop I f c (leftLoop D q hq hk ε c) := by
  exact DifferentialGeometry.Topology.Morse.isLevelLoop_leftSphereLoop hf D hq hk hε hεR hc hcq hfree

theorem exists_birth_in_box [SigmaCompactSpace M] [DecidableEq M] (h5 : 5 ≤ n)
    (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {x₀ : M} {c L ρ : ℝ}
    (B : FlowBox D x₀ c L ρ) (hL : 0 < L) (hρ : 0 < ρ) (hab : a < c - ρ ∧ c + L + ρ < b)
    {ε : ℝ} (hε : 0 < ε) (hεL : 16 * ε < L) :
    ∃ (f₁ : M → ℝ) (q r : M) (D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit))),
      ModifiedWithin f c (c + L) f₁ ∧ MorseStrip I f₁ a b ∧
      (∀ x, x ∉ B.ψ '' midBox B.i₀ ρ L → f₁ x = f x ∧ D₁.V x = D.V x) ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r) ∧
      q ∈ B.ψ '' midBox B.i₀ ρ L ∧ r ∈ B.ψ '' midBox B.i₀ ρ L ∧
      c + L / 4 < f₁ q ∧ f₁ q < f₁ r ∧ f₁ r < c + 3 * L / 4 ∧
      morseIndex I f₁ q = 2 ∧ morseIndex I f₁ r = 3 ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → morseIndex I f₁ x = morseIndex I f x) ∧
      (∀ x (hx : x ∈ crit),
        (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).χ =
            (D.chart x hx).χ ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).k =
            (D.chart x hx).k ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R =
            (D.chart x hx).R ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R' =
            (D.chart x hx).R' ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).r₀ =
            (D.chart x hx).r₀ ∧
          D₁.rm x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) = D.rm x hx) ∧
      (∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' ⊆ B.ψ '' midBox B.i₀ ρ L ∧
        ∀ y ∈ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R', |f₁ y - f₁ x| < ε) ∧
      ∃ (hkq : (D₁.chart q (Finset.mem_insert_self q _)).k = 2) (ε' : ℝ), 0 < ε' ∧ ε' ≤ ε ∧
        2 * ε' < f₁ r - f₁ q ∧
        (D₁.chart q (Finset.mem_insert_self q _)).r₀ ^ 2 < 2 * ε' ∧
        8 * ε' < D₁.rm q (Finset.mem_insert_self q _) ^ 2 ∧
        (∀ y ∈ (D₁.chart q (Finset.mem_insert_self q _)).leftModelSphere ε',
          ∀ s ∈ Icc 0 (f₁ q - ε' - c), ∀ x (hx : x ∈ insert q (insert r crit)),
            D₁.flow s ((D₁.chart q (Finset.mem_insert_self q _)).χ y) ∉
              D₁.closedSmallBall x hx) ∧
        (∀ t, leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' c t ∈
          B.ψ '' bottomFace B.i₀ ρ) ∧
        isLevelLoop I f₁ c (leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' c) := by
  exact DifferentialGeometry.Topology.Morse.exists_birth_pair_in_flow_box h5 hf D hcrit B hL hρ hab hε hεL

theorem exists_birth_above_loop [SigmaCompactSpace M] [DecidableEq M] (h5 : 5 ≤ n)
    (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c₂ c₃ : ℝ}
    (hc : a < c₂ ∧ c₂ < c₃ ∧ c₃ < b)
    (hband : ∀ y, f y ∈ Icc c₂ c₃ → ∀ p (hp : p ∈ crit),
      y ∉ closure ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'))
    {γ : ℝ → M} (hγ : isLevelLoop I f c₂ γ) {Hm : ℝ → ℝ → M}
    (hH : isLevelHomotopy f c₂ Hm γ (fun _ => γ 0)) {ε : ℝ} (hε : 0 < ε)
    (hεc : 64 * ε < c₃ - c₂) :
    ∃ (f₁ : M → ℝ) (q r : M) (D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit)))
      (K : Set M), IsCompact K ∧ K ⊆ f ⁻¹' Ioo (c₂ + (c₃ - c₂) / 4) c₃ ∧
      K ⊆ f₁ ⁻¹' Ioo (c₂ + (c₃ - c₂) / 4) c₃ ∧
      (∀ x, x ∉ K → f₁ x = f x ∧ D₁.V x = D.V x) ∧
      ModifiedWithin f c₂ c₃ f₁ ∧ MorseStrip I f₁ a b ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r) ∧
      q ∈ K ∧ r ∈ K ∧ c₂ + (c₃ - c₂) / 8 < f₁ q ∧ f₁ q < f₁ r ∧
      f₁ r < c₃ - (c₃ - c₂) / 8 ∧
      morseIndex I f₁ q = 2 ∧ morseIndex I f₁ r = 3 ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → morseIndex I f₁ x = morseIndex I f x) ∧
      (∀ x (hx : x ∈ crit),
        (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).χ =
            (D.chart x hx).χ ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).k =
            (D.chart x hx).k ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R =
            (D.chart x hx).R ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R' =
            (D.chart x hx).R' ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).r₀ =
            (D.chart x hx).r₀ ∧
          D₁.rm x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) = D.rm x hx) ∧
      (∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' ⊆ K ∧
        ∀ y ∈ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R', |f₁ y - f₁ x| < ε) ∧
      ∃ (hkq : (D₁.chart q (Finset.mem_insert_self q _)).k = 2) (ε' : ℝ), 0 < ε' ∧ ε' ≤ ε ∧
        2 * ε' < f₁ r - f₁ q ∧
        (D₁.chart q (Finset.mem_insert_self q _)).r₀ ^ 2 < 2 * ε' ∧
        8 * ε' < D₁.rm q (Finset.mem_insert_self q _) ^ 2 ∧
        (∀ y ∈ (D₁.chart q (Finset.mem_insert_self q _)).leftModelSphere ε',
          ∀ s ∈ Icc 0 (f₁ q - ε' - (c₂ + (c₃ - c₂) / 4)),
            ∀ x (hx : x ∈ insert q (insert r crit)),
              D₁.flow s ((D₁.chart q (Finset.mem_insert_self q _)).χ y) ∉
                D₁.closedSmallBall x hx) ∧
        isLevelLoop I f (c₂ + (c₃ - c₂) / 4)
          (leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' (c₂ + (c₃ - c₂) / 4)) ∧
        ∃ H : ℝ → ℝ → M, isLevelHomotopy f c₂ H γ (fun θ => D.flow ((c₃ - c₂) / 4)
          (leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' (c₂ + (c₃ - c₂) / 4) θ)) := by
  exact DifferentialGeometry.Topology.Morse.exists_birth_pair_above_loop h5 hf D hcrit hc hband hγ hH hε hεc

theorem exists_birth_along_loop [SigmaCompactSpace M] [DecidableEq M] (h5 : 5 ≤ n)
    (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    (hcrit : ∀ x, x ∈ crit ↔ f x ∈ Ioo a b ∧ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x) {c₂ c₃ : ℝ}
    (hc : a < c₂ ∧ c₂ < c₃ ∧ c₃ < b)
    (hband : ∀ y, f y ∈ Icc c₂ c₃ → ∀ p (hp : p ∈ crit),
      y ∉ closure ((D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R'))
    {γ : ℝ → M} (hγ : isLevelLoop I f c₂ γ) {Hm : ℝ → ℝ → M}
    (hH : isLevelHomotopy f c₂ Hm γ (fun _ => γ 0)) {ε : ℝ} (hε : 0 < ε)
    (hεc : 64 * ε < c₃ - c₂) :
    ∃ (f₁ : M → ℝ) (q r : M) (D₁ : GradientLikeStrip I f₁ a b (insert q (insert r crit)))
      (K : Set M), IsCompact K ∧ K ⊆ f ⁻¹' Ioo c₂ c₃ ∧
      (∀ x, x ∉ K → f₁ x = f x ∧ D₁.V x = D.V x) ∧
      ModifiedWithin f c₂ c₃ f₁ ∧ MorseStrip I f₁ a b ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f₁ x ↔ DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x ∨ x = q ∨ x = r) ∧
      q ∈ K ∧ r ∈ K ∧ c₂ + (c₃ - c₂) / 8 < f₁ q ∧ f₁ q < f₁ r ∧
      f₁ r < c₃ - (c₃ - c₂) / 8 ∧
      morseIndex I f₁ q = 2 ∧ morseIndex I f₁ r = 3 ∧
      (∀ x, DifferentialGeometry.Topology.Morse.IsCriticalPointAt I f x → morseIndex I f₁ x = morseIndex I f x) ∧
      (∀ x (hx : x ∈ crit),
        (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).χ =
            (D.chart x hx).χ ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).k =
            (D.chart x hx).k ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R =
            (D.chart x hx).R ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).R' =
            (D.chart x hx).R' ∧
          (D₁.chart x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))).r₀ =
            (D.chart x hx).r₀ ∧
          D₁.rm x (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)) = D.rm x hx) ∧
      (∀ x (hx : x ∈ insert q (insert r crit)), x = q ∨ x = r →
        (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R' ⊆ K ∧
        ∀ y ∈ (D₁.chart x hx).χ '' Metric.ball 0 (D₁.chart x hx).R', |f₁ y - f₁ x| < ε) ∧
      ∃ (hkq : (D₁.chart q (Finset.mem_insert_self q _)).k = 2) (ε' : ℝ), 0 < ε' ∧ ε' ≤ ε ∧
        2 * ε' < f₁ r - f₁ q ∧
        (D₁.chart q (Finset.mem_insert_self q _)).r₀ ^ 2 < 2 * ε' ∧
        8 * ε' < D₁.rm q (Finset.mem_insert_self q _) ^ 2 ∧
        leftLoop D₁ q (Finset.mem_insert_self q _) hkq ε' c₂ = γ ∧
        ∀ y ∈ (D₁.chart q (Finset.mem_insert_self q _)).leftModelSphere ε',
          ∀ s ∈ Icc 0 (f₁ q - ε' - c₂), ∀ x (hx : x ∈ insert q (insert r crit)),
            D₁.flow s ((D₁.chart q (Finset.mem_insert_self q _)).χ y) ∉
              D₁.closedSmallBall x hx := by
  exact DifferentialGeometry.Topology.Morse.exists_two_critical_points_along_loop h5 hf D hcrit hc hband hγ hH hε hεc

theorem hessian_diagModel {F : (Fin n → ℝ) → ℝ} {g : ℝ → ℝ} (i₀ : Fin n) (w : Fin n → ℝ)
    (t : ℝ) (hg : ContDiff ℝ ∞ g) (hgt : deriv g t = 0) (hg2 : deriv (deriv g) t ≠ 0)
    (hw : ∀ j, j ≠ i₀ → w j ≠ 0)
    (hF : F =ᶠ[𝓝 (t • Pi.single i₀ (1 : ℝ))]
      fun y => g (y i₀) + ∑ j, (if j = i₀ then 0 else w j * y j ^ 2)) :
    fderiv ℝ F (t • Pi.single i₀ (1 : ℝ)) = 0 ∧
      (QuadraticMap.associated (R := ℝ)
        (DifferentialGeometry.Topology.Morse.chartHessianAt F (t • Pi.single i₀ (1 : ℝ)))).SeparatingLeft ∧
      sigNeg (DifferentialGeometry.Topology.Morse.chartHessianAt F (t • Pi.single i₀ (1 : ℝ))) =
        {j | j ≠ i₀ ∧ w j < 0}.ncard + (if deriv (deriv g) t < 0 then 1 else 0) := by
  exact DifferentialGeometry.Topology.Morse.hessian_add_sum_sq i₀ w t hg hgt hg2 hw hF

theorem exists_levelAnnulus (h5 : 5 ≤ n) (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit) {c c' : ℝ} (hcc' : c < c') (hab : a < c ∧ c' < b)
    (hband : ∀ y, f y ∈ Icc c c' → ∀ p (hp : p ∈ crit), y ∉ D.closedSmallBall p hp)
    {γ β : ℝ → M} (hγ : isLevelLoop I f c γ) (hβ : isLevelLoop I f c' β) {Hm : ℝ → ℝ → M}
    (hH : isLevelHomotopy f c Hm γ (fun θ => D.flow (c' - c) (β θ))) :
    ∃ A : ℝ → ℝ → M, isLevelAnnulus D c c' A γ β := by
  exact DifferentialGeometry.Topology.Morse.exists_level_annulus h5 hf D hcc' hab hband hγ hβ hH

theorem exists_local_param_retraction {A : ℝ → ℝ → M}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry A)) (hper : ∀ θ s, A (θ + 1) s = A θ s)
    (hinj : ∀ θ θ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, A θ s = A θ' s' →
      s = s' ∧ ∃ k : ℤ, θ' = θ + k)
    (hrank : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) : Fin n → ℝ)])
    {θ₀ s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U : Set M, IsOpen U ∧ A θ₀ s₀ ∈ U ∧ ∃ Θ : M → ℝ × ℝ,
      ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ Θ U ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ U → ∃ k : ℤ, Θ (A θ s) = (θ + k, s) := by
  exact DifferentialGeometry.Topology.Manifold.exists_local_param_retraction_periodic hA hper hinj hrank hs₀

theorem exists_local_extension_along_annulus {A : ℝ → ℝ → M}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry A)) (hper : ∀ θ s, A (θ + 1) s = A θ s)
    (hinj : ∀ θ θ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, A θ s = A θ' s' →
      s = s' ∧ ∃ k : ℤ, θ' = θ + k)
    (hrank : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) : Fin n → ℝ)])
    {W₀ : ℝ → ℝ → (Fin n → ℝ)}
    (hW₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun z : ℝ × ℝ => (⟨A z.1 z.2, W₀ z.1 z.2⟩ : TangentBundle I M)))
    (hW₀per : ∀ θ s, W₀ (θ + 1) s = W₀ θ s) {θ₀ s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) :
    ∃ U : Set M, IsOpen U ∧ A θ₀ s₀ ∈ U ∧ ∃ W : (x : M) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
        (fun x => (⟨x, W x⟩ : TangentBundle I M)) U ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ U → W (A θ s) = W₀ θ s := by
  exact DifferentialGeometry.Bundle.exists_local_section_extension_along_annulus hA hper hinj hrank hW₀ hW₀per hs₀

theorem exists_extension_along_annulus [SigmaCompactSpace M] {A : ℝ → ℝ → M}
    (hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (uncurry A)) (hper : ∀ θ s, A (θ + 1) s = A θ s)
    (hinj : ∀ θ θ', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, A θ s = A θ' s' →
      s = s' ∧ ∃ k : ℤ, θ' = θ + k)
    (hrank : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ) I (fun θ' => A θ' s) θ (1 : ℝ) : Fin n → ℝ),
        (mfderiv 𝓘(ℝ, ℝ) I (fun s' => A θ s') s (1 : ℝ) : Fin n → ℝ)])
    {W₀ : ℝ → ℝ → (Fin n → ℝ)}
    (hW₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun z : ℝ × ℝ => (⟨A z.1 z.2, W₀ z.1 z.2⟩ : TangentBundle I M)))
    (hW₀per : ∀ θ s, W₀ (θ + 1) s = W₀ θ s) {O : Set M} (hO : IsOpen O)
    (hAO : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, A θ s ∈ O) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport W) ∧ tsupport W ⊆ O ∧ ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, W (A θ s) = W₀ θ s := by
  exact DifferentialGeometry.Bundle.exists_compactly_supported_section_extension_along_annulus hA hper hinj hrank hW₀ hW₀per hO hAO

theorem exists_levelTangent_extension [SigmaCompactSpace M] (hf : MorseStrip I f a b)
    (D : GradientLikeStrip I f a b crit) {c c' : ℝ} (hcc' : c < c') (hab : a < c ∧ c' < b)
    (hband : ∀ y, f y ∈ Icc c c' → ∀ p (hp : p ∈ crit),
      y ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')
    {A : ℝ → ℝ → M} {γ β : ℝ → M} (hA : isLevelAnnulus D c c' A γ β)
    {W₀ : ℝ → ℝ → (Fin n → ℝ)}
    (hW₀ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞
      (fun z : ℝ × ℝ => (⟨A z.1 z.2, W₀ z.1 z.2⟩ : TangentBundle I M)))
    (hW₀per : ∀ θ s, W₀ (θ + 1) s = W₀ θ s)
    (hW₀f : ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1,
      mfderiv I 𝓘(ℝ, ℝ) f (A θ s) (W₀ θ s : TangentSpace I (A θ s)) = 0)
    (hW₀end : ∃ η > 0, ∀ θ s, s ∈ Icc 0 η ∪ Icc (1 - η) 1 → W₀ θ s = 0) :
    ∃ W : (x : M) → TangentSpace I x,
      ContMDiff I (I.prod 𝓘(ℝ, Fin n → ℝ)) ∞ (fun x => (⟨x, W x⟩ : TangentBundle I M)) ∧
      IsCompact (tsupport W) ∧ tsupport W ⊆ f ⁻¹' Ioo c c' ∧
      (∀ p (hp : p ∈ crit),
        Disjoint (tsupport W) ((D.chart p hp).χ '' {y | morseNorm n y ≤ D.rm p hp})) ∧
      (∀ x, mfderiv I 𝓘(ℝ, ℝ) f x (W x) = 0) ∧
      ∀ θ, ∀ s ∈ Icc (0 : ℝ) 1, W (A θ s) = W₀ θ s := by
  exact DifferentialGeometry.Topology.Morse.exists_levelTangent_extension hf D hcc' hab hband hA hW₀ hW₀per hW₀f hW₀end

theorem exists_isotopyField [SigmaCompactSpace M] (hf : MorseStrip I f a b) (D : GradientLikeStrip I f a b crit)
    {c c' : ℝ} (hcc' : c < c') (hab : a < c ∧ c' < b)
    (hband : ∀ y, f y ∈ Icc c c' → ∀ p (hp : p ∈ crit),
      y ∉ (D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R')
    {A : ℝ → ℝ → M} {γ β : ℝ → M} (hA : isLevelAnnulus D c c' A γ β) :
    ∃ D₂ : GradientLikeStrip I f a b crit,
      (∀ p hp, (D₂.chart p hp).χ = (D.chart p hp).χ ∧ (D₂.chart p hp).k = (D.chart p hp).k ∧
        (D₂.chart p hp).R = (D.chart p hp).R ∧ (D₂.chart p hp).R' = (D.chart p hp).R' ∧
        (D₂.chart p hp).r₀ = (D.chart p hp).r₀) ∧
      (∀ p hp, D₂.rm p hp = D.rm p hp) ∧
      (∃ K : Set M, IsCompact K ∧ K ⊆ f ⁻¹' Ioo c c' ∧ ∀ x, x ∉ K → D₂.V x = D.V x) ∧
      ∀ θ, D₂.flow (c' - c) (β θ) = γ θ := by
  exact DifferentialGeometry.Topology.Morse.exists_gradientLike_flow_eq_of_level_annulus hf D hcc' hab hband hA

end Birth

end

end IndexOnePartner

end DifferentialGeometry.Topology
