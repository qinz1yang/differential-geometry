module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative
public import DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.ChartBridge
public import DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity

@[expose] public section

noncomputable section

open Set Function
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def chartChristoffelBracketOfGram
    (G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (i j l : Fin (Module.finrank ℝ E)) (p : ℝ × E) : ℝ :=
  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) i
      (fun y => G (p.1, y) l j) p.2 +
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
      (fun y => G (p.1, y) l i) p.2 -
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) l
      (fun y => G (p.1, y) i j) p.2

def chartChristoffelOfGram
    (G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (i j k : Fin (Module.finrank ℝ E)) (p : ℝ × E) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin (Module.finrank ℝ E),
    (G p)⁻¹ k l * chartChristoffelBracketOfGram G i j l p

def chartRiemannTensorOfGram
    (G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (i j k l : Fin (Module.finrank ℝ E)) (p : ℝ × E) : ℝ :=
  DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) j
      (fun y => chartChristoffelOfGram G i k l (p.1, y)) p.2 -
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) k
      (fun y => chartChristoffelOfGram G i j l (p.1, y)) p.2 +
    (∑ m : Fin (Module.finrank ℝ E),
      (chartChristoffelOfGram G j m l p * chartChristoffelOfGram G i k m p -
        chartChristoffelOfGram G k m l p * chartChristoffelOfGram G i j m p))

def chartRicciTensorOfGram
    (G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (i k : Fin (Module.finrank ℝ E)) (p : ℝ × E) : ℝ :=
  ∑ j : Fin (Module.finrank ℝ E), chartRiemannTensorOfGram G i j k j p

def chartScalarOfGram
    (G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (p : ℝ × E) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
    (G p)⁻¹ i j * chartRicciTensorOfGram G i j p

private theorem partialDeriv_eq_fderivWithin_of_isOpen'
    {U : Set E} (hU : IsOpen U) (u : E → ℝ)
    (q : Fin (Module.finrank ℝ E)) {y : E} (hy : y ∈ U) :
    DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q u y =
      fderivWithin ℝ u U y
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q) := by
  rw [DifferentialGeometry.Tensor.Coordinates.partialDeriv,
    fderivWithin_of_isOpen hU hy]

omit [FiniteDimensional ℝ E] in
theorem contDiffWithinAt_det_of_entries
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} {p : ℝ × E}
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => (G q).det) (S ×ˢ U) p := by
  classical
  have hexp : (fun q : ℝ × E => (G q).det) =
      fun q : ℝ × E => ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        (Equiv.Perm.sign σ : ℝ) * ∏ k, G q (σ k) k := by
    funext q
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  refine ContDiffWithinAt.sum (fun σ _ => ?_)
  exact contDiffWithinAt_const.mul (contDiffWithinAt_prod (fun k _ => hG (σ k) k))

omit [FiniteDimensional ℝ E] in
theorem contDiffWithinAt_adjugate_of_entries
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} {p : ℝ × E}
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p)
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => (G q).adjugate a b) (S ×ˢ U) p := by
  classical
  have hexp : (fun q : ℝ × E => (G q).adjugate a b) =
      fun q : ℝ × E => ((G q).updateRow b (Pi.single a (1 : ℝ))).det := by
    funext q
    exact Matrix.adjugate_apply _ _ _
  rw [hexp]
  refine contDiffWithinAt_det_of_entries (S := S) (U := U) ?_
  intro i j
  by_cases hij : i = b
  · subst hij
    simpa only [Matrix.updateRow_self] using
      (contDiffWithinAt_const (c := (Pi.single (M := fun _ : Fin (Module.finrank ℝ E) => ℝ) a (1 : ℝ)) j)
        (x := p) (s := S ×ˢ U))
  · simpa only [Matrix.updateRow_ne hij] using hG i j

omit [FiniteDimensional ℝ E] in
theorem contDiffWithinAt_inv_entry_of_entries
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} {p : ℝ × E}
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p)
    (hdet : (G p).det ≠ 0) (k l : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => (G q)⁻¹ k l) (S ×ˢ U) p := by
  classical
  have hcongr : (fun q : ℝ × E => (G q)⁻¹ k l) =
      fun q : ℝ × E => ((G q).det)⁻¹ * (G q).adjugate k l := by
    funext q
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  rw [hcongr]
  exact ((contDiffWithinAt_det_of_entries hG).inv hdet).mul
    (contDiffWithinAt_adjugate_of_entries hG k l)

omit [FiniteDimensional ℝ E] in
theorem contDiffWithinAt_inv_of_entries
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} {p : ℝ × E}
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p)
    (hdet : (G p).det ≠ 0) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => (G q)⁻¹) (S ×ˢ U) p := by
  change ContDiffWithinAt ℝ ∞
    (fun q : ℝ × E => (fun a b : Fin (Module.finrank ℝ E) => (G q)⁻¹ a b)) (S ×ˢ U) p
  rw [contDiffWithinAt_pi]
  intro k
  rw [contDiffWithinAt_pi]
  intro l
  exact contDiffWithinAt_inv_entry_of_entries hG hdet k l

theorem contDiffWithinAt_partialDeriv
    {Ψ : ℝ × E → ℝ} {S : Set ℝ} {U : Set E} (hU : IsOpen U) {p : ℝ × E}
    (hp : p ∈ S ×ˢ U)
    (hΨ : ContDiffWithinAt ℝ ∞ Ψ (S ×ˢ U) p)
    (q : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞
      (fun p : ℝ × E =>
        DifferentialGeometry.Tensor.Coordinates.partialDeriv (E := E) q
          (fun y => Ψ (p.1, y)) p.2) (S ×ˢ U) p := by
  obtain ⟨s₀, y₀⟩ := p
  have hy₀ : y₀ ∈ U := hp.2
  have hst : S ×ˢ U ⊆ (fun p : ℝ × E => p.2) ⁻¹' U := fun p hp => hp.2
  have hf : ContDiffWithinAt ℝ ∞
      (Function.uncurry (fun (p : ℝ × E) (y : E) => Ψ (p.1, y)))
      ((S ×ˢ U) ×ˢ U) (((s₀, y₀) : ℝ × E), y₀) := by
    have huncurry : (Function.uncurry (fun (p : ℝ × E) (y : E) => Ψ (p.1, y))) =
        Ψ ∘ (fun z : (ℝ × E) × E => (z.1.1, z.2)) := by
      funext z; rfl
    rw [huncurry]
    refine hΨ.comp (((s₀, y₀) : ℝ × E), y₀)
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffWithinAt) ?_
    rintro z ⟨⟨hz1, -⟩, hz2⟩
    exact ⟨hz1, hz2⟩
  have hg : ContDiffWithinAt ℝ ∞ (fun p : ℝ × E => p.2) (S ×ˢ U) (s₀, y₀) :=
    contDiffWithinAt_snd
  have hk : ContDiffWithinAt ℝ ∞
      (fun _ : ℝ × E =>
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) q) (S ×ˢ U) (s₀, y₀) :=
    contDiffWithinAt_const
  have hfd := hf.fderivWithin_apply hg hk hU.uniqueDiffOn (le_refl _) hp hst
  exact hfd.congr
    (fun p hp => partialDeriv_eq_fderivWithin_of_isOpen' hU _ q hp.2)
    (partialDeriv_eq_fderivWithin_of_isOpen' hU _ q hy₀)

theorem contDiffWithinAt_chartChristoffelBracketOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U) {p : ℝ × E} (hp : p ∈ S ×ˢ U)
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p)
    (i j l : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => chartChristoffelBracketOfGram G i j l q)
      (S ×ˢ U) p := by
  unfold chartChristoffelBracketOfGram
  exact ((contDiffWithinAt_partialDeriv hU hp (hG l j) i).add
    (contDiffWithinAt_partialDeriv hU hp (hG l i) j)).sub
    (contDiffWithinAt_partialDeriv hU hp (hG i j) l)

theorem contDiffWithinAt_chartChristoffelOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U) {p : ℝ × E} (hp : p ∈ S ×ˢ U)
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p)
    (hdet : (G p).det ≠ 0) (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => chartChristoffelOfGram G i j k q)
      (S ×ˢ U) p := by
  unfold chartChristoffelOfGram
  refine contDiffWithinAt_const.mul (ContDiffWithinAt.sum (fun l _ => ?_))
  exact (contDiffWithinAt_inv_entry_of_entries hG hdet k l).mul
    (contDiffWithinAt_chartChristoffelBracketOfGram hU hp hG i j l)

theorem contDiffWithinAt_chartRiemannTensorOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U) {p : ℝ × E} (hp : p ∈ S ×ˢ U)
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p)
    (hdet : (G p).det ≠ 0) (i j k l : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => chartRiemannTensorOfGram G i j k l q)
      (S ×ˢ U) p := by
  unfold chartRiemannTensorOfGram
  refine ((contDiffWithinAt_partialDeriv hU hp
      (contDiffWithinAt_chartChristoffelOfGram hU hp hG hdet i k l) j).sub
    (contDiffWithinAt_partialDeriv hU hp
      (contDiffWithinAt_chartChristoffelOfGram hU hp hG hdet i j l) k)).add ?_
  refine ContDiffWithinAt.sum (fun m _ => ?_)
  exact ((contDiffWithinAt_chartChristoffelOfGram hU hp hG hdet j m l).mul
      (contDiffWithinAt_chartChristoffelOfGram hU hp hG hdet i k m)).sub
    ((contDiffWithinAt_chartChristoffelOfGram hU hp hG hdet k m l).mul
      (contDiffWithinAt_chartChristoffelOfGram hU hp hG hdet i j m))

theorem contDiffWithinAt_chartRicciTensorOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U) {p : ℝ × E} (hp : p ∈ S ×ˢ U)
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p)
    (hdet : (G p).det ≠ 0) (i k : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => chartRicciTensorOfGram G i k q)
      (S ×ˢ U) p := by
  unfold chartRicciTensorOfGram
  exact ContDiffWithinAt.sum (fun j _ =>
    contDiffWithinAt_chartRiemannTensorOfGram hU hp hG hdet i j k j)

theorem contDiffWithinAt_chartScalarOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U) {p : ℝ × E} (hp : p ∈ S ×ˢ U)
    (hG : ∀ a b, ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) p)
    (hdet : (G p).det ≠ 0) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × E => chartScalarOfGram G q) (S ×ˢ U) p := by
  unfold chartScalarOfGram
  exact ContDiffWithinAt.sum (fun i _ => ContDiffWithinAt.sum (fun j _ =>
    (contDiffWithinAt_inv_entry_of_entries hG hdet i j).mul
      (contDiffWithinAt_chartRicciTensorOfGram hU hp hG hdet i j)))

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_det_of_entries
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => (G q).det) (S ×ˢ U) := by
  intro p hp
  exact contDiffWithinAt_det_of_entries (S := S) (U := U) (p := p)
    (fun a b => (hG a b).contDiffWithinAt hp)

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_adjugate_of_entries
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U))
    (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => (G q).adjugate a b) (S ×ˢ U) := by
  intro p hp
  exact contDiffWithinAt_adjugate_of_entries (S := S) (U := U) (p := p)
    (fun a b => (hG a b).contDiffWithinAt hp) a b

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_inv_entry_of_entries
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (G p).det ≠ 0) (a b : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => (G q)⁻¹ a b) (S ×ˢ U) := by
  intro p hp
  exact contDiffWithinAt_inv_entry_of_entries (S := S) (U := U) (p := p)
    (fun a b => (hG a b).contDiffWithinAt hp) (hdet p hp) a b

omit [FiniteDimensional ℝ E] in
theorem contDiffOn_inv_of_entries
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E}
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (G p).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => (G q)⁻¹) (S ×ˢ U) := by
  change ContDiffOn ℝ ∞
    (fun q : ℝ × E => (fun a b : Fin (Module.finrank ℝ E) => (G q)⁻¹ a b)) (S ×ˢ U)
  rw [contDiffOn_pi]
  intro a
  rw [contDiffOn_pi]
  intro b
  exact contDiffOn_inv_entry_of_entries hG hdet a b

theorem contDiffOn_chartChristoffelOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (G p).det ≠ 0) (i j k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartChristoffelOfGram G i j k q) (S ×ˢ U) := by
  intro p hp
  exact contDiffWithinAt_chartChristoffelOfGram hU hp
    (fun a b => (hG a b).contDiffWithinAt hp) (hdet p hp) i j k

theorem contDiffOn_chartRiemannTensorOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (G p).det ≠ 0) (i j k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartRiemannTensorOfGram G i j k l q) (S ×ˢ U) := by
  intro p hp
  exact contDiffWithinAt_chartRiemannTensorOfGram hU hp
    (fun a b => (hG a b).contDiffWithinAt hp) (hdet p hp) i j k l

theorem contDiffOn_chartRicciTensorOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (G p).det ≠ 0) (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartRicciTensorOfGram G i k q) (S ×ˢ U) := by
  intro p hp
  exact contDiffWithinAt_chartRicciTensorOfGram hU hp
    (fun a b => (hG a b).contDiffWithinAt hp) (hdet p hp) i k

theorem contDiffOn_chartScalarOfGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (G p).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartScalarOfGram G q) (S ×ˢ U) := by
  intro p hp
  exact contDiffWithinAt_chartScalarOfGram hU hp
    (fun a b => (hG a b).contDiffWithinAt hp) (hdet p hp)

theorem contDiffOn_chartCurvature_of_contDiffOn_chartGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (G p).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => (G q)⁻¹) (S ×ˢ U) ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × E => (G q).det) (S ×ˢ U) ∧
    (∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => (G q).adjugate a b) (S ×ˢ U)) ∧
    (∀ i j k, ContDiffOn ℝ ∞ (fun q : ℝ × E => chartChristoffelOfGram G i j k q) (S ×ˢ U)) ∧
    (∀ i j k l, ContDiffOn ℝ ∞ (fun q : ℝ × E => chartRiemannTensorOfGram G i j k l q) (S ×ˢ U)) ∧
    (∀ i k, ContDiffOn ℝ ∞ (fun q : ℝ × E => chartRicciTensorOfGram G i k q) (S ×ˢ U)) ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartScalarOfGram G q) (S ×ˢ U) := by
  have hEntry : ∀ a b, ContDiffOn ℝ ∞ (fun q : ℝ × E => G q a b) (S ×ˢ U) := by
    intro a b
    exact (contDiffOn_pi.mp (contDiffOn_pi.mp hG a) b)
  refine ⟨contDiffOn_inv_of_entries hEntry hdet, contDiffOn_det_of_entries hEntry, ?_, ?_, ?_, ?_,
    contDiffOn_chartScalarOfGram hU hEntry hdet⟩
  · intro a b
    exact contDiffOn_adjugate_of_entries hEntry a b
  · intro i j k
    exact contDiffOn_chartChristoffelOfGram hU hEntry hdet i j k
  · intro i j k l
    exact contDiffOn_chartRiemannTensorOfGram hU hEntry hdet i j k l
  · intro i k
    exact contDiffOn_chartRicciTensorOfGram hU hEntry hdet i k


theorem contDiffOn_chartRiemannTensor_of_contDiffOn_chartGram
    {G : ℝ × E → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ}
    {S : Set ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G (S ×ˢ U))
    (hdet : ∀ p ∈ S ×ˢ U, (G p).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E => (G q)⁻¹) (S ×ˢ U) ∧
    (∀ i j k, ContDiffOn ℝ ∞ (fun q : ℝ × E => chartChristoffelOfGram G i j k q) (S ×ˢ U)) ∧
    (∀ i j k l, ContDiffOn ℝ ∞ (fun q : ℝ × E => chartRiemannTensorOfGram G i j k l q) (S ×ˢ U)) ∧
    (∀ i k, ContDiffOn ℝ ∞ (fun q : ℝ × E => chartRicciTensorOfGram G i k q) (S ×ˢ U)) ∧
    ContDiffOn ℝ ∞ (fun q : ℝ × E => chartScalarOfGram G q) (S ×ˢ U) := by
  obtain ⟨hinv, -, -, hchr, hriem, hric, hscal⟩ :=
    contDiffOn_chartCurvature_of_contDiffOn_chartGram hU hG hdet
  exact ⟨hinv, hchr, hriem, hric, hscal⟩


section ChartRiemannTensorRegularity

open Bundle
open DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff BigOperators

variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem chartRiemannTensor_contDiffAt
    (g : Real -> SmoothRiemannianMetric I M)
    (a b : Real) (x0 : M)
    (hsmooth : ∀ x : M, ∀ i j : Fin (Module.finrank Real E),
      ContMDiffOn ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) ∞
        (fun p : Real × M => chartGramMatrix (I := I) (g p.1) x p.2 i j)
        (Set.Ioo a b ×ˢ
          (trivializationAt E (TangentSpace I) x).baseSet))
    {t : Real} {y : E} (ht : t ∈ Set.Ioo a b)
    (hy : y ∈ interior (extChartAt I x0).target)
    (i j k l : Fin (Module.finrank Real E)) :
    ContDiffAt Real ∞
      (fun q : Real × E =>
        chartRiemannTensor (I := I) (g q.1) x0 i j k l q.2) (t, y) := by
  let G : Real -> E -> (Fin (Module.finrank Real E) ->
      Fin (Module.finrank Real E) -> Real) :=
    fun s z => chartGramPi (I := I) (g s) x0 z
  let U : Set (Real × E) :=
    Set.Ioo a b ×ˢ interior (extChartAt I x0).target
  have hG : ContDiffOn Real ∞ (Function.uncurry G) U := by
    refine contDiffOn_pi.mpr fun r => contDiffOn_pi.mpr fun s => ?_
    exact (DifferentialGeometry.Geometry.Metric.chartGramOnE_jointContDiffOn (I := I) g a b x0 hsmooth r s).congr
      fun _ _ => rfl
  have hD1 : ContDiffOn Real ∞
      (Function.uncurry (fun s z => fderiv Real (G s) z)) U :=
    spatialFDeriv_contDiffOn isOpen_Ioo.uniqueDiffOn isOpen_interior hG
  have hD2 : ContDiffOn Real ∞
      (Function.uncurry
        (fun s z => fderiv Real (fun w => fderiv Real (G s) w) z)) U :=
    spatialFDeriv_contDiffOn isOpen_Ioo.uniqueDiffOn isOpen_interior hD1
  have hjetOn : ContDiffOn Real ∞
      (fun q : Real × E => jet2 (G q.1) q.2) U := by
    simpa [jet2, Function.uncurry] using hG.prodMk (hD1.prodMk hD2)
  have hmem : (t, y) ∈ U := ⟨ht, hy⟩
  have hUnhd : U ∈ nhds (t, y) :=
    (isOpen_Ioo.prod isOpen_interior).mem_nhds hmem
  have hjet : ContDiffAt Real ∞
      (fun q : Real × E => jet2 (G q.1) q.2) (t, y) :=
    hjetOn.contDiffAt hUnhd
  have hx :
      (extChartAt I x0).symm y ∈
        (trivializationAt E (TangentSpace I) x0).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source,
      ← extChartAt_source_eq_chartAt_source (I := I)]
    exact (extChartAt I x0).map_target (interior_subset hy)
  have hmat :
      Matrix.of (jet2 (G t) y).1 =
        chartGramMatrix (I := I) (g t) x0 ((extChartAt I x0).symm y) := by
    ext r s
    simp [G, jet2, chartGramPi, chartGramOnE_def]
  have hdet : (Matrix.of (jet2 (G t) y).1).det ≠ 0 := by
    rw [hmat]
    exact ne_of_gt (chartGramMatrix_det_pos (I := I) (g t) x0 hx)
  have houter : ContDiffAt Real ∞
      (fun p : MatJet E (Module.finrank Real E) =>
        jetRiemann (chartModelBasis E) p i j k l)
      (jet2 (G t) y) :=
    contDiffAt_jetRiemann (chartModelBasis E) hdet i j k l
  have hmodel : ContDiffAt Real ∞
      (fun q : Real × E =>
        jetRiemann (chartModelBasis E) (jet2 (G q.1) q.2) i j k l)
      (t, y) := by
    apply (houter.comp (t, y) hjet).congr_of_eventuallyEq
    · exact Filter.Eventually.of_forall fun _ => rfl
  have heq :
      (fun q : Real × E =>
        chartRiemannTensor (I := I) (g q.1) x0 i j k l q.2) =ᶠ[nhds (t, y)]
      (fun q : Real × E =>
        jetRiemann (chartModelBasis E) (jet2 (G q.1) q.2) i j k l) := by
    filter_upwards [hUnhd] with q hq
    have hStatic : ContDiffOn Real ∞
        (chartGramPi (I := I) (g q.1) x0)
        (interior (extChartAt I x0).target) := by
      refine contDiffOn_pi.mpr fun r => contDiffOn_pi.mpr fun s => ?_
      exact (chartGramOnE_contDiffOn (I := I) (g q.1) x0 r s).mono
        interior_subset
    have hAt : ContDiffAt Real ∞
        (chartGramPi (I := I) (g q.1) x0) q.2 :=
      hStatic.contDiffAt (isOpen_interior.mem_nhds hq.2)
    have hDiff : DifferentiableAt Real
        (chartGramPi (I := I) (g q.1) x0) q.2 :=
      hAt.differentiableAt (by simp)
    have hDiffNhd : ∀ᶠ z in nhds q.2,
        DifferentiableAt Real (chartGramPi (I := I) (g q.1) x0) z := by
      filter_upwards [isOpen_interior.mem_nhds hq.2] with z hz
      exact (hStatic.contDiffAt (isOpen_interior.mem_nhds hz)).differentiableAt
        (by simp)
    have hDiff2 : DifferentiableAt Real
        (fun z => fderiv Real (chartGramPi (I := I) (g q.1) x0) z) q.2 :=
      (hAt.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
    simpa [G] using
      chartRiemann_eq_jet (I := I) (g q.1) x0 hq.2 hDiff hDiffNhd hDiff2 i j k l
  exact hmodel.congr_of_eventuallyEq heq

end ChartRiemannTensorRegularity

end DifferentialGeometry.Geometry.Curvature
