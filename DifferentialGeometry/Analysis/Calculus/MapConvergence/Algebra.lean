module

public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Set
open scoped ContDiff

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace Real E']

theorem mapCInfConvergence_mul {U : Set E'} (hU : IsOpen U)
    {u v : Nat → E' → Real} {uinf vinf : E' → Real}
    (hu : MapCInfConvergenceOnCompacts U u uinf) (hv : MapCInfConvergenceOnCompacts U v vinf)
    (huc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (u k) U)
    (huinfc : ContDiffOn Real (∞ : WithTop ℕ∞) uinf U)
    (hvc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (v k) U)
    (hvinfc : ContDiffOn Real (∞ : WithTop ℕ∞) vinf U) :
    MapCInfConvergenceOnCompacts U (fun k x => u k x * v k x) (fun x => uinf x * vinf x) := by
  have hpair := mapCInfConvergence_prodMk hU hu hv huc huinfc hvc hvinfc
  have hmulc : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun q : Real × Real => q.1 * q.2) Set.univ :=
    contDiff_mul.contDiffOn
  have hcomp := MapCInfConvergenceOnCompacts.comp hU isOpen_univ hpair
    (mapCInfConvergence_const (U := (Set.univ : Set (Real × Real)))
      (fun q : Real × Real => q.1 * q.2))
    (fun k => (huc k).prodMk (hvc k)) (huinfc.prodMk hvinfc)
    (fun _ => hmulc) hmulc (Set.mapsTo_univ _ _) (fun _ => Set.mapsTo_univ _ _)
  exact hcomp

theorem mapCInfConvergence_inv {U : Set E'} (hU : IsOpen U)
    {u : Nat → E' → Real} {uinf : E' → Real} {δ : Real} (hδ : 0 < δ)
    (hu : MapCInfConvergenceOnCompacts U u uinf)
    (huc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (u k) U)
    (huinfc : ContDiffOn Real (∞ : WithTop ℕ∞) uinf U)
    (hlow : ∀ k, ∀ y ∈ U, δ < u k y)
    (hlowinf : ∀ y ∈ U, δ < uinf y) :
    MapCInfConvergenceOnCompacts U (fun k y => (u k y)⁻¹) (fun y => (uinf y)⁻¹) := by
  have hinvc : ContDiffOn Real (∞ : WithTop ℕ∞)
      (Inv.inv : Real → Real) (Set.Ioi δ) :=
    ContDiffOn.mono (contDiffOn_inv Real)
      (fun t ht => Set.mem_compl_singleton_iff.mpr (ne_of_gt (lt_trans hδ ht)))
  have hcomp := MapCInfConvergenceOnCompacts.comp hU isOpen_Ioi hu
    (mapCInfConvergence_const (U := Set.Ioi δ) (Inv.inv : Real → Real))
    huc huinfc (fun _ => hinvc) hinvc
    (fun y hy => hlowinf y hy) (fun k y hy => hlow k y hy)
  exact hcomp

end CheegerGromovCompactness
end DifferentialGeometry

noncomputable section
open Set

namespace DifferentialGeometry.CheegerGromovCompactness

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem MapCInfConvergenceOnCompacts.const_add {U : Set P}
    {f : ℕ → P → E} {fInf : P → E}
    (h : MapCInfConvergenceOnCompacts U f fInf) (a : E) :
    MapCInfConvergenceOnCompacts U (fun k z => a + f k z) (fun z => a + fInf z) := by
  intro K hK hKU p ε hε
  obtain ⟨N, hN⟩ := h K hK hKU p ε hε
  refine ⟨N, fun k hk j hj z hz => ?_⟩
  simpa only [mapDerivNorm, add_sub_add_left_eq_sub] using hN k hk j hj z hz

end DifferentialGeometry.CheegerGromovCompactness
end

namespace DifferentialGeometry.Analysis

open Set
open scoped ContDiff
open DifferentialGeometry.CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem MapCInfConvergenceOnCompacts.add_on_open {V : Set E}
    {f g : ℕ → E → ℝ} {f₀ g₀ : E → ℝ} (hV : IsOpen V)
    (hf : MapCInfConvergenceOnCompacts V f f₀)
    (hg : MapCInfConvergenceOnCompacts V g g₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) V) (hf₀c : ContDiffOn ℝ ∞ f₀ V)
    (hgc : ∀ n, ContDiffOn ℝ ∞ (g n) V) (hg₀c : ContDiffOn ℝ ∞ g₀ V) :
    MapCInfConvergenceOnCompacts V (fun n y => f n y + g n y)
      (fun y => f₀ y + g₀ y) := by
  have hp := mapCInfConvergence_prodMk hV hf hg hfc hf₀c hgc hg₀c
  have haddc : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 + z.2) Set.univ :=
    contDiffOn_fst.add contDiffOn_snd
  have hcomp := MapCInfConvergenceOnCompacts.comp hV isOpen_univ hp
    (mapCInfConvergence_const (U := (Set.univ : Set (ℝ × ℝ)))
      (fun z : ℝ × ℝ => z.1 + z.2))
    (fun n => (hfc n).prodMk (hgc n)) (hf₀c.prodMk hg₀c)
    (fun _ => haddc) haddc (Set.mapsTo_univ _ _) (fun _ => Set.mapsTo_univ _ _)
  exact hcomp

theorem MapCInfConvergenceOnCompacts.sub_on_open {V : Set E}
    {f g : ℕ → E → ℝ} {f₀ g₀ : E → ℝ} (hV : IsOpen V)
    (hf : MapCInfConvergenceOnCompacts V f f₀)
    (hg : MapCInfConvergenceOnCompacts V g g₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) V) (hf₀c : ContDiffOn ℝ ∞ f₀ V)
    (hgc : ∀ n, ContDiffOn ℝ ∞ (g n) V) (hg₀c : ContDiffOn ℝ ∞ g₀ V) :
    MapCInfConvergenceOnCompacts V (fun n y => f n y - g n y)
      (fun y => f₀ y - g₀ y) := by
  have hp := mapCInfConvergence_prodMk hV hf hg hfc hf₀c hgc hg₀c
  have hsubc : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 - z.2) Set.univ :=
    contDiffOn_fst.sub contDiffOn_snd
  have hcomp := MapCInfConvergenceOnCompacts.comp hV isOpen_univ hp
    (mapCInfConvergence_const (U := (Set.univ : Set (ℝ × ℝ)))
      (fun z : ℝ × ℝ => z.1 - z.2))
    (fun n => (hfc n).prodMk (hgc n)) (hf₀c.prodMk hg₀c)
    (fun _ => hsubc) hsubc (Set.mapsTo_univ _ _) (fun _ => Set.mapsTo_univ _ _)
  exact hcomp

end DifferentialGeometry.Analysis

section Quotient

set_option autoImplicit false

noncomputable section

open Set
open scoped ContDiff

namespace DifferentialGeometry
namespace CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable {ι : Type*} [Fintype ι]

theorem mapCInfConvergenceOnCompacts_div_sum {U : Set E} (hU : IsOpen U)
    {f : Nat → ι → E → Real} {g : ι → E → Real}
    {δ : Real} (hδ : 0 < δ)
    (hconv : ∀ i, MapCInfConvergenceOnCompacts U (fun k => f k i) (g i))
    (hc : ∀ k i, ContDiffOn Real (∞ : WithTop ℕ∞) (f k i) U)
    (hcinf : ∀ i, ContDiffOn Real (∞ : WithTop ℕ∞) (g i) U)
    (hlow : ∀ k, ∀ z ∈ U, δ < ∑ j, f k j z)
    (hlowinf : ∀ z ∈ U, δ < ∑ j, g j z) (i : ι) :
    MapCInfConvergenceOnCompacts U
      (fun k z => f k i z / ∑ j, f k j z)
      (fun z => g i z / ∑ j, g j z) := by
  have hpi := mapCInfConvergence_pi hU hconv (fun i k => hc k i) hcinf
  set Lsum : (ι → Real) →L[Real] Real := ∑ j : ι, ContinuousLinearMap.proj j with hLsum
  have hpic : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (fun z (j : ι) => f k j z) U :=
    fun k => contDiffOn_pi.mpr fun j => hc k j
  have hpiinfc : ContDiffOn Real (∞ : WithTop ℕ∞) (fun z (j : ι) => g j z) U :=
    contDiffOn_pi.mpr fun j => hcinf j
  have hsum0 := mapCInfConvergence_clm hU Lsum hpi hpic hpiinfc
  have hLapp : ∀ v : ι → Real, Lsum v = ∑ j, v j := by
    intro v
    rw [hLsum, sum_apply]
    exact Finset.sum_congr rfl fun j _ => ContinuousLinearMap.proj_apply j v
  have hsum : MapCInfConvergenceOnCompacts U (fun k z => ∑ j, f k j z)
      (fun z => ∑ j, g j z) := by
    refine hsum0.congr hU (fun k z _ => ?_) (fun z _ => ?_)
    · exact (hLapp (fun j => f k j z)).symm
    · exact (hLapp (fun j => g j z)).symm
  have hsumc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞) (fun z => ∑ j, f k j z) U :=
    fun k => ContDiffOn.sum fun j _ => hc k j
  have hsuminfc : ContDiffOn Real (∞ : WithTop ℕ∞) (fun z => ∑ j, g j z) U :=
    ContDiffOn.sum fun j _ => hcinf j
  have hinv := mapCInfConvergence_inv hU hδ hsum hsumc hsuminfc hlow hlowinf
  have hinvc : ∀ k, ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => (∑ j, f k j z)⁻¹) U :=
    fun k => (hsumc k).inv (fun z hz => ne_of_gt (lt_trans hδ (hlow k z hz)))
  have hinvinfc : ContDiffOn Real (∞ : WithTop ℕ∞)
      (fun z => (∑ j, g j z)⁻¹) U :=
    hsuminfc.inv (fun z hz => ne_of_gt (lt_trans hδ (hlowinf z hz)))
  have hmul := mapCInfConvergence_mul hU (hconv i) hinv
    (fun k => hc k i) (hcinf i) hinvc hinvinfc
  refine hmul.congr hU (fun k z _ => ?_) (fun z _ => ?_) <;>
    simp only [div_eq_mul_inv]

end CheegerGromovCompactness
end DifferentialGeometry

end
end Quotient

section AddConst

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace DifferentialGeometry
namespace CheegerGromovCompactness

theorem MapCPConvergenceOn.add_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} {p : ℕ} {Φ : ℕ → E → F}
    {Φinf : E → F} (h : MapCPConvergenceOn K p Φ Φinf) (hΦ : ∀ j, ContDiff ℝ (p : ℕ∞) (Φ j))
    (hΦinf : ContDiff ℝ (p : ℕ∞) Φinf) {c : ℕ → F} (hc : Tendsto c atTop (𝓝 0)) :
    MapCPConvergenceOn K p (fun j y => Φ j y + c j) Φinf := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨k1, hk1⟩ := eventually_atTop.mp (hc.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))
  refine ⟨max k0 k1, fun k hk r hr x hx => ?_⟩
  have h0 := hk0 k (le_of_max_le_left hk) r hr x hx
  have hck : ‖c k‖ < ε / 2 := by simpa using hk1 k (le_of_max_le_right hk)
  have hfun : (fun y => Φ k y + c k - Φinf y) =
      (fun y => Φ k y - Φinf y) + fun _ => c k := by
    funext y
    simp only [Pi.add_apply]
    abel
  unfold mapDerivNorm at h0 ⊢
  rw [hfun]
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [norm_iteratedFDeriv_zero] at h0 ⊢
    calc ‖Φ k x - Φinf x + c k‖ ≤ ‖Φ k x - Φinf x‖ + ‖c k‖ := norm_add_le _ _
      _ ≤ ε := by linarith
  · have hdiff : ContDiffAt ℝ r (fun y => Φ k y - Φinf y) x :=
      (((hΦ k).sub hΦinf).of_le (by exact_mod_cast hr)).contDiffAt
    rw [iteratedFDeriv_add_apply hdiff contDiffAt_const, iteratedFDeriv_const_of_ne hr0.ne',
      Pi.zero_apply, add_zero]
    linarith

end CheegerGromovCompactness
end DifferentialGeometry
end
end AddConst
