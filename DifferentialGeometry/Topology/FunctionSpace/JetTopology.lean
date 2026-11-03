module

public import Mathlib.Topology.Order
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace DifferentialGeometry

theorem continuous_of_continuous_iteratedDeriv
    {P X K : Type*} (F : ℕ → Type*) [TopologicalSpace P]
    [∀ m, NormedAddCommGroup (F m)] [∀ m, NormedSpace ℝ (F m)]
    [TopologicalSpace K] (hK : IsCompact (Set.univ : Set K))
    (jet : (m : ℕ) → X → K → F m) (T : TopologicalSpace X)
    (hT : T = TopologicalSpace.generateFrom {U | ∃ m f0 ε, 0 < ε ∧
      U = {f | ∃ ρ : ℝ, ρ < ε ∧ ∀ x, ‖jet m f x - jet m f0 x‖ ≤ ρ}})
    (c : P → X) (h : ∀ m, Continuous (fun p : P × K => jet m (c p.1) p.2)) :
    @Continuous P X inferInstance T c := by
  rw [hT, continuous_generateFrom_iff]
  rintro U ⟨m, f0, ε, hε, rfl⟩
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨ρ, hρ, hbound⟩ := hp
  have hbase : Continuous (fun q : P × K => jet m (c p) q.2) := by
    have h1 : Continuous (fun q : P × K => (p, q.2)) :=
      continuous_const.prodMk continuous_snd
    exact (h m).comp h1
  have hcont : Continuous (fun q : P × K => ‖jet m (c q.1) q.2 - jet m (c p) q.2‖) :=
    ((h m).sub hbase).norm
  have hloc : ∀ x : K, ∃ U ∈ 𝓝 p, ∃ W : Set K, IsOpen W ∧ x ∈ W ∧
      ∀ q ∈ U, ∀ y ∈ W, ‖jet m (c q) y - jet m (c p) y‖ < (ε - ρ) / 2 := by
    intro x
    have hx : ‖jet m (c p) x - jet m (c p) x‖ < (ε - ρ) / 2 := by
      simp only [sub_self, norm_zero]
      linarith
    have hmem : {q : P × K | ‖jet m (c q.1) q.2 - jet m (c p) q.2‖ < (ε - ρ) / 2} ∈
        𝓝 (p, x) := hcont.continuousAt (Iio_mem_nhds hx)
    obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp hmem
    obtain ⟨W', hW'sub, hW'open, hxW'⟩ := mem_nhds_iff.mp hW
    refine ⟨U, hU, W', hW'open, hxW', ?_⟩
    intro q hq y hy
    exact hUW (a := (q, y)) ⟨hq, hW'sub hy⟩
  choose U hU W hW hxW hUW using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover W hW
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hU₀ : (⋂ x ∈ (t : Set K), U x) ∈ 𝓝 p :=
    (Filter.biInter_mem t.finite_toSet).mpr fun x _ => hU x
  refine mem_of_superset hU₀ ?_
  intro q hq
  refine ⟨ρ + (ε - ρ) / 2, by linarith, fun y => ?_⟩
  have hy : y ∈ ⋃ x ∈ (t : Set K), W x := ht (mem_univ y)
  obtain ⟨x, hxt, hyW⟩ := Set.mem_iUnion₂.mp hy
  have hnear := hUW x q (Set.mem_iInter₂.mp hq x hxt) y hyW
  have hb := hbound y
  have htri : ‖jet m (c q) y - jet m f0 y‖ ≤
      ‖jet m (c q) y - jet m (c p) y‖ + ‖jet m (c p) y - jet m f0 y‖ := by
    have h := norm_sub_le (jet m (c q) y - jet m (c p) y)
      (jet m f0 y - jet m (c p) y)
    rw [norm_sub_rev (jet m f0 y) (jet m (c p) y)] at h
    have heq : (jet m (c q) y - jet m (c p) y) - (jet m f0 y - jet m (c p) y)
        = jet m (c q) y - jet m f0 y := by abel
    simpa only [heq] using h
  linarith

end DifferentialGeometry
