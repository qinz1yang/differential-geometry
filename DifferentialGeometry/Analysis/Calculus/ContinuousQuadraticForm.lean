module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

noncomputable section

open Set

namespace DifferentialGeometry
namespace Analysis
namespace Calculus

variable {X V : Type*}
  [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Finite ι]

theorem continuousOn_quadratic_form_of_coefficients
    (b : Module.Basis ι ℝ V) (B : X → V →L[ℝ] V →L[ℝ] ℝ) {S : Set X}
    (h : ∀ i j, ContinuousOn (fun x => B x (b i) (b j)) S) :
    ContinuousOn (fun p : X × V => B p.1 p.2 p.2) (S ×ˢ univ) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have key : ∀ (x : X) (c d : ι → ℝ),
      B x (∑ i, c i • b i) (∑ j, d j • b j) =
        ∑ i, ∑ j, c i * d j * B x (b i) (b j) := by
    intro x c d
    have h1 : B x (∑ i, c i • b i) = ∑ i, c i • B x (b i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have h2 : ∀ i, B x (b i) (∑ j, d j • b j) = ∑ j, d j • B x (b i) (b j) := fun i => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
    rw [h1, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, h2 i, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_eq_mul]
  have hexp : ∀ (x : X) (v : V),
      B x v v = ∑ i, ∑ j, (b.coord i v) * (b.coord j v) * B x (b i) (b j) := by
    intro x v
    have hv : (∑ i, b.coord i v • b i) = v := b.sum_repr v
    calc B x v v
        = B x (∑ i, b.coord i v • b i) (∑ j, b.coord j v • b j) := by rw [hv]
      _ = ∑ i, ∑ j, (b.coord i v) * (b.coord j v) * B x (b i) (b j) := key x _ _
  have hcoord : ∀ i, Continuous (fun v : V => b.coord i v) := fun i =>
    (b.coord i).continuous_of_finiteDimensional
  have hsum : ContinuousOn
      (fun p : X × V => ∑ i, ∑ j,
        (b.coord i p.2) * (b.coord j p.2) * B p.1 (b i) (b j)) (S ×ˢ univ) := by
    refine continuousOn_finsetSum _ ?_
    intro i _
    refine continuousOn_finsetSum _ ?_
    intro j _
    have h1 : ContinuousOn (fun p : X × V => b.coord i p.2) (S ×ˢ univ) :=
      (hcoord i).comp_continuousOn continuous_snd.continuousOn
    have h2 : ContinuousOn (fun p : X × V => b.coord j p.2) (S ×ˢ univ) :=
      (hcoord j).comp_continuousOn continuous_snd.continuousOn
    have h3 : ContinuousOn (fun p : X × V => B p.1 (b i) (b j)) (S ×ˢ univ) :=
      (h i j).comp continuousOn_fst (fun p hp => hp.1)
    exact (h1.mul h2).mul h3
  exact hsum.congr fun p _ => hexp p.1 p.2

theorem continuous_quadratic_form_of_coefficients
    (b : Module.Basis ι ℝ V) (B : X → V →L[ℝ] V →L[ℝ] ℝ)
    (h : ∀ i j, Continuous (fun x => B x (b i) (b j))) :
    Continuous (fun p : X × V => B p.1 p.2 p.2) := by
  have h' := continuousOn_quadratic_form_of_coefficients b B (S := univ)
    (fun i j => (h i j).continuousOn)
  simpa using h'

end Calculus
end Analysis
end DifferentialGeometry
