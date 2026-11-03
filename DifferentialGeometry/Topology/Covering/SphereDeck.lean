module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Topology.Covering.Basic

@[expose] public section

open Function Topology

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

namespace DifferentialGeometry.Topology

theorem eq_refl_or_forall_eq_neg_of_isCoveringMap_sphere
    {M : Type*} [TopologicalSpace M] {pi : SphereTwo → M}
    (hpi : IsCoveringMap pi)
    (hfib : Function.Injective pi ∨
      ∀ x y : SphereTwo, pi x = pi y ↔ y = x ∨ y = -x)
    {d : SphereTwo ≃ₜ SphereTwo} (hd : pi ∘ d = pi) :
    d = Homeomorph.refl SphereTwo ∨ ∀ x : SphereTwo, d x = -x := by
  classical
  rcases hfib with hinjective | hantipodal
  · left
    apply Homeomorph.ext
    intro x
    exact hinjective (congrFun hd x)
  · have hdim : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      norm_num [finrank_euclideanSpace_fin]
    let _ : PreconnectedSpace SphereTwo := Subtype.preconnectedSpace
      (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank hdim)
        (0 : EuclideanSpace ℝ (Fin 3)) 1)
    let p : SphereTwo := Classical.choice
      (NormedSpace.sphere_nonempty_rclike ℝ
        (E := EuclideanSpace ℝ (Fin 3)) (r := (1 : ℝ)) zero_le_one)
    rcases (hantipodal p (d p)).mp (congrFun hd p).symm with hp | hp
    · left
      have heq : (d : SphereTwo → SphereTwo) = id :=
        hpi.eq_of_comp_eq d.continuous continuous_id
          (by simpa only [Function.comp_id] using hd) p hp
      apply Homeomorph.ext
      exact congrFun heq
    · right
      have hneg : pi ∘ (fun x : SphereTwo => -x) = pi := by
        funext x
        exact ((hantipodal x (-x)).mpr (Or.inr rfl)).symm
      have heq := hpi.eq_of_comp_eq d.continuous continuous_neg
        (hd.trans hneg.symm) p hp
      exact congrFun heq

end DifferentialGeometry.Topology
