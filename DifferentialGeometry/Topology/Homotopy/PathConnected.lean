module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Path

@[expose] public section

open Set Topology Metric

namespace DifferentialGeometry.Topology

theorem pathConnectedSpace_of_nullhomotopic_sphere_zero
    {M : Type*} [TopologicalSpace M] [Nonempty M]
    (h : ∀ f : C(sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, M), f.Nullhomotopic) :
    PathConnectedSpace M := by
  classical
  refine ⟨inferInstance, fun x y => ?_⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin 1)) 1
  have hnonzero (z : S) : z.1 0 ≠ 0 := by
    intro hz
    have hzero : z.1 = 0 := by
      ext i
      fin_cases i
      exact hz
    have hnorm := mem_sphere_zero_iff_norm.mp z.2
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  let A : Set S := {z | 0 < z.1 0}
  have hAopen : IsOpen A := isOpen_lt continuous_const (by fun_prop)
  have hAclosed : IsClosed A := by
    rw [← isOpen_compl_iff]
    have heq : Aᶜ = {z : S | z.1 0 < 0} := by
      ext z
      change (¬ 0 < z.1 0) ↔ z.1 0 < 0
      exact ⟨fun hz => lt_of_le_of_ne (le_of_not_gt hz) (hnonzero z),
        fun hz => not_lt_of_ge hz.le⟩
    rw [heq]
    exact isOpen_lt (by fun_prop) continuous_const
  have hA : IsClopen A := ⟨hAclosed, hAopen⟩
  let f : C(S, M) := ⟨fun z => if z ∈ A then x else y,
    continuous_const.if (fun z hz => by
      change z ∈ frontier A at hz
      rw [hA.frontier_eq] at hz
      exact hz.elim) continuous_const⟩
  let a : S := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp [S]⟩
  let b : S := ⟨-EuclideanSpace.single 0 (1 : ℝ), by simp [S]⟩
  have ha : f a = x := by simp [f, A, a]
  have hb : f b = y := by simp [f, A, b]
  obtain ⟨c, ⟨H⟩⟩ := h f
  have hxa : Joined (f a) c := ⟨H.evalAt a⟩
  have hyb : Joined (f b) c := ⟨H.evalAt b⟩
  simpa only [ha, hb] using hxa.trans hyb.symm

end DifferentialGeometry.Topology
