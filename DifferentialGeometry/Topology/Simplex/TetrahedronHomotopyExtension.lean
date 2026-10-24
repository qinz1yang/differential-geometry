import DifferentialGeometry.Topology.Simplex.HomotopyExtension
import DifferentialGeometry.Topology.Simplex.TetrahedronOneSkeleton
import DifferentialGeometry.Topology.Simplex.SkeletonHomotopyExtension

noncomputable section
open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex
variable {X : Type*} [TopologicalSpace X]

private theorem tetrahedronOneSkeleton_eq_skeleton :
    tetrahedronOneSkeleton = skeleton (Fin 4) 1 := by
  ext p
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    let s : Finset (Fin 4) := (Finset.univ.erase i).erase j
    have hs : s.card = 2 := by
      simp [s, hij.symm]
    refine ⟨s, by omega, ?_⟩
    intro k hk
    by_cases hki : k = i
    · subst k
      exact hi
    · have hks : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
      have hkj : k = j := by
        by_contra hne
        exact hk (Finset.mem_erase.mpr ⟨hne, hks⟩)
      subst k
      exact hj
  · rintro ⟨s, hs, hp⟩
    have hcompl : 2 ≤ sᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hcompl
    have htpos : 0 < t.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp htpos
    have hti : 0 < (t.erase i).card := by
      rw [Finset.card_erase_of_mem hi]
      omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hti
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    refine ⟨i, j, hji.symm, hp i ?_, hp j ?_⟩
    · exact Finset.mem_compl.mp (hts hi)
    · exact Finset.mem_compl.mp (hts (Finset.mem_erase.mp hj).2)

theorem exists_continuous_homotopy_extension_tetrahedronOneSkeleton
    (f : C(coordinateSet ℝ (Fin 4), X))
    (H : C(unitInterval × tetrahedronOneSkeleton, X))
    (hH : ∀ p : tetrahedronOneSkeleton, H (0, p) = f p.val) :
    ∃ F : C(unitInterval × coordinateSet ℝ (Fin 4), X),
      (∀ p, F (0, p) = f p) ∧
      ∀ t (p : tetrahedronOneSkeleton), F (t, p.val) = H (t, p) := by
  let e : tetrahedronOneSkeleton ≃ₜ skeleton (Fin 4) 1 :=
    Homeomorph.setCongr tetrahedronOneSkeleton_eq_skeleton
  let H' : C(unitInterval × skeleton (Fin 4) 1, X) :=
    H.comp ⟨fun z => (z.1, e.symm z.2),
      continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)⟩
  have hH' : ∀ p : skeleton (Fin 4) 1, H' (0, p) = f p.val := by
    intro p
    exact hH (e.symm p)
  obtain ⟨F, hF0, hFb⟩ := exists_continuous_homotopy_extension_skeleton 1 f H' hH'
  refine ⟨F, hF0, ?_⟩
  intro t p
  have h := hFb t (e p)
  have hep : e.symm (e p) = p := e.symm_apply_apply p
  change F (t, (e p).val) = H (t, e.symm (e p)) at h
  rw [hep] at h
  exact h

end DifferentialGeometry.Simplex
