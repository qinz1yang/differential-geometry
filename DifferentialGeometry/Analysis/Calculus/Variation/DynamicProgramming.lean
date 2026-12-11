module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Order.Bounds.Lattice
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

public section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem sInf_image2_add_eq_add_sInf {A B : Set ℝ}
    (hA : A.Nonempty) (hbA : BddBelow A) (hB : B.Nonempty) (hbB : BddBelow B) :
    sInf (Set.image2 (fun u v : ℝ => u + v) A B) = sInf A + sInf B := by
  classical
  exact csInf_image2_eq_csInf_csInf
    (u := fun p q : ℝ => p + q)
    (l₁ := fun q p : ℝ => p - q)
    (l₂ := fun p q : ℝ => q - p)
    (fun _ _ _ => sub_le_iff_le_add)
    (fun _ _ _ => sub_le_iff_le_add')
    hA hbA hB hbB

theorem sInf_iUnion_image2_add_eq_sInf_range {ι : Type*} [Nonempty ι]
    (A B : ι → Set ℝ)
    (hA : ∀ y, (A y).Nonempty) (hB : ∀ y, (B y).Nonempty)
    (hbA : ∀ y, BddBelow (A y)) (hbB : ∀ y, BddBelow (B y)) :
    sInf (⋃ y, Set.image2 (fun u v : ℝ => u + v) (A y) (B y))
      = sInf (Set.range fun y => sInf (A y) + sInf (B y)) := by
  classical
  let F : ι → Set ℝ := fun y => Set.image2 (fun u v : ℝ => u + v) (A y) (B y)
  let V : ι → ℝ := fun y => sInf (A y) + sInf (B y)
  have hFnon : ∀ y, (F y).Nonempty := fun y => (hA y).image2 (hB y)
  have hFbdd : ∀ y, BddBelow (F y) := by
    intro y
    rcases hbA y with ⟨a, ha⟩
    rcases hbB y with ⟨b, hb⟩
    exact ⟨a + b, by rintro w ⟨u, hu, v, hv, rfl⟩; exact add_le_add (ha hu) (hb hv)⟩
  have hV : V = fun y => sInf (F y) := by
    funext y
    exact (sInf_image2_add_eq_add_sInf (hA y) (hbA y) (hB y) (hbB y)).symm
  have hU_bdd : BddBelow (⋃ y, F y) ↔ BddBelow (Set.range fun y => sInf (F y)) := by
    constructor
    · rintro ⟨L, hL⟩
      refine ⟨L, ?_⟩
      rintro q ⟨y, rfl⟩
      exact le_csInf (hFnon y) (fun z hz => hL (Set.mem_iUnion_of_mem y hz))
    · rintro ⟨L, hL⟩
      refine ⟨L, ?_⟩
      intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨y, hy⟩
      exact (hL ⟨y, rfl⟩).trans (csInf_le (hFbdd y) hy)
  by_cases hUbdd : BddBelow (⋃ y, F y)
  · have hRangeBdd : BddBelow (Set.range fun y => sInf (F y)) := hU_bdd.mp hUbdd
    have hUnon : (⋃ y, F y).Nonempty := by
      obtain ⟨z, hz⟩ := hFnon (Classical.arbitrary ι)
      exact ⟨z, Set.mem_iUnion_of_mem (Classical.arbitrary ι) hz⟩
    have hRangeNon : (Set.range fun y => sInf (F y)).Nonempty :=
      ⟨sInf (F (Classical.arbitrary ι)), ⟨Classical.arbitrary ι, rfl⟩⟩
    have hOuter : sInf (⋃ y, F y) = sInf (Set.range fun y => sInf (F y)) := by
      apply le_antisymm
      · apply le_csInf hRangeNon
        rintro q ⟨y, rfl⟩
        exact le_csInf (hFnon y) (fun z hz => csInf_le hUbdd (Set.mem_iUnion_of_mem y hz))
      · apply le_csInf hUnon
        intro z hz
        rcases Set.mem_iUnion.mp hz with ⟨y, hy⟩
        exact (csInf_le hRangeBdd ⟨y, rfl⟩).trans (csInf_le (hFbdd y) hy)
    calc
      sInf (⋃ y, Set.image2 (fun u v : ℝ => u + v) (A y) (B y))
          = sInf (Set.range fun y => sInf (F y)) := hOuter
      _ = sInf (Set.range fun y => sInf (A y) + sInf (B y)) := by
        rw [← hV]
  · have : ¬ BddBelow (Set.range fun y => sInf (F y)) :=
      fun h => hUbdd (hU_bdd.mpr h)
    have hRangeEq : Set.range (fun y => sInf (F y)) = Set.range V :=
      (congrArg Set.range hV).symm
    calc
      sInf (⋃ y, F y) = sInf (∅ : Set ℝ) := csInf_of_not_bddBelow hUbdd
      _ = sInf (Set.range V) := by
        have hnot : ¬ BddBelow (Set.range V) := by rwa [← hRangeEq]
        exact (csInf_of_not_bddBelow hnot).symm

theorem sInf_image2_add_eq_add_sInf_withTop (A B : Set ℝ)
    (hbA : BddBelow A) (hbB : BddBelow B) :
    sInf ((fun r : ℝ => (r : WithTop ℝ)) ''
        Set.image2 (fun u v : ℝ => u + v) A B) =
      sInf ((fun r : ℝ => (r : WithTop ℝ)) '' A) +
        sInf ((fun r : ℝ => (r : WithTop ℝ)) '' B) := by
  classical
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · have hAB : (Set.image2 (fun u v : ℝ => u + v) A B).Nonempty := hA.image2 hB
      have hbAB : BddBelow (Set.image2 (fun u v : ℝ => u + v) A B) := by
        rcases hbA with ⟨a, ha⟩
        rcases hbB with ⟨b, hb⟩
        exact ⟨a + b, by rintro w ⟨u, hu, v, hv, rfl⟩; exact add_le_add (ha hu) (hb hv)⟩
      calc
        sInf ((fun r : ℝ => (r : WithTop ℝ)) ''
            Set.image2 (fun u v : ℝ => u + v) A B) =
            ((sInf (Set.image2 (fun u v : ℝ => u + v) A B) : ℝ) : WithTop ℝ) :=
          (WithTop.coe_sInf' hAB hbAB).symm
        _ = ((sInf A + sInf B : ℝ) : WithTop ℝ) := by
          rw [sInf_image2_add_eq_add_sInf hA hbA hB hbB]
        _ = ((sInf A : ℝ) : WithTop ℝ) + ((sInf B : ℝ) : WithTop ℝ) := by
          simp only [WithTop.coe_add]
        _ = sInf ((fun r : ℝ => (r : WithTop ℝ)) '' A) +
              sInf ((fun r : ℝ => (r : WithTop ℝ)) '' B) := by
          rw [WithTop.coe_sInf' hA hbA, WithTop.coe_sInf' hB hbB]
    · have hBe : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hB
      rw [hBe, Set.image_empty, WithTop.sInf_empty,
        Set.image2_empty_right, Set.image_empty, WithTop.sInf_empty,
        WithTop.add_top]
  · have hAe : A = ∅ := Set.not_nonempty_iff_eq_empty.mp hA
    rw [hAe, Set.image_empty, WithTop.sInf_empty,
      Set.image2_empty_left, Set.image_empty, WithTop.sInf_empty,
      WithTop.top_add]

theorem sInf_iUnion_image2_add_eq_sInf_range_withTop {ι : Type*}
    (A B : ι → Set ℝ)
    (hbA : ∀ y, BddBelow (A y)) (hbB : ∀ y, BddBelow (B y))
    (hUbdd : BddBelow (⋃ y, (fun r : ℝ => (r : WithTop ℝ)) ''
      Set.image2 (fun u v : ℝ => u + v) (A y) (B y))) :
    sInf (⋃ y, (fun r : ℝ => (r : WithTop ℝ)) ''
        Set.image2 (fun u v : ℝ => u + v) (A y) (B y))
      = sInf (Set.range fun y =>
        sInf ((fun r : ℝ => (r : WithTop ℝ)) '' A y) +
          sInf ((fun r : ℝ => (r : WithTop ℝ)) '' B y)) := by
  classical
  let F : ι → Set (WithTop ℝ) := fun y =>
    (fun r : ℝ => (r : WithTop ℝ)) '' Set.image2 (fun u v : ℝ => u + v) (A y) (B y)
  let V : ι → WithTop ℝ := fun y =>
    sInf ((fun r : ℝ => (r : WithTop ℝ)) '' A y) +
      sInf ((fun r : ℝ => (r : WithTop ℝ)) '' B y)
  have hFbdd : ∀ y, BddBelow (F y) := fun y =>
    hUbdd.mono (by intro q hq; exact Set.mem_iUnion_of_mem y hq)
  have hFglb : ∀ y, IsGLB (F y) (sInf (F y)) := fun y =>
    WithTop.isGLB_sInf' (hFbdd y)
  have hRangeBdd : BddBelow (Set.range fun y => sInf (F y)) := by
    rcases hUbdd with ⟨p, hp⟩
    refine ⟨p, ?_⟩
    rintro q ⟨y, rfl⟩
    apply (hFglb y).2
    intro w hw
    exact hp (Set.mem_iUnion_of_mem y hw)
  have hOuter : sInf (⋃ y, F y) = sInf (Set.range fun y => sInf (F y)) :=
    (WithTop.isGLB_sInf' hUbdd).unique
      ((isGLB_iUnion_iff_of_isGLB hFglb _).mp (WithTop.isGLB_sInf' hRangeBdd))
  have hadd (y : ι) : sInf (F y) = V y :=
    sInf_image2_add_eq_add_sInf_withTop (A y) (B y) (hbA y) (hbB y)
  have hfun : (fun y => sInf (F y)) = V := funext hadd
  have hRange : Set.range (fun y => sInf (F y)) = Set.range V :=
    congrArg Set.range hfun
  calc
    sInf (⋃ y, (fun r : ℝ => (r : WithTop ℝ)) ''
        Set.image2 (fun u v : ℝ => u + v) (A y) (B y))
        = sInf (Set.range fun y => sInf (F y)) := hOuter
    _ = sInf (Set.range fun y =>
        sInf ((fun r : ℝ => (r : WithTop ℝ)) '' A y) +
          sInf ((fun r : ℝ => (r : WithTop ℝ)) '' B y)) := by
      rw [← hRange]

end DifferentialGeometry.Analysis
