module

public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Tactic
public import DifferentialGeometry.Topology.SimplicialComplex.Incidence

@[expose] public section

namespace DifferentialGeometry.Topology.Homology

variable {E : Type*}

def incidenceIndex (r : LinearOrder E) (s : Finset E) (v : E) : ℕ :=
  let _ := r
  (s.filter fun w => w < v).card

def incidenceSign (r : LinearOrder E) (s : Finset E) (v : E) : ℤ :=
  (-1 : ℤ) ^ incidenceIndex r s v

theorem incidenceIndex_erase_of_lt (r : LinearOrder E) {s : Finset E} {v w : E}
    (hv : v ∈ s) (hvw : v < w) :
    incidenceIndex r (s.erase v) w + 1 = incidenceIndex r s w := by
  let _ := r
  classical
  simp only [incidenceIndex, Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hv, hvw⟩)

theorem incidenceIndex_erase_of_not_lt (r : LinearOrder E) {s : Finset E} {v w : E}
    (hvw : ¬ v < w) : incidenceIndex r (s.erase v) w = incidenceIndex r s w := by
  let _ := r
  classical
  simp [incidenceIndex, Finset.filter_erase, hvw]

theorem incidenceSign_pair (r : LinearOrder E) {s : Finset E} {v w : E}
    (hv : v ∈ s) (hw : w ∈ s) (hvw : v ≠ w) :
    incidenceSign r s v * incidenceSign r (s.erase v) w =
      -(incidenceSign r s w * incidenceSign r (s.erase w) v) := by
  let _ := r
  rcases lt_or_gt_of_ne hvw with h | h
  · have hiw := incidenceIndex_erase_of_lt r hv h
    have hiv := incidenceIndex_erase_of_not_lt r (s := s) (v := w) (w := v) (not_lt_of_ge h.le)
    simp only [incidenceSign, ← pow_add]
    rw [hiv]
    have hp : incidenceIndex r s w = incidenceIndex r (s.erase v) w + 1 := hiw.symm
    rw [hp]
    have he : incidenceIndex r (s.erase v) w + 1 + incidenceIndex r s v =
        (incidenceIndex r s v + incidenceIndex r (s.erase v) w) + 1 := by omega
    rw [he, pow_succ]
    ring
  · have hiv := incidenceIndex_erase_of_lt r hw h
    have hiw := incidenceIndex_erase_of_not_lt r (s := s) (v := v) (w := w) (not_lt_of_ge h.le)
    simp only [incidenceSign, ← pow_add]
    rw [hiw]
    have hp : incidenceIndex r s v = incidenceIndex r (s.erase w) v + 1 := hiv.symm
    rw [hp]
    have he : incidenceIndex r (s.erase w) v + 1 + incidenceIndex r s w =
        (incidenceIndex r s w + incidenceIndex r (s.erase w) v) + 1 := by omega
    rw [he, pow_succ]
    ring

def doubleFaceTerm (r : LinearOrder E) (s u : Finset E) (p : E × E) : ℤ :=
  if (s.erase p.1).erase p.2 = u then
    incidenceSign r s p.1 * incidenceSign r (s.erase p.1) p.2
  else 0

theorem doubleFaceTerm_swap (r : LinearOrder E) {s u : Finset E} {p : E × E}
    (hp : p ∈ s.offDiag) : doubleFaceTerm r s u p + doubleFaceTerm r s u (p.2, p.1) = 0 := by
  obtain ⟨hp₁, hp₂, hne⟩ := Finset.mem_offDiag.mp hp
  rw [doubleFaceTerm, doubleFaceTerm]
  have herase : (s.erase p.2).erase p.1 = (s.erase p.1).erase p.2 :=
    Finset.erase_right_comm
  by_cases h : (s.erase p.1).erase p.2 = u
  · have h' : (s.erase p.2).erase p.1 = u := herase.trans h
    rw [ite_eq_left h, ite_eq_left h', incidenceSign_pair r hp₁ hp₂ hne]
    ring
  · have h' : (s.erase p.2).erase p.1 ≠ u := fun he => h (herase.symm.trans he)
    rw [ite_eq_right h, ite_eq_right h', zero_add]

theorem sum_doubleFaceTerm_eq_zero (r : LinearOrder E) (s u : Finset E) :
    ∑ p ∈ s.offDiag, doubleFaceTerm r s u p = 0 := by
  classical
  exact Finset.sum_involution
    (fun p _ => (p.2, p.1))
    (fun p hp => doubleFaceTerm_swap r hp)
    (fun p hp _ => by
      intro heq
      exact (Finset.mem_offDiag.mp hp).2.2 (congrArg Prod.fst heq).symm)
    (fun p hp => by
      exact Finset.mem_offDiag.mpr
        ⟨(Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).1,
          (Finset.mem_offDiag.mp hp).2.2.symm⟩)
    (fun _ _ => rfl)

def simplexBoundaryCoefficient (r : LinearOrder E) (s t : Finset E) : ℤ :=
  ∑ v ∈ s, if s.erase v = t then incidenceSign r s v else 0

theorem simplexBoundaryCoefficient_erase (r : LinearOrder E) {s : Finset E} {v : E}
    (hv : v ∈ s) : simplexBoundaryCoefficient r s (s.erase v) = incidenceSign r s v := by
  classical
  rw [simplexBoundaryCoefficient, Finset.sum_eq_single v]
  · rw [ite_eq_left rfl]
  · intro w hw hwv
    rw [ite_eq_right]
    exact fun he => hwv ((Finset.erase_inj s hw).mp he)
  · exact fun h => False.elim (h hv)

open Classical in
theorem simplexBoundaryCoefficient_insert (r : LinearOrder E) {t : Finset E} {v : E}
    (hv : v ∉ t) :
    simplexBoundaryCoefficient r (insert v t) t = incidenceSign r (insert v t) v := by
  have hmem : v ∈ insert v t := Finset.mem_insert_self v t
  have herase : @Finset.erase E r.toDecidableEq (insert v t) v = t := by
    ext w
    simp [hv]
  calc
    simplexBoundaryCoefficient r (insert v t) t =
        simplexBoundaryCoefficient r (insert v t)
          (@Finset.erase E r.toDecidableEq (insert v t) v) := by rw [herase]
    _ = incidenceSign r (insert v t) v := simplexBoundaryCoefficient_erase r hmem

open Classical in
theorem simplexBoundaryCoefficient_pair_cancel
    (r : LinearOrder E) {a m p b : Finset E}
    (ham : a ⊆ m) (hamcard : a.card + 1 = m.card)
    (hmb : m ⊆ b) (hmbcard : m.card + 1 = b.card)
    (hap : a ⊆ p) (hapcard : a.card + 1 = p.card)
    (hpb : p ⊆ b) (hmp : m ≠ p) :
    simplexBoundaryCoefficient r b m * simplexBoundaryCoefficient r m a +
      simplexBoundaryCoefficient r b p * simplexBoundaryCoefficient r p a = 0 := by
  obtain ⟨x, hxa, hma⟩ := Finset.exists_eq_insert_iff.mpr ⟨ham, hamcard⟩
  obtain ⟨y, hym, hbm⟩ := Finset.exists_eq_insert_iff.mpr ⟨hmb, hmbcard⟩
  obtain ⟨z, hza, hpz⟩ := Finset.exists_eq_insert_iff.mpr ⟨hap, hapcard⟩
  have hxy : x ≠ y := by
    intro hxy
    apply hym
    rw [← hxy, ← hma]
    exact Finset.mem_insert_self x a
  have hzy : z = y := by
    have hzb : z ∈ b := hpb (hpz ▸ Finset.mem_insert_self z a)
    rw [← hbm, ← hma, Finset.mem_insert, Finset.mem_insert] at hzb
    rcases hzb with hzy | hzx | hza'
    · exact hzy
    · exact False.elim (hmp (by rw [← hma, ← hpz, hzx]))
    · exact False.elim (hza hza')
  have hpa : p = insert y a := by rw [← hpz, hzy]
  have hxb : x ∈ b := by
    rw [← hbm, ← hma]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self x a)
  have hyb : y ∈ b := hbm ▸ Finset.mem_insert_self y m
  have hby : @Finset.erase E r.toDecidableEq b y = m := by
    rw [← hbm]
    have hdec : r.toDecidableEq = Classical.decEq E := Subsingleton.elim _ _
    rw [hdec]
    ext w
    simp [hym]
  have hbx : @Finset.erase E r.toDecidableEq b x = p := by
    have hbp : b = insert x p := by
      rw [← hbm, ← hma, hpa, Finset.insert_comm y x]
    rw [hbp]
    have hxp : x ∉ p := by
      rw [hpa]
      simp [hxy, hxa]
    have hdec : r.toDecidableEq = Classical.decEq E := Subsingleton.elim _ _
    rw [hdec]
    ext w
    simp [hxp]
  have hbmCoefficient : simplexBoundaryCoefficient r b m = incidenceSign r b y := by
    rw [← hby]
    exact simplexBoundaryCoefficient_erase r hyb
  have hbpCoefficient : simplexBoundaryCoefficient r b p = incidenceSign r b x := by
    rw [← hbx]
    exact simplexBoundaryCoefficient_erase r hxb
  have hmaCoefficient : simplexBoundaryCoefficient r m a = incidenceSign r m x := by
    have hxm : x ∈ m := hma ▸ Finset.mem_insert_self x a
    have hmx : @Finset.erase E r.toDecidableEq m x = a := by
      rw [← hma]
      have hdec : r.toDecidableEq = Classical.decEq E := Subsingleton.elim _ _
      rw [hdec]
      ext w
      simp [hxa]
    rw [← hmx]
    exact simplexBoundaryCoefficient_erase r hxm
  have hpaCoefficient : simplexBoundaryCoefficient r p a = incidenceSign r p y := by
    have hyp : y ∈ p := hpa ▸ Finset.mem_insert_self y a
    have hpy : @Finset.erase E r.toDecidableEq p y = a := by
      rw [hpa]
      have hdec : r.toDecidableEq = Classical.decEq E := Subsingleton.elim _ _
      rw [hdec]
      ext w
      simp [hzy ▸ hza]
    rw [← hpy]
    exact simplexBoundaryCoefficient_erase r hyp
  have hsign := incidenceSign_pair r hyb hxb hxy.symm
  rw [hby, hbx] at hsign
  rw [hbmCoefficient, hmaCoefficient, hbpCoefficient, hpaCoefficient, hsign]
  ring


private theorem sum_simplexBoundaryCoefficient_mul_comp_eq_zero
    {V : Type*} (r : LinearOrder V) (K : PreAbstractSimplicialComplex V) [Finite K.faces]
    {n : ℕ} {s u : Finset V} (hs : s ∈ K.faces) (hscard : s.card = n + 2) :
    ∑ t ∈ SimplicialComplex.facesOfCard K (n + 1),
        simplexBoundaryCoefficient r s t * simplexBoundaryCoefficient r t u = 0 := by
  classical
  simp_rw [simplexBoundaryCoefficient, Finset.sum_mul]
  rw [Finset.sum_comm]
  have herase (v : V) (hv : v ∈ s) :
      s.erase v ∈ SimplicialComplex.facesOfCard K (n + 1) := by
    rw [SimplicialComplex.mem_facesOfCard]
    refine ⟨?_, ?_⟩
    · exact (K.isRelLowerSet_faces hs).2 (Finset.erase_subset v s)
        (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega))
    · rw [Finset.card_erase_of_mem hv, hscard]
      omega
  calc
    _ = ∑ v ∈ s, incidenceSign r s v * simplexBoundaryCoefficient r (s.erase v) u := by
      apply Finset.sum_congr rfl
      intro v hv
      simp [herase v hv, simplexBoundaryCoefficient]
    _ = ∑ v ∈ s, ∑ w ∈ s.erase v, doubleFaceTerm r s u (v, w) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw [simplexBoundaryCoefficient, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      simp only [mul_ite, mul_zero, doubleFaceTerm]
    _ = ∑ p ∈ s.offDiag, doubleFaceTerm r s u p := by
      symm
      apply Finset.sum_finset_product
      intro p
      simp only [Finset.mem_offDiag, Finset.mem_erase]
      tauto
    _ = 0 := sum_doubleFaceTerm_eq_zero r s u

end DifferentialGeometry.Topology.Homology

namespace DifferentialGeometry.Topology.Homology

noncomputable def orderedBoundary {A V : Type*} [AddCommGroup A] [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) [Finite K.faces] (n : ℕ)
    (c : Finset V → A) (t : Finset V) : A :=
  ∑ s ∈ DifferentialGeometry.Topology.SimplicialComplex.facesOfCard K (n + 1),
    (DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
      (E := V) (inferInstance : LinearOrder V) s t) • c s

theorem orderedBoundary_boundary {A V : Type*} [AddCommGroup A] [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) [Finite K.faces] (n : ℕ)
    (c : Finset V → A) :
    orderedBoundary K n (orderedBoundary K (n + 1) c) = 0 := by
  classical
  funext u
  rw [orderedBoundary]
  simp_rw [orderedBoundary, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨hsK, hscard⟩ := (DifferentialGeometry.Topology.SimplicialComplex.mem_facesOfCard K).mp hs
  calc
    (∑ t ∈ DifferentialGeometry.Topology.SimplicialComplex.facesOfCard K (n + 1),
        (DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
          (E := V) (inferInstance : LinearOrder V) t u) •
          ((DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
            (E := V) (inferInstance : LinearOrder V) s t) • c s)) =
        ∑ t ∈ DifferentialGeometry.Topology.SimplicialComplex.facesOfCard K (n + 1),
          ((DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
            (E := V) (inferInstance : LinearOrder V) t u) *
            (DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
              (E := V) (inferInstance : LinearOrder V) s t)) • c s := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [smul_smul]
    _ = (∑ t ∈ DifferentialGeometry.Topology.SimplicialComplex.facesOfCard K (n + 1),
          (DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
            (E := V) (inferInstance : LinearOrder V) t u) *
            (DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
              (E := V) (inferInstance : LinearOrder V) s t)) • c s := by
      rw [Finset.sum_smul]
    _ = 0 := by
      have hzero :
          (∑ t ∈ DifferentialGeometry.Topology.SimplicialComplex.facesOfCard K (n + 1),
            DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
              (E := V) (inferInstance : LinearOrder V) s t *
              DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
                (E := V) (inferInstance : LinearOrder V) t u) = 0 :=
        DifferentialGeometry.Topology.Homology.sum_simplexBoundaryCoefficient_mul_comp_eq_zero
          (inferInstance : LinearOrder V) K hsK hscard (u := u)
      rw [show
        (∑ t ∈ DifferentialGeometry.Topology.SimplicialComplex.facesOfCard K (n + 1),
          DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
            (E := V) (inferInstance : LinearOrder V) t u *
            DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
              (E := V) (inferInstance : LinearOrder V) s t) =
        (∑ t ∈ DifferentialGeometry.Topology.SimplicialComplex.facesOfCard K (n + 1),
          DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
            (E := V) (inferInstance : LinearOrder V) s t *
            DifferentialGeometry.Topology.Homology.simplexBoundaryCoefficient
              (E := V) (inferInstance : LinearOrder V) t u) by
        apply Finset.sum_congr rfl
        intro t ht
        ring]
      rw [hzero, zero_smul]

end DifferentialGeometry.Topology.Homology
