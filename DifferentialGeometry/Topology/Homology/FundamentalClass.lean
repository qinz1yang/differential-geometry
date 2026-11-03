module

public import Mathlib.Algebra.Field.ZMod
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryHomology
import all DifferentialGeometry.Topology.PiecewiseLinear.OrderedChainCoordinates

@[expose] public section

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Homology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
theorem orderedNormalizedBoundary_modTwoTopChain
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {m : ℕ}
    (hK : Topology.PiecewiseLinear.IsCombinatorialManifold (m + 1) K) :
    let _ := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
    Topology.SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
      K.toPreAbstractSimplicialComplex m
      (fun _ : {s : Finset E // s ∈ K.faces ∧ s.card = m + 2} => (1 : ZMod 2)) = 0 := by
  dsimp
  let r := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
  let _ := r
  ext t
  change Topology.SimplicialComplex.orderedNormalizedBoundary (k := ZMod 2)
    K.toPreAbstractSimplicialComplex m (fun _ => 1) t = 0
  rw [Topology.PiecewiseLinear.orderedNormalizedBoundary_apply_eq_sum_faceCofaces r K m
    (fun _ : Finset E => (1 : ZMod 2)) t]
  have htwo := hK.card_faceCofaces_eq_two K t.2.1 t.2.2
  calc
    _ = ∑ _s ∈ Topology.PiecewiseLinear.faceCofaces K t.1 (m + 2), (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hsK, hscard, hts⟩ :=
        (Topology.PiecewiseLinear.mem_faceCofaces K).mp hs
      rcases Topology.PiecewiseLinear.simplexBoundaryCoefficient_eq_one_or_neg_one r hts
        (by omega) with h | h
      · simp [h]
      · simp [h]
    _ = 0 := by simpa [htwo] using ZMod.natCast_self 2

open Classical in
theorem modTwoTopChain_ne_zero
    [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] {m : ℕ}
    (hK : Topology.PiecewiseLinear.IsCombinatorialManifold (m + 1) K)
    (hne : K.space.Nonempty) :
    (fun _ : {s : Finset E // s ∈ K.faces ∧ s.card = m + 2} => (1 : ZMod 2)) ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, hs, -⟩ := K.mem_space_iff.mp hx
  obtain ⟨t, ht, -, htcard⟩ :=
    Topology.PiecewiseLinear.IsCombinatorialManifold.exists_face_superset_card_eq K hK hs
  intro hzero
  have hz := congrFun hzero ⟨t, ht, htcard⟩
  simp at hz

open Classical in
theorem bettiNumber_top_pos_mod_two
    [FiniteDimensional ℝ E] {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : Topology.PiecewiseLinear.IsCombinatorialManifold n K)
    (hconn : IsConnected K.space) :
    0 < bettiNumber (ZMod 2) (TopCat.of K.space) n := by
  cases n with
  | zero =>
      rw [Topology.PiecewiseLinear.bettiNumber_zero_of_isConnected (K := K) (ZMod 2) hconn]
      norm_num
  | succ m =>
      let r := linearOrderOfSTO (WellOrderingRel : E → E → Prop)
      let _ := r
      let X := Topology.SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
      let R := ModuleCat.of (ZMod 2) (ZMod 2)
      let C := X.normalizedChainComplex R
      let eTop := Topology.SimplicialComplex.orderedNormalizedChainEquiv (k := ZMod 2)
        K.toPreAbstractSimplicialComplex (m + 1)
      let ePrev := Topology.SimplicialComplex.orderedNormalizedChainEquiv (k := ZMod 2)
        K.toPreAbstractSimplicialComplex m
      let z := eTop.symm
        (fun _ : {s : Finset E // s ∈ K.faces ∧ s.card = m + 2} => (1 : ZMod 2))
      let _ : FiniteDimensional (ZMod 2) (C.X (m + 1)) :=
        DifferentialGeometry.SSet.finiteDimensional_normalizedChainComplex_X X R (m + 1)
      let _ : FiniteDimensional (ZMod 2) (C.sc' (m + 2) (m + 1) m).X₂ := by
        change FiniteDimensional (ZMod 2) (C.X (m + 1))
        infer_instance
      have hzcycle : C.d (m + 1) m z = 0 := by
        apply ePrev.injective
        simpa [Topology.SimplicialComplex.orderedNormalizedBoundary, X, C, ePrev, eTop, z]
          using orderedNormalizedBoundary_modTwoTopChain (m := m) K hK
      have hzne : z ≠ 0 := by
        intro hz
        have h : (fun _ : {s : Finset E // s ∈ K.faces ∧ s.card = m + 2} =>
            (1 : ZMod 2)) = 0 := by
          simpa [z] using congrArg eTop hz
        exact modTwoTopChain_ne_zero (m := m) K hK hconn.nonempty h
      let zker : LinearMap.ker (C.d (m + 1) m).hom := ⟨z, hzcycle⟩
      have hzneKer : zker ≠ 0 := by
        intro hz
        apply hzne
        exact congrArg Subtype.val hz
      have hkerPos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (C.d (m + 1) m).hom) :=
        (Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2)).mpr ⟨zker, hzneKer⟩
      let _ : X.HasDimensionLT (m + 2) :=
        Topology.SimplicialComplex.orderedSimplicialSet_hasDimensionLT
          K.toPreAbstractSimplicialComplex (m + 2) (fun s hs => hK.card_le K hs)
      let _ : Subsingleton (C.X (m + 2)) := ModuleCat.subsingleton_of_isZero
        (X.isZero_normalizedChainComplex_X_of_hasDimensionLT R (m + 2) (m + 2))
      have hd : (C.d (m + 2) (m + 1)).hom = 0 := by
        ext x
        rw [show x = 0 from Subsingleton.elim _ _, map_zero]
        rfl
      have hker := DifferentialGeometry.ShortComplex.finrank_ker_eq_homology_add_range
        (C.sc' (m + 2) (m + 1) m)
      have hhomPos : 0 < Module.finrank (ZMod 2) (C.homology (m + 1)) := by
        change Module.finrank (ZMod 2) (LinearMap.ker (C.d (m + 1) m).hom) =
          Module.finrank (ZMod 2) (C.sc' (m + 2) (m + 1) m).homology +
            Module.finrank (ZMod 2) (LinearMap.range (C.d (m + 2) (m + 1)).hom) at hker
        have hsc := (CategoryTheory.ShortComplex.homologyMapIso
          (C.isoSc' (m + 2) (m + 1) m (by simp) (by simp))).toLinearEquiv.finrank_eq
        change Module.finrank (ZMod 2) (C.homology (m + 1)) =
          Module.finrank (ZMod 2) (C.sc' (m + 2) (m + 1) m).homology at hsc
        rw [hd, LinearMap.range_zero, finrank_bot, add_zero, ← hsc] at hker
        omega
      have hnorm := (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) (m + 1)).toLinearEquiv.finrank_eq
      change Module.finrank (ZMod 2) ((X.chainComplex R).homology (m + 1)) =
        Module.finrank (ZMod 2) (C.homology (m + 1)) at hnorm
      have hreal := (DifferentialGeometry.SSet.realizationHomologyIso R X (m + 1)).toLinearEquiv.finrank_eq
      let F := (singularHomologyFunctor (ModuleCat (ZMod 2)) (m + 1)).obj R
      let e : _root_.SSet.toTop.obj X ≅ TopCat.of K.space :=
        TopCat.isoOfHomeo (by simpa [X] using
          Topology.SimplicialComplex.geometricRealizationHomeomorphism K)
      have hhomeo := (F.mapIso e).toLinearEquiv.finrank_eq
      change 0 < Module.finrank (ZMod 2)
        (((singularHomologyFunctor (ModuleCat (ZMod 2)) (m + 1)).obj R).obj
          (TopCat.of K.space))
      calc
        0 < Module.finrank (ZMod 2) (C.homology (m + 1)) := hhomPos
        _ = Module.finrank (ZMod 2) ((X.chainComplex R).homology (m + 1)) := hnorm.symm
        _ = Module.finrank (ZMod 2)
            (((singularHomologyFunctor (ModuleCat (ZMod 2)) (m + 1)).obj R).obj
              (_root_.SSet.toTop.obj X)) := hreal
        _ = Module.finrank (ZMod 2)
            (((singularHomologyFunctor (ModuleCat (ZMod 2)) (m + 1)).obj R).obj
              (TopCat.of K.space)) := by simpa [F, X] using hhomeo

end DifferentialGeometry.Homology
