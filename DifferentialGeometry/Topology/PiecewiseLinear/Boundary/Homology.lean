module

public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldConnectivity
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import DifferentialGeometry.Topology.Homology.SimplicialChain
public import DifferentialGeometry.Topology.SimplicialComplex.OrderedSimplicialSet
public import DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialHomologyTopology
public import DifferentialGeometry.Topology.Homology.BettiNumber
public import DifferentialGeometry.Topology.PiecewiseLinear.Orientation
import all Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular
import all Mathlib.Algebra.Category.ModuleCat.Colimits
import all Mathlib.Algebra.Category.ModuleCat.Products
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import all DifferentialGeometry.Topology.Homology.SimplicialChain
import all DifferentialGeometry.Topology.SimplicialComplex.OrderedSimplicialSet
import all DifferentialGeometry.Topology.PiecewiseLinear.PLSimplicialHomologyTopology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

private def faceSubtypeEquivFacesOfCardAux {ι : Type u}
    (K : PreAbstractSimplicialComplex ι) [Finite K.faces] (m : ℕ) :
    {s : Finset ι // s ∈ K ∧ s.card = m} ≃
      {s : Finset ι // s ∈ SimplicialComplex.facesOfCard K m} where
  toFun s := ⟨s.1, (SimplicialComplex.mem_facesOfCard K).mpr s.2⟩
  invFun s := ⟨s.1, (SimplicialComplex.mem_facesOfCard K).mp s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem boundary_apply_eq_sum_faceCofaces_aux
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field k]
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (n : ℕ) (c : Finset E → k)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = n + 1}) :
    let _ := r
    PiecewiseLinear.orderedNormalizedBoundary (k := k) K.toPreAbstractSimplicialComplex n
        (fun s => c s.1) t =
      ∑ s ∈ faceCofaces K t.1 (n + 2),
        c s * (Homology.simplexBoundaryCoefficient r s t.1 : k) := by
  dsimp
  let _ := r
  classical
  let _ : Finite {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} :=
    Finite.of_injective
      (fun s => (⟨s.1, s.2.1⟩ : K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun x : K.faces => x.1) h))
  let _ : Fintype {s : Finset E // s ∈ K.faces ∧ s.card = n + 2} := Fintype.ofFinite _
  rw [PiecewiseLinear.orderedNormalizedBoundary_apply, finsum_eq_sum_of_fintype]
  let e := faceSubtypeEquivFacesOfCardAux K.toPreAbstractSimplicialComplex (n + 2)
  calc
    (∑ s : {s : Finset E // s ∈ K.faces ∧ s.card = n + 2},
        c s.1 * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k)) =
      ∑ s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)},
        c s.1 * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) := by
      exact e.sum_comp
        (fun s : {s : Finset E // s ∈ SimplicialComplex.facesOfCard
          K.toPreAbstractSimplicialComplex (n + 2)} =>
          c s.1 * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k))
    _ = ∑ s ∈ SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2),
        c s * (Homology.simplexBoundaryCoefficient r s t.1 : k) := by
      exact Finset.sum_coe_sort
        (SimplicialComplex.facesOfCard K.toPreAbstractSimplicialComplex (n + 2))
        (fun s : Finset E => c s * (Homology.simplexBoundaryCoefficient r s t.1 : k))
    _ = ∑ s ∈ faceCofaces K t.1 (n + 2),
        c s * (Homology.simplexBoundaryCoefficient r s t.1 : k) := by
      symm
      apply Finset.sum_subset
      · intro s hs
        exact (SimplicialComplex.mem_facesOfCard K.toPreAbstractSimplicialComplex).mpr
          ⟨((mem_faceCofaces K).mp hs).1, ((mem_faceCofaces K).mp hs).2.1⟩
      · intro s hs hst
        suffices Homology.simplexBoundaryCoefficient r s t.1 = 0 by rw [this, Int.cast_zero, mul_zero]
        rw [Homology.simplexBoundaryCoefficient]
        apply Finset.sum_eq_zero
        intro v hv
        rw [ite_eq_right]
        intro herase
        apply hst
        apply (mem_faceCofaces K).mpr
        refine ⟨((SimplicialComplex.mem_facesOfCard
          K.toPreAbstractSimplicialComplex).mp hs).1,
          ((SimplicialComplex.mem_facesOfCard
            K.toPreAbstractSimplicialComplex).mp hs).2, ?_⟩
        rw [← herase]
        exact Finset.erase_subset v s

private theorem boundary_apply_eq_singleton_aux
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field k]
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = 3})
    (s : {s : Finset E // s ∈ K.faces ∧ s.card = 4})
    (hcofaces : faceCofaces K t.1 4 = {s.1}) :
    let _ := r
    PiecewiseLinear.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 c t =
      c s * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) := by
  dsimp
  let _ := r
  classical
  let c' : Finset E → k := fun u => if hu : u ∈ K.faces ∧ u.card = 4 then c ⟨u, hu⟩ else 0
  have hc' : (fun u : {u : Finset E // u ∈ K.faces ∧ u.card = 4} => c' u.1) = c := by
    funext u
    simp [c', u.2.1, u.2.2]
  conv_lhs => rw [← hc']
  have hsum := boundary_apply_eq_sum_faceCofaces_aux r K 2 c' t
  dsimp only at hsum
  have hcs : c' s.1 = c s := by
    simp [c', s.2.1, s.2.2]
  change (PiecewiseLinear.orderedNormalizedBoundary (k := k)
      K.toPreAbstractSimplicialComplex 2 (fun s : {s : Finset E // s ∈ K.faces ∧ s.card = 4} =>
        c' s.1) t) =
    c s * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k)
  calc
    PiecewiseLinear.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 (fun s : {s : Finset E // s ∈ K.faces ∧ s.card = 4} =>
          c' s.1) t =
        ∑ x ∈ faceCofaces K t.1 4,
          c' x * (Homology.simplexBoundaryCoefficient r x t.1 : k) := hsum
    _ = c' s.1 * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) := by
      rw [hcofaces, Finset.sum_singleton]
    _ = c s * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) := by
      exact congrArg (fun z : k => z * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k)) hcs

private theorem boundary_apply_eq_pair_aux
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field k]
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k)
    (t : {t : Finset E // t ∈ K.faces ∧ t.card = 3})
    (s u : {s : Finset E // s ∈ K.faces ∧ s.card = 4})
    (hsu : s.1 ≠ u.1)
    (hcofaces : faceCofaces K t.1 4 = {s.1, u.1}) :
    let _ := r
    PiecewiseLinear.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 c t =
      c s * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) +
        c u * (Homology.simplexBoundaryCoefficient r u.1 t.1 : k) := by
  dsimp
  let _ := r
  classical
  let c' : Finset E → k := fun v => if hv : v ∈ K.faces ∧ v.card = 4 then c ⟨v, hv⟩ else 0
  have hc' : (fun v : {v : Finset E // v ∈ K.faces ∧ v.card = 4} => c' v.1) = c := by
    funext v
    simp [c', v.2.1, v.2.2]
  conv_lhs => rw [← hc']
  have hsum := boundary_apply_eq_sum_faceCofaces_aux r K 2 c' t
  dsimp only at hsum
  have hcs : c' s.1 = c s := by
    simp [c', s.2.1, s.2.2]
  have hcu : c' u.1 = c u := by
    simp [c', u.2.1, u.2.2]
  change (PiecewiseLinear.orderedNormalizedBoundary (k := k)
      K.toPreAbstractSimplicialComplex 2 (fun s : {s : Finset E // s ∈ K.faces ∧ s.card = 4} =>
        c' s.1) t) =
    c s * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) +
      c u * (Homology.simplexBoundaryCoefficient r u.1 t.1 : k)
  calc
    PiecewiseLinear.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 (fun s : {s : Finset E // s ∈ K.faces ∧ s.card = 4} =>
          c' s.1) t =
        ∑ x ∈ faceCofaces K t.1 4,
          c' x * (Homology.simplexBoundaryCoefficient r x t.1 : k) := hsum
    _ = c' s.1 * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) +
          c' u.1 * (Homology.simplexBoundaryCoefficient r u.1 t.1 : k) := by
      rw [hcofaces, Finset.sum_pair hsu]
    _ = c s * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) +
          c u * (Homology.simplexBoundaryCoefficient r u.1 t.1 : k) := by
      exact congrArg₂ (fun x y : k => x * (Homology.simplexBoundaryCoefficient r s.1 t.1 : k) +
        y * (Homology.simplexBoundaryCoefficient r u.1 t.1 : k)) hcs hcu

private theorem coefficient_ne_zero
    {E k : Type} [Field k]
    (r : LinearOrder E) {s t : Finset E} (hts : t ⊆ s) (hcard : t.card + 1 = s.card) :
    (Homology.simplexBoundaryCoefficient r s t : k) ≠ 0 := by
  rcases simplexBoundaryCoefficient_eq_one_or_neg_one r hts hcard with h | h
  · rw [h]
    norm_num
  · rw [h]
    norm_num

private theorem topCoeff_eq_zero_of_adj
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Field k]
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (c : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k)
    (hzero : let _ := r
      PiecewiseLinear.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 c = 0)
    {a b : {s : Finset E // s ∈ K.faces ∧ s.card = 4}}
    (hadj : (dualGraph 3 K).Adj a b) (ha : c a = 0) :
    c b = 0 := by
  let _ := r
  classical
  obtain ⟨hne, f, hf, hfcard, hfa, hfb⟩ := hadj
  let f3 : {t : Finset E // t ∈ K.faces ∧ t.card = 3} := ⟨f, hf, hfcard⟩
  have haf : a.1 ∈ faceCofaces K f 4 :=
    (mem_faceCofaces K).mpr ⟨a.2.1, a.2.2, hfa⟩
  have hbf : b.1 ∈ faceCofaces K f 4 :=
    (mem_faceCofaces K).mpr ⟨b.2.1, b.2.2, hfb⟩
  have hab : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
  have hsub : ({a.1, b.1} : Finset (Finset E)) ⊆ faceCofaces K f 4 := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨haf, hbf⟩
  have htwo : (faceCofaces K f 4).card = 2 := by
    have hle := hK.card_faceCofaces_eq_one_or_two K hf hfcard
    have hge := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at hge
    rcases hle with h | h
    · rw [h] at hge
      omega
    · exact h
  have hpair : faceCofaces K f 4 = {a.1, b.1} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [htwo, Finset.card_pair hab]
  have h0 := congrFun hzero f3
  rw [boundary_apply_eq_pair_aux r K c f3 a b hab hpair] at h0
  have hb : c b * (Homology.simplexBoundaryCoefficient r b.1 f : k) = 0 := by
    simpa [ha] using h0
  exact (mul_eq_zero.mp hb).resolve_right
    (coefficient_ne_zero r hfb (by omega))

private theorem topCoeff_eq_zero_of_reachable
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Field k]
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (c : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k)
    (hzero : let _ := r
      PiecewiseLinear.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 c = 0)
    {a b : {s : Finset E // s ∈ K.faces ∧ s.card = 4}}
    (hreach : (dualGraph 3 K).Reachable a b) (ha : c a = 0) :
    c b = 0 := by
  let _ := r
  revert ha
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => intro ha; exact ha
  | cons h _ ih => intro ha; exact ih (topCoeff_eq_zero_of_adj r K hK c hzero h ha)

open Classical in
private theorem exists_boundary_face_coface
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hB : ((boundaryComplex 3 K).space).Nonempty) :
    ∃ t : Finset E, ∃ _htK : t ∈ K.faces, ∃ _htcard : t.card = 3,
      ∃ s : Finset E, ∃ _hsK : s ∈ K.faces, ∃ _hscard : s.card = 4,
        faceCofaces K t 4 = {s} := by
  classical
  let _ : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hBman : IsCombinatorialManifold 2 (boundaryComplex 3 K) := by
    simpa using isCombinatorialManifold_boundaryComplex K hK
  obtain ⟨p, hp⟩ := hB
  obtain ⟨u, huB, -⟩ := (boundaryComplex 3 K).mem_space_iff.mp hp
  obtain ⟨t, htB, -, htcard⟩ :=
    hBman.exists_face_superset_card_eq (boundaryComplex 3 K) huB
  have htK : t ∈ K.faces := boundaryComplex_faces_subset 3 K htB
  have htcard3 : t.card = 3 := by simpa using htcard
  have hone : (faceCofaces K t 4).card = 1 := by
    simpa using (hK.mem_boundaryComplex_iff_card_cofaces_eq_one K htK htcard3).mp htB
  obtain ⟨s, hcofaces⟩ := Finset.card_eq_one.mp hone
  have hsco : s ∈ faceCofaces K t 4 := by
    rw [hcofaces]
    exact Finset.mem_singleton_self _
  obtain ⟨hsK, hscard, -⟩ := (mem_faceCofaces K).mp hsco
  exact ⟨t, htK, htcard3, s, hsK, hscard, hcofaces⟩

open Classical in
private theorem topChain_eq_zero_of_boundary_eq_zero
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Field k]
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : _root_.IsConnected K.space)
    (t : Finset E) (htK : t ∈ K.faces) (htcard : t.card = 3)
    (s₀ : Finset E) (hs₀K : s₀ ∈ K.faces) (hs₀card : s₀.card = 4)
    (hcofaces : faceCofaces K t 4 = {s₀})
    (c : {s : Finset E // s ∈ K.faces ∧ s.card = 4} → k)
    (hzero : let _ := r
      PiecewiseLinear.orderedNormalizedBoundary (k := k)
        K.toPreAbstractSimplicialComplex 2 c = 0) :
    c = 0 := by
  classical
  have hs₀co : s₀ ∈ faceCofaces K t 4 := by
    rw [hcofaces]
    exact Finset.mem_singleton_self _
  obtain ⟨-, -, hts₀⟩ := (mem_faceCofaces K).mp hs₀co
  let s : {s : Finset E // s ∈ K.faces ∧ s.card = 4} := ⟨s₀, hs₀K, hs₀card⟩
  let t3 : {t : Finset E // t ∈ K.faces ∧ t.card = 3} := ⟨t, htK, htcard⟩
  let _ := r
  have hval : c s * (Homology.simplexBoundaryCoefficient r s.1 t : k) = 0 := by
    have h0 := congrFun hzero t3
    rw [boundary_apply_eq_singleton_aux r K c t3 s hcofaces] at h0
    simpa using h0
  have hc₀ : c s = 0 :=
    (mul_eq_zero.mp hval).resolve_right (coefficient_ne_zero r hts₀ (by omega))
  funext q
  exact topCoeff_eq_zero_of_reachable r K hK c hzero
    (hK.dualGraph_preconnected hconn.isPreconnected s q) hc₀

open Classical in
private theorem orderedNormalizedBoundary_two_injective
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Field k]
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : _root_.IsConnected K.space)
    (t : Finset E) (htK : t ∈ K.faces) (htcard : t.card = 3)
    (s₀ : Finset E) (hs₀K : s₀ ∈ K.faces) (hs₀card : s₀.card = 4)
    (hcofaces : faceCofaces K t 4 = {s₀}) :
    let _ := r
    Function.Injective (PiecewiseLinear.orderedNormalizedBoundary (k := k)
      K.toPreAbstractSimplicialComplex 2) := by
  dsimp
  let _ := r
  intro c d hcd
  have hsub : c - d = 0 := by
    apply topChain_eq_zero_of_boundary_eq_zero r K hK hconn t htK htcard
      s₀ hs₀K hs₀card hcofaces (c - d)
    dsimp only
    rw [map_sub, hcd, sub_self]
  exact sub_eq_zero.mp hsub

open Classical in
private theorem normalizedChainDifferential_three_two_injective
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Field k]
    (r : LinearOrder E) (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : _root_.IsConnected K.space)
    (t : Finset E) (htK : t ∈ K.faces) (htcard : t.card = 3)
    (s₀ : Finset E) (hs₀K : s₀ ∈ K.faces) (hs₀card : s₀.card = 4)
    (hcofaces : faceCofaces K t 4 = {s₀}) :
    let _ := r
    Function.Injective
      (((SimplicialComplex.orderedSimplicialSet
          K.toPreAbstractSimplicialComplex).normalizedChainComplex
        (ModuleCat.of k k)).d 3 2).hom := by
  dsimp
  have hcoord := orderedNormalizedBoundary_two_injective (k := k) r K hK hconn
    t htK htcard s₀ hs₀K hs₀card hcofaces
  let _ := r
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let C := X.normalizedChainComplex (ModuleCat.of k k)
  let e₂ := PiecewiseLinear.orderedNormalizedChainEquiv (k := k)
    K.toPreAbstractSimplicialComplex 2
  let e₃ := PiecewiseLinear.orderedNormalizedChainEquiv (k := k)
    K.toPreAbstractSimplicialComplex 3
  intro x y hxy
  apply e₃.injective
  apply hcoord
  have heq := congrArg e₂ hxy
  simpa [PiecewiseLinear.orderedNormalizedBoundary, X, C, e₂, e₃] using heq

private theorem finrank_ker_eq_homology_add_range_aux
    {k : Type} [Field k] (S : CategoryTheory.ShortComplex (ModuleCat k))
    [FiniteDimensional k S.X₂] :
    Module.finrank k (LinearMap.ker S.g.hom) =
      Module.finrank k S.homology + Module.finrank k (LinearMap.range S.f.hom) := by
  have h := DifferentialGeometry.Topology.Homology.Algebra.finrank_eq_homology_add_range S
  have hr := S.g.hom.finrank_range_add_finrank_ker
  omega

open Classical in
theorem bettiNumber_three_eq_zero
    {E k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Field k] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : _root_.IsConnected K.space)
    (hB : ((boundaryComplex 3 K).space).Nonempty) :
    Homology.bettiNumber k (TopCat.of K.space) 3 = 0 := by
  classical
  obtain ⟨t, htK, htcard, s₀, hs₀K, hs₀card, hcofaces⟩ :=
    exists_boundary_face_coface K hK hB
  let r : LinearOrder E := linearOrderOfSTO WellOrderingRel
  let _ := r
  have hinj₀ := normalizedChainDifferential_three_two_injective (k := k) r K hK hconn
    t htK htcard s₀ hs₀K hs₀card hcofaces
  let X := SimplicialComplex.orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let R := ModuleCat.of k k
  let C := X.normalizedChainComplex R
  let _ : FiniteDimensional k (C.X 3) :=
    DifferentialGeometry.Topology.SimplicialSet.SSet.finiteDimensional_normalizedChainComplex_X X R 3
  let _ : FiniteDimensional k (C.sc' 4 3 2).X₂ := by
    change FiniteDimensional k (C.X 3)
    infer_instance
  have hinj : Function.Injective (C.d 3 2).hom := hinj₀
  have hker : Module.finrank k (LinearMap.ker (C.d 3 2).hom) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
  have hrank := finrank_ker_eq_homology_add_range_aux (C.sc' 4 3 2)
  change Module.finrank k (LinearMap.ker (C.d 3 2).hom) =
    Module.finrank k (C.sc' 4 3 2).homology +
      Module.finrank k (LinearMap.range (C.d 4 3).hom) at hrank
  have hsc := (CategoryTheory.ShortComplex.homologyMapIso
    (C.isoSc' 4 3 2 (by simp) (by simp))).toLinearEquiv.finrank_eq
  change Module.finrank k (C.homology 3) =
    Module.finrank k (C.sc' 4 3 2).homology at hsc
  have hCzero : Module.finrank k (C.homology 3) = 0 := by
    rw [hker, ← hsc] at hrank
    omega
  have hnorm := (isoOfQuasiIsoAt (X.toNormalizedChainComplex R) 3).toLinearEquiv.finrank_eq
  change Module.finrank k ((X.chainComplex R).homology 3) =
    Module.finrank k (C.homology 3) at hnorm
  have hreal := (DifferentialGeometry.Topology.SimplicialSet.SSet.realizationHomologyIso R X 3).toLinearEquiv.finrank_eq
  let F := (singularHomologyFunctor (ModuleCat k) 3).obj R
  let e : _root_.SSet.toTop.obj X ≅ TopCat.of K.space :=
    TopCat.isoOfHomeo (by simpa [X] using
      SimplicialComplex.geometricRealizationHomeomorphism K)
  have hhomeo := (F.mapIso e).toLinearEquiv.finrank_eq
  change Module.finrank k (((singularHomologyFunctor (ModuleCat k) 3).obj R).obj
    (TopCat.of K.space)) = 0
  calc
    Module.finrank k (((singularHomologyFunctor (ModuleCat k) 3).obj R).obj
        (TopCat.of K.space)) =
        Module.finrank k (((singularHomologyFunctor (ModuleCat k) 3).obj R).obj
          (_root_.SSet.toTop.obj X)) := by simpa [F, X] using hhomeo.symm
    _ = Module.finrank k ((X.chainComplex R).homology 3) := hreal.symm
    _ = Module.finrank k (C.homology 3) := hnorm
    _ = 0 := hCzero

end DifferentialGeometry.Topology.PiecewiseLinear
