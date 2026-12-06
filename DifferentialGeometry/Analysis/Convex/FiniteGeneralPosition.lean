module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.Topology.Baire.CompleteMetrizable
public import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

@[expose] public section

namespace DifferentialGeometry.Topology.Engulfing

open Set Metric _root_.Topology

variable {n : ℕ} {ι : Type*}

theorem dense_compl_affineSubspace (s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hs : s ≠ ⊤) : Dense (s : Set (EuclideanSpace ℝ (Fin n)))ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  apply hs
  apply top_unique
  rw [← isOpen_interior.affineSpan_eq_top ⟨x, hx⟩]
  exact affineSpan_le.mpr interior_subset

theorem exists_near_avoiding_affineSpans (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y, ‖y - x‖ < ε ∧ ∀ t : Finset ι, t ⊆ s → t.card ≤ n →
      y ∉ affineSpan ℝ (v '' (t : Set ι)) := by
  classical
  classical
  let T := s.powerset.filter (fun t => t.card ≤ n)
  let F (t : T) : Set (EuclideanSpace ℝ (Fin n)) :=
    (affineSpan ℝ (v '' (t.1 : Set ι)) : Set (EuclideanSpace ℝ (Fin n)))ᶜ
  have hopen (t : T) : IsOpen (F t) :=
    (AffineSubspace.isClosed_of_finiteDimensional _).isOpen_compl
  have hdense (t : T) : Dense (F t) := by
    apply dense_compl_affineSubspace
    apply affineSpan_image_ne_top_of_encard_le_finrank ℝ
    have ht : t.1.card ≤ n := (Finset.mem_filter.mp t.2).2
    simpa using (show (t.1.card : ℕ∞) ≤ n by exact_mod_cast ht)
  obtain ⟨y, hball, hy⟩ := (dense_iInter_of_isOpen hopen hdense).inter_open_nonempty
    (ball x ε) isOpen_ball ⟨x, mem_ball_self hε⟩
  refine ⟨y, (mem_ball_iff_norm.mp hball), ?_⟩
  intro t hts htn
  exact mem_iInter.mp hy ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hts, htn⟩⟩

theorem affineIndependent_finset_insert [DecidableEq ι] {s : Finset ι} {a : ι}
    (ha : a ∉ s) {v : ι → EuclideanSpace ℝ (Fin n)}
    (hv : AffineIndependent ℝ (fun i : s => v i)) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∉ affineSpan ℝ (v '' (s : Set ι))) :
    AffineIndependent ℝ (fun i : (insert a s : Finset ι) => Function.update v a p i) := by
  have heq : Set.EqOn v (Function.update v a p) (s : Set ι) := by
    intro i hi
    exact (Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _).symm
  have hu : AffineIndepOn ℝ (Function.update v a p) (s : Set ι) :=
    (show AffineIndepOn ℝ v (s : Set ι) from hv).congr heq
  have himage : Function.update v a p '' (s : Set ι) = v '' (s : Set ι) :=
    Set.image_congr heq.symm
  have hnot : Function.update v a p a ∉
      affineSpan ℝ (Function.update v a p '' (s : Set ι)) := by
    rw [Function.update_self, himage]
    exact hp
  change AffineIndepOn ℝ (Function.update v a p) (↑(insert a s) : Set ι)
  rw [Finset.coe_insert]
  exact hu.insert hnot

def inGeneralPositionOn (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : Finset ι, t ⊆ s → t.card ≤ n + 1 → AffineIndependent ℝ (fun i : t => v i)

theorem exists_generalPositionOn (s : Finset ι)
    (v : ι → EuclideanSpace ℝ (Fin n)) (ε : ι → ℝ) (hε : ∀ i ∈ s, 0 < ε i) :
    ∃ w : ι → EuclideanSpace ℝ (Fin n),
      (∀ i ∈ s, ‖w i - v i‖ < ε i) ∧ (∀ i ∉ s, w i = v i) ∧
      inGeneralPositionOn s w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨v, by simp, by simp, ?_⟩
      intro t ht _
      have : t = ∅ := Finset.subset_empty.mp ht
      subst t
      exact affineIndependent_of_subsingleton ℝ _
  | @insert a s ha ih =>
      obtain ⟨w, hw, hfix, hgp⟩ := ih (fun i hi => hε i (Finset.mem_insert_of_mem hi))
      obtain ⟨p, hpnear, hpavoid⟩ := exists_near_avoiding_affineSpans s w (v a)
        (hε a (Finset.mem_insert_self a s))
      refine ⟨Function.update w a p, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simpa using hpnear
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
          exact hw i hi
      · intro i hi
        have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
        rw [Function.update_of_ne hia]
        exact hfix i (fun his => hi (Finset.mem_insert_of_mem his))
      · intro t ht hcard
        by_cases hat : a ∈ t
        · have hts : t.erase a ⊆ s := by
            intro i hi
            have hi' := Finset.mem_erase.mp hi
            exact (Finset.mem_insert.mp (ht hi'.2)).resolve_left hi'.1
          have htcard : (t.erase a).card ≤ n := by
            rw [Finset.card_erase_of_mem hat]
            have := Finset.card_pos.mpr ⟨a, hat⟩
            omega
          have hgp' := affineIndependent_finset_insert (Finset.notMem_erase a t)
            (hgp (t.erase a) hts (by omega)) (hpavoid (t.erase a) hts htcard)
          exact (congrArg (fun S : Finset ι => AffineIndependent ℝ
            (fun i : S => Function.update w a p i)) (Finset.insert_erase hat)).mp hgp'
        · have hts : t ⊆ s := by
            intro i hi
            exact (Finset.mem_insert.mp (ht hi)).resolve_left (fun h => hat (h ▸ hi))
          have heq : (fun i : t => Function.update w a p i) = (fun i : t => w i) := by
            funext i
            have hia : (i : ι) ≠ a := fun h => hat (h ▸ i.2)
            exact Function.update_of_ne hia _ _
          rw [heq]
          exact hgp t hts hcard

theorem exists_generalPosition {N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin N → EuclideanSpace ℝ (Fin n), (∀ i, ‖w i - v i‖ < ε) ∧
      ∀ s : Finset (Fin N), s.card ≤ n + 1 → AffineIndependent ℝ (fun i : s => w i) := by
  obtain ⟨w, hw, -, hgp⟩ := exists_generalPositionOn Finset.univ v (fun _ => ε)
    (fun _ _ => hε)
  exact ⟨w, fun i => hw i (Finset.mem_univ i), fun s hs => hgp s (Finset.subset_univ s) hs⟩

end DifferentialGeometry.Topology.Engulfing


namespace DifferentialGeometry.Analysis.Convex.FiniteGeneralPosition

open Set Metric _root_.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*}

open Classical in
theorem exists_generalPositionOn_relative [FiniteDimensional ℝ F]
    (V B : Finset ι) (hVB : Disjoint V B) (φ₀ : ι → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → F, EqOn φ φ₀ (V : Set ι)ᶜ ∧ EqOn φ φ₀ (B : Set ι) ∧
      (∀ v, dist (φ v) (φ₀ v) < ε) ∧
      ∀ s : Finset ι, s ⊆ V ∪ B → s.card ≤ Module.finrank ℝ F + 1 →
        AffineIndependent ℝ (fun v : (s ∩ B : Finset ι) => φ₀ (v : ι)) →
          AffineIndependent ℝ (fun v : s => φ (v : ι)) := by
  induction V using Finset.induction_on with
  | empty =>
    refine ⟨φ₀, fun _ _ => rfl, fun _ _ => rfl, fun _ => by simpa only [dist_self] using hε, ?_⟩
    intro s hs _ hind
    have hsB : s ⊆ B := by simpa only [Finset.empty_union] using hs
    let e : s ↪ (s ∩ B : Finset ι) :=
      ⟨fun w => ⟨w, Finset.mem_inter.mpr ⟨w.property, hsB w.property⟩⟩,
        fun _ _ h => Subtype.ext (congrArg (fun z : (s ∩ B : Finset ι) => (z : ι)) h)⟩
    exact hind.comp_embedding e
  | @insert v V hv ih =>
    have hvB : v ∉ B := fun hvB => Finset.disjoint_left.mp hVB (Finset.mem_insert_self v V) hvB
    have hVB' : Disjoint V B := hVB.mono_left (Finset.subset_insert v V)
    obtain ⟨φ, hfix, hfixB, hclose, hgood⟩ := ih hVB'
    let I := {s : Finset ι // s ⊆ V ∪ B ∧ s.card ≤ Module.finrank ℝ F ∧
      AffineIndependent ℝ (fun w : (s ∩ B : Finset ι) => φ₀ (w : ι))}
    have : Finite I := (((V ∪ B).powerset.finite_toSet).subset (t := {s | s ⊆ V ∪ B ∧
      s.card ≤ Module.finrank ℝ F ∧
        AffineIndependent ℝ (fun w : (s ∩ B : Finset ι) => φ₀ (w : ι))})
      (fun s hs => Finset.mem_powerset.mpr hs.1)).to_subtype
    let A : I → AffineSubspace ℝ F := fun s => affineSpan ℝ (s.val.image φ : Set F)
    have hA : ∀ s, A s ≠ ⊤ := by
      intro s htop
      have hs := ((affineIndependent_image_iff s.val φ).mp
        (hgood s.val s.property.1 (Nat.le_succ_of_le s.property.2.1) s.property.2.2)).2
      have hrange : range ((↑) : ↥(s.val.image φ : Set F) → F) = (s.val.image φ : Set F) := by
        ext y
        simp
      have htop' : affineSpan ℝ (range ((↑) : ↥(s.val.image φ : Set F) → F)) = ⊤ := by
        rwa [hrange]
      have hc := hs.affineSpan_eq_top_iff_card_eq_finrank_add_one.mp htop'
      rw [Fintype.card_coe] at hc
      have hle := (Finset.card_image_le (s := s.val) (f := φ)).trans s.property.2.1
      omega
    obtain ⟨p, hp, hpA⟩ := exists_mem_ball_notMem_affineSubspaces A hA (x := φ₀ v) hε
    let ψ := Function.update φ v p
    have hsame : ∀ w ≠ v, ψ w = φ w := fun w hw => Function.update_of_ne hw p φ
    have hψv : ψ v = p := Function.update_self v p φ
    refine ⟨ψ, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have hwv : w ≠ v := fun heq => hw (heq ▸ Finset.mem_insert_self v V)
      exact (hsame w hwv).trans (hfix (fun hwV => hw (Finset.mem_insert_of_mem hwV)))
    · intro w hw
      exact (hsame w (ne_of_mem_of_not_mem hw hvB)).trans (hfixB hw)
    · intro w
      by_cases hwv : w = v
      · rw [hwv, hψv]
        exact hp
      · rw [hsame w hwv]
        exact hclose w
    · intro s hs hcard hfixed
      by_cases hvs : v ∈ s
      · have hsub : s.erase v ⊆ V ∪ B := by
          intro w hw
          rcases Finset.mem_union.mp (hs (Finset.mem_of_mem_erase hw)) with hwV | hwB
          · exact Finset.mem_union_left B ((Finset.mem_insert.mp hwV).resolve_left
              (Finset.ne_of_mem_erase hw))
          · exact Finset.mem_union_right V hwB
        have herase : (s.erase v).card ≤ Module.finrank ℝ F := by
          have h := Finset.card_erase_of_mem hvs
          omega
        have hfixed' : AffineIndependent ℝ (fun w : (s.erase v ∩ B : Finset ι) => φ₀ (w : ι)) := by
          let e : (s.erase v ∩ B : Finset ι) ↪ (s ∩ B : Finset ι) :=
            ⟨fun w => ⟨w, Finset.mem_inter.mpr
              ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp w.property).1, (Finset.mem_inter.mp
                w.property).2⟩⟩,
              fun _ _ h => Subtype.ext (congrArg (fun z : (s ∩ B : Finset ι) => (z : ι)) h)⟩
          exact hfixed.comp_embedding e
        have h := affineIndependent_update_insert (φ := φ) (Finset.notMem_erase v s)
          (hgood (s.erase v) hsub (Nat.le_succ_of_le herase) hfixed')
          (hpA ⟨s.erase v, hsub, herase, hfixed'⟩)
        rwa [Finset.insert_erase hvs] at h
      · have hsub : s ⊆ V ∪ B := by
          intro w hw
          rcases Finset.mem_union.mp (hs hw) with hwV | hwB
          · exact Finset.mem_union_left B ((Finset.mem_insert.mp hwV).resolve_left
              (ne_of_mem_of_not_mem hw hvs))
          · exact Finset.mem_union_right V hwB
        have heq : (fun w : s => ψ (w : ι)) = (fun w : s => φ (w : ι)) :=
          funext fun w => hsame w (ne_of_mem_of_not_mem w.property hvs)
        rw [heq]
        exact hgood s hsub hcard hfixed

open Classical in
private theorem exists_small_affineIndependent_subsets [FiniteDimensional ℝ F]
    (V : Finset ι) (φ₀ : ι → F) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → F, EqOn φ φ₀ (V : Set ι)ᶜ ∧ (∀ v, dist (φ v) (φ₀ v) < ε) ∧
      ∀ s : Finset ι, s ⊆ V → s.card ≤ Module.finrank ℝ F + 1 →
        AffineIndependent ℝ (fun v : s => φ (v : ι)) := by
  obtain ⟨φ, hfix, _, hclose, hgood⟩ :=
    exists_generalPositionOn_relative V ∅ (Finset.disjoint_empty_right V) φ₀ hε
  refine ⟨φ, hfix, hclose, ?_⟩
  intro s hs hcard
  apply hgood s (by simpa only [Finset.union_empty] using hs) hcard
  have : IsEmpty (s ∩ ∅ : Finset ι) :=
    ⟨fun v => Finset.notMem_empty (v : ι) (Finset.mem_inter.mp v.property).2⟩
  exact affineIndependent_of_subsingleton ℝ _

open Classical in
theorem exists_generalPositionOn_in_submodule [FiniteDimensional ℝ F]
    (V B : Finset ι) (hBV : B ⊆ V) (H : Submodule ℝ F) (φ₀ : ι → F)
    (hB : ∀ v ∈ B, φ₀ v ∈ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ι → F, EqOn φ φ₀ (V : Set ι)ᶜ ∧ (∀ v, dist (φ v) (φ₀ v) < ε) ∧
      (∀ v ∈ B, φ v ∈ H) ∧
      ∀ s : Finset ι, s ⊆ V → s.card ≤ Module.finrank ℝ F + 1 →
        (s ∩ B).card ≤ Module.finrank ℝ H + 1 →
          AffineIndependent ℝ (fun v : s => φ (v : ι)) := by
  let b₀ : ι → H := fun v => if hv : v ∈ B then ⟨φ₀ v, hB v hv⟩ else 0
  obtain ⟨b, _, hbclose, hbgood⟩ := exists_small_affineIndependent_subsets B b₀ (half_pos hε)
  let ψ₀ : ι → F := fun v => if v ∈ B then (b v : F) else φ₀ v
  have hψB : ∀ v ∈ B, ψ₀ v = (b v : F) := fun v hv => ite_eq_left hv
  have hψclose : ∀ v, dist (ψ₀ v) (φ₀ v) < ε / 2 := by
    intro v
    by_cases hv : v ∈ B
    · rw [hψB v hv]
      have heq : (b₀ v : F) = φ₀ v := by simp only [b₀, dite_eq_left hv]
      rw [← heq]
      exact hbclose v
    · change dist (if v ∈ B then (b v : F) else φ₀ v) (φ₀ v) < ε / 2
      simpa only [ite_eq_right hv, dist_self] using half_pos hε
  have hdisj : Disjoint (V \ B) B := Finset.disjoint_left.mpr
    (fun _ hv hBv => (Finset.mem_sdiff.mp hv).2 hBv)
  obtain ⟨φ, hfix, hfixB, hclose, hgood⟩ :=
    exists_generalPositionOn_relative (V \ B) B hdisj ψ₀ (half_pos hε)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hvB : v ∉ B := fun h => hv (hBV h)
    exact (hfix (fun h => hv (Finset.mem_sdiff.mp h).1)).trans (ite_eq_right hvB)
  · intro v
    calc dist (φ v) (φ₀ v) ≤ dist (φ v) (ψ₀ v) + dist (ψ₀ v) (φ₀ v) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hclose v) (hψclose v)
      _ = ε := add_halves ε
  · intro v hv
    rw [hfixB hv, hψB v hv]
    exact (b v).property
  · intro s hs hcard hBcard
    apply hgood s (by simpa only [Finset.sdiff_union_of_subset hBV] using hs) hcard
    have hind := (hbgood (s ∩ B) Finset.inter_subset_right hBcard).map'
      H.subtype.toAffineMap Subtype.val_injective
    have heq : (fun w : (s ∩ B : Finset ι) => ψ₀ (w : ι)) =
        H.subtype.toAffineMap ∘ (fun w : (s ∩ B : Finset ι) => b (w : ι)) := by
      funext w
      exact hψB w (Finset.mem_inter.mp w.property).2
    rw [heq]
    exact hind

end DifferentialGeometry.Analysis.Convex.FiniteGeneralPosition
