module

public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.CollisionEdgeSides
public import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexFlat
public import DifferentialGeometry.Topology.PiecewiseLinear.BallPairCutConfig
public import DifferentialGeometry.Topology.Manifold.OneManifold.UnitCircleCompactDomain

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter Metric Bundle Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology ContDiff NNReal Manifold unitInterval

namespace DifferentialGeometry.Geometry

theorem flatDisk_relRegularNbhd :
    ∃ (Nb : Set Euclidean3) (R : Euclidean3 → Euclidean3), IsRelRegularNbhd flatDisk Nb R ∧
      Nb ⊆ bipyramidRealization '' bipyramid.space :=
  relative_regular_nbhd_spine flatDisk_prepared

abbrev e3 : Euclidean3 := mk3 0 0 1

theorem planarProjection_verticalUnit_eq_zero : planarProjection e3 = 0 := by
  rw [planarProjection_mk3]
  exact Complex.ext rfl rfl

theorem pz_e3 : pzCLM e3 = 1 := pz_mk3 0 0 1

theorem decomp (q : Euclidean3) : flatCLM (planarProjection q) + pzCLM q • e3 = q := by
  rw [flat_eq_mk3, mk3_add_smul, pzCLM_apply]
  exact (mk3_coord q).symm

theorem add_e3 (q : Euclidean3) (c : ℝ) : planarProjection (q + c • e3) = planarProjection q := by
  rw [add, smul, planarProjection_verticalUnit_eq_zero, smul_zero, add_zero]

theorem pz_add_e3 (q : Euclidean3) (c : ℝ) : pzCLM (q + c • e3) = pzCLM q + c := by
  rw [map_add, map_smul, pz_e3, smul_eq_mul, mul_one]

def lensGauge (q : Euclidean3) : ℝ := ‖planarProjection q‖ + |pzCLM q|

theorem continuous_lensGauge : Continuous lensGauge := continuous_realizationGauge

theorem lensGauge_smul {t : ℝ} (ht : 0 ≤ t) (q : Euclidean3) :
    lensGauge (t • q) = t * lensGauge q := by
  simp only [lensGauge, smul, map_smul, smul_eq_mul, norm_smul, abs_mul,
    Real.norm_eq_abs, abs_of_nonneg ht]
  ring

theorem mem_realizationImage_iff_lensGauge_le_one {q : Euclidean3} : q ∈ realizationImage ↔ lensGauge q ≤ 1 := Iff.rfl

theorem frontier_W : frontier realizationImage = {q | lensGauge q = 1} :=
  Subset.antisymm (frontier_le_subset_eq continuous_lensGauge continuous_const) fun _ hq =>
    mem_frontier_sublevel continuous_lensGauge (fun _ q ht => lensGauge_smul ht q) hq

def lensProj (q : Euclidean3) : Euclidean3 := flatCLM (planarProjection q)

theorem continuous_lensProj : Continuous lensProj :=
  flatCLM.continuous.comp continuous_planarProjection

def lensHom (p : unitInterval × Euclidean3) : Euclidean3 :=
  p.2 + (-((p.1 : ℝ) * pzCLM p.2)) • e3

theorem continuous_lensHom : Continuous lensHom := by
  unfold lensHom
  fun_prop

theorem norm_planarProjection_lt_one_of_lensProj_mem_image_ball {q : Euclidean3} (hq : lensProj q ∈ flatCLM '' ball (0 : ℂ) 1) :
    ‖planarProjection q‖ < 1 := by
  obtain ⟨w, hw, hwq⟩ := hq
  rw [← flatCLM_injective hwq]
  rwa [mem_ball, dist_zero_right] at hw

theorem bsgn_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

theorem abs_bsgn_mul (b : Bool) (x : ℝ) : |boolSign b * x| = |x| := by
  cases b <;> simp [boolSign]

def lensSec (b : Bool) (y : Euclidean3) : Euclidean3 :=
  flatCLM (planarProjection y) + (boolSign b * (1 - ‖planarProjection y‖)) • e3

theorem continuous_lensSec (b : Bool) : Continuous (lensSec b) := by
  unfold lensSec
  have := continuous_planarProjection
  fun_prop

def lensSide (O : Set Euclidean3) (b : Bool) : Set Euclidean3 :=
  {q | q ∈ frontier realizationImage ∧ lensProj q ∈ O ∧ 0 < boolSign b * pzCLM q}

theorem lensSec_mem {O : Set Euclidean3} (hOD : O ⊆ flatCLM '' ball (0 : ℂ) 1) (b : Bool)
    {y : Euclidean3} (hy : y ∈ O) :
    lensSec b y ∈ lensSide O b ∧ lensProj (lensSec b y) = y := by
  obtain ⟨w, hw, rfl⟩ := hOD hy
  have hw1 : ‖w‖ < 1 := by rwa [mem_ball, dist_zero_right] at hw
  have hp : planarProjection (lensSec b (flatCLM w)) = w := by
    rw [lensSec, add_e3, flat, flat]
  have hz : pzCLM (lensSec b (flatCLM w)) = boolSign b * (1 - ‖w‖) := by
    rw [lensSec, pz_add_e3, pz_flat, flat, zero_add]
  have hR : lensProj (lensSec b (flatCLM w)) = flatCLM w := by
    rw [lensProj, hp]
  refine ⟨⟨?_, by rw [hR]; exact hy, ?_⟩, hR⟩
  · rw [frontier_W, mem_ofPred_eq, lensGauge, hp, hz, abs_bsgn_mul,
      abs_of_pos (by linarith)]
    ring
  · rw [hz, ← mul_assoc, bsgn_mul_self, one_mul]
    linarith

theorem eq_lensSec {O : Set Euclidean3} (hOD : O ⊆ flatCLM '' ball (0 : ℂ) 1) {b : Bool}
    {q : Euclidean3} (hq : q ∈ lensSide O b) : q = lensSec b (lensProj q) := by
  obtain ⟨hfr, hO, hpos⟩ := hq
  have hlt := norm_planarProjection_lt_one_of_lensProj_mem_image_ball (hOD hO)
  rw [frontier_W, mem_ofPred_eq, lensGauge] at hfr
  have habs : |pzCLM q| = boolSign b * pzCLM q := by
    rw [← abs_bsgn_mul b, abs_of_pos hpos]
  have hz : pzCLM q = boolSign b * (1 - ‖planarProjection q‖) := by
    have h1 : boolSign b * pzCLM q = 1 - ‖planarProjection q‖ := by linarith
    rw [← h1, ← mul_assoc, bsgn_mul_self, one_mul]
  rw [lensSec, lensProj, flat, ← hz, decomp]

theorem lens_isTwoSided {O : Set Euclidean3} (hO : IsPreconnected O)
    (hOD : O ⊆ flatCLM '' ball (0 : ℂ) 1) :
    IsTwoSidedFace realizationImage lensProj O (lensSide O) := by
  have himg : ∀ b, lensSide O b = lensSec b '' O := by
    intro b
    ext q
    constructor
    · intro hq
      exact ⟨_, hq.2.1, (eq_lensSec hOD hq).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact (lensSec_mem hOD b hy).1
  refine ⟨?_, ?_, fun b => ⟨?_, ?_, ?_, lensSec b, (continuous_lensSec b).continuousOn,
    fun y hy => lensSec_mem hOD b hy⟩⟩
  · rw [Set.disjoint_left]
    rintro q ⟨-, -, h1⟩ ⟨-, -, h2⟩
    simp only [boolSign, ite_true, one_mul, Bool.false_eq_true, ite_false] at h1 h2
    linarith
  · ext q
    constructor
    · rintro (⟨hfr, hO', -⟩ | ⟨hfr, hO', -⟩) <;> exact ⟨hfr, hO'⟩
    · rintro ⟨hfr, hO'⟩
      have hlt := norm_planarProjection_lt_one_of_lensProj_mem_image_ball (hOD hO')
      have hfr' := hfr
      rw [frontier_W, mem_ofPred_eq, lensGauge] at hfr'
      rcases lt_trichotomy (pzCLM q) 0 with hneg | hzero | hpos
      · right
        refine ⟨hfr, hO', ?_⟩
        simp only [boolSign, Bool.false_eq_true, ite_false]
        linarith
      · rw [hzero, abs_zero] at hfr'
        linarith
      · left
        refine ⟨hfr, hO', ?_⟩
        simp only [boolSign, ite_true, one_mul]
        exact hpos
  · rw [himg b]
    exact hO.image _ (continuous_lensSec b).continuousOn
  · intro q hq q' hq' hqq
    rw [eq_lensSec hOD hq, eq_lensSec hOD hq', hqq]
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq.2.1
    · intro hy
      exact ⟨_, (lensSec_mem hOD b hy).1, (lensSec_mem hOD b hy).2⟩

theorem closure_lensSide_inter {O O' : Set Euclidean3}
    (hO'D : O' ⊆ flatCLM '' ball (0 : ℂ) 1) (b : Bool) :
    closure (lensSide O b) ∩ lensProj ⁻¹' O' ⊆ lensSide O' b := by
  have hC : lensSide O b ⊆ {q | boolSign b * pzCLM q = 1 - ‖planarProjection q‖} := by
    rintro q ⟨hfr, -, hpos⟩
    rw [frontier_W, mem_ofPred_eq, lensGauge] at hfr
    rw [mem_ofPred_eq, ← abs_of_pos hpos, abs_bsgn_mul]
    linarith
  have hCc : IsClosed {q : Euclidean3 | boolSign b * pzCLM q = 1 - ‖planarProjection q‖} :=
    isClosed_eq (continuous_const.mul pzCLM.continuous)
      (continuous_const.sub continuous_planarProjection.norm)
  rintro q ⟨hq, hqO'⟩
  have hq' : boolSign b * pzCLM q = 1 - ‖planarProjection q‖ := closure_minimal hC hCc hq
  have hlt := norm_planarProjection_lt_one_of_lensProj_mem_image_ball (hO'D hqO')
  refine ⟨?_, hqO', by linarith⟩
  rw [frontier_W, mem_ofPred_eq, lensGauge, ← abs_bsgn_mul b, hq',
    abs_of_pos (by linarith)]
  ring

theorem closure_lensSide_inter_nonempty {O O' : Set Euclidean3}
    (hOD : O ⊆ flatCLM '' ball (0 : ℂ) 1) (hO'D : O' ⊆ flatCLM '' ball (0 : ℂ) 1)
    (b : Bool) {y : Euclidean3} (hyO' : y ∈ O') (hyO : y ∈ closure O) :
    (closure (lensSide O b) ∩ lensSide O' b).Nonempty := by
  refine ⟨lensSec b y, ?_, (lensSec_mem hO'D b hyO').1⟩
  refine closure_mono ?_ (mem_closure_image (continuous_lensSec b).continuousAt hyO)
  rintro _ ⟨y', hy', rfl⟩
  exact (lensSec_mem hOD b hy').1

theorem lensHom_planarProjection (p : unitInterval × Euclidean3) :
    planarProjection (lensHom p) = planarProjection p.2 := add_e3 _ _

theorem lensHom_pz (p : unitInterval × Euclidean3) :
    pzCLM (lensHom p) = (1 - (p.1 : ℝ)) * pzCLM p.2 := by
  rw [lensHom, pz_add_e3]
  ring

theorem range_flatDisk : Set.range flatDisk = flatCLM '' closedBall (0 : ℂ) 1 := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, z.2, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩

def collarCoeff (p : unitInterval × Euclidean3) : ℝ :=
  1 - (p.1 : ℝ) + (p.1 : ℝ) * (max 1 (lensGauge p.2))⁻¹

theorem continuous_collarCoeff : Continuous collarCoeff := by
  have ht : Continuous fun p : unitInterval × Euclidean3 => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hm : Continuous fun p : unitInterval × Euclidean3 => max 1 (lensGauge p.2) :=
    continuous_const.max (continuous_lensGauge.comp continuous_snd)
  exact (continuous_const.sub ht).add
    (ht.mul (hm.inv₀ fun p => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'))

theorem flatDisk_ambientCollar :
    HasAmbientCollar (bipyramidRealization '' bipyramid.space) := by
  rw [realization_image]
  refine ⟨univ, fun p => collarCoeff p • p.2, isOpen_univ, subset_univ _,
    (continuous_collarCoeff.smul continuous_snd).continuousOn, ?_, ?_, ?_, fun _ _ _ => trivial⟩
  · intro x _
    simp [collarCoeff]
  · intro x _
    have hm : 0 < max 1 (lensGauge x) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hc : collarCoeff (1, x) = (max 1 (lensGauge x))⁻¹ := by
      simp [collarCoeff]
    change lensGauge (collarCoeff (1, x) • x) ≤ 1
    rw [hc, lensGauge_smul (inv_nonneg.mpr hm.le), inv_mul_le_iff₀ hm, mul_one]
    exact le_max_right _ _
  · intro t x hx
    have hx' : lensGauge x ≤ 1 := hx
    change collarCoeff (t, x) • x = x
    rw [collarCoeff, max_eq_left hx', inv_one, mul_one, sub_add_cancel, one_smul]

theorem convex_openSimplex (s : Finset ℂ) : Convex ℝ (Analysis.Convex.openSimplex s) := by
  exact _root_.DifferentialGeometry.Topology.PiecewiseLinear.convex_openSimplex s

theorem zero_notMem_triVerts : (0 : ℂ) ∉ triVerts := by
  intro h
  simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h <;>
    simp [Complex.ext_iff, tri, triangleVertexTwo, triangleVertexThree] at h

theorem openSimplex_nonempty {s : Finset ℂ} (hs : s.Nonempty) : (Analysis.Convex.openSimplex s).Nonempty :=
  ⟨_, centroid_mem_openSimplex hs⟩

abbrev flatFace (s : Finset ℂ) : Set Euclidean3 :=
  openImageFace (⇑flatCLM) radialGrid s

theorem flatFace_preconnected (s : Finset ℂ) : IsPreconnected (flatFace s) :=
  ((convex_openSimplex s).isPreconnected.image _
    radialGrid_continuous.continuousOn).image _ flatCLM.continuous.continuousOn

theorem flatFace_subset {s : Finset ℂ} (hs : radialGrid '' Analysis.Convex.openSimplex s ⊆ ball 0 1) :
    flatFace s ⊆ flatCLM '' ball (0 : ℂ) 1 :=
  image_mono hs

theorem flatFace_two_subset {s2 : Finset ℂ} (hs2 : s2 ∈ triComplex.faces)
    (hc : s2.card = 3) : flatFace s2 ⊆ flatCLM '' ball (0 : ℂ) 1 :=
  flatFace_subset (flatDisk_prepared.image_openSimplex_subset_ball hs2 hc)

theorem not_interior_boundary_edge {e : Finset ℂ} (he : e ∈ triBoundary.faces) :
    ¬ radialGrid '' Analysis.Convex.openSimplex e ⊆ ball 0 1 := by
  intro hball
  have hne : e.Nonempty := he.2.1
  have hz := centroid_mem_openSimplex hne
  have hmem : e.centroid ℝ id ∈ frontier {z : ℂ | triGauge z ≤ 1} := by
    rw [← convexHull_triVerts, frontier_triSet]
    exact triBoundary.convexHull_subset_space he (openSimplex_subset_convexHull e hz)
  rw [frontier_triSet_eq, mem_ofPred_eq] at hmem
  have h1 := hball (mem_image_of_mem _ hz)
  rw [mem_ball, dist_zero_right, norm_radialGrid, hmem] at h1
  exact lt_irrefl _ h1

theorem interior_edge_eq {e : Finset ℂ} (he : e ∈ triComplex.faces) (hc : e.card = 2)
    (hball : radialGrid '' Analysis.Convex.openSimplex e ⊆ ball 0 1) :
    ∃ v ∈ triVerts, e = {0, v} := by
  rcases (mem_coneComplex_faces_iff isConeBase_tri).mp he with h | h | ⟨τ, hτ, rfl⟩
  · exact absurd hball (not_interior_boundary_edge h)
  · rw [h] at hc
    simp at hc
  · have h0 : (0 : ℂ) ∉ τ := fun h0 => zero_notMem_triVerts (hτ.1 h0)
    rw [Finset.card_insert_of_notMem h0] at hc
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
    exact ⟨v, hτ.1 (Finset.mem_singleton_self v), rfl⟩

theorem face_eq_of_flatFace_eq {e e' : Finset ℂ} (he : e ∈ triComplex.faces)
    (he' : e' ∈ triComplex.faces) (hEq : flatFace e' = flatFace e) : e' = e := by
  have hinj : Function.Injective (⇑flatCLM ∘ radialGrid) :=
    flatCLM_injective.comp radialGrid_injective
  have hEq' : Analysis.Convex.openSimplex e' = Analysis.Convex.openSimplex e := by
    have h2 : (⇑flatCLM ∘ radialGrid) '' Analysis.Convex.openSimplex e' =
        (⇑flatCLM ∘ radialGrid) '' Analysis.Convex.openSimplex e := by
      rw [image_comp, image_comp]
      exact hEq
    exact hinj.image_injective h2
  have hz := centroid_mem_openSimplex (triComplex.nonempty_of_mem_faces he)
  exact face_eq_of_mem_openSimplex triComplex he' he (hEq' ▸ hz) hz

theorem germ_face {v x : ℂ} (hv : v ∈ triVerts) (hx : x ∈ triVerts) (hxv : x ≠ v) :
    ({0, v, x} : Finset ℂ) ∈ triComplex.faces ∧ ({0, v, x} : Finset ℂ).card = 3 := by
  have hv0 : v ≠ 0 := fun h => zero_notMem_triVerts (h ▸ hv)
  have hx0 : x ≠ 0 := fun h => zero_notMem_triVerts (h ▸ hx)
  have hτ : ({v, x} : Finset ℂ) ∈ triBoundary.faces := by
    refine ⟨Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hx), by simp, fun h => ?_⟩
    have h2 : ({v, x} : Finset ℂ).card = 2 := Finset.card_pair (Ne.symm hxv)
    rw [h, triVerts_card] at h2
    omega
  refine ⟨(mem_coneComplex_faces_iff isConeBase_tri).mpr (Or.inr (Or.inr ⟨_, hτ, rfl⟩)), ?_⟩
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm hv0, Ne.symm hx0]),
    Finset.card_pair (Ne.symm hxv)]

theorem half_point {v x : ℂ} (hv0 : v ≠ 0) (hx0 : x ≠ 0) (hxv : x ≠ v) :
    flatCLM (radialGrid ((1 / 2 : ℝ) • v)) ∈ flatFace {0, v} ∧
      flatCLM (radialGrid ((1 / 2 : ℝ) • v)) ∈ closure (flatFace {0, v, x}) := by
  refine ⟨mem_image_of_mem _ (mem_image_of_mem _ ?_), ?_⟩
  · refine ⟨fun _ => 1 / 2, fun _ _ => by norm_num, ?_, ?_⟩
    · rw [Finset.sum_pair (Ne.symm hv0)]
      norm_num
    · rw [Finset.sum_pair (Ne.symm hv0), smul_zero, zero_add]
  · have hcont : Continuous fun ε : ℝ =>
        flatCLM (radialGrid ((1 / 2 : ℝ) • v + ε • x)) :=
      flatCLM.continuous.comp (radialGrid_continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))
    have ht : Tendsto (fun ε : ℝ => flatCLM (radialGrid ((1 / 2 : ℝ) • v + ε • x)))
        (𝓝[>] 0) (𝓝 (flatCLM (radialGrid ((1 / 2 : ℝ) • v)))) := by
      have h0 : Tendsto (fun ε : ℝ => flatCLM (radialGrid ((1 / 2 : ℝ) • v + ε • x)))
          (𝓝[>] 0) (𝓝 (flatCLM (radialGrid ((1 / 2 : ℝ) • v + (0 : ℝ) • x)))) :=
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa only [zero_smul, add_zero] using h0
    refine mem_closure_of_tendsto ht (Filter.eventually_of_mem
      (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun ε hε => ?_)
    refine mem_image_of_mem _ (mem_image_of_mem _ ?_)
    exact mem_openSimplex_triple (w₁ := 1 / 2 - ε) (w₂ := 1 / 2) (w₃ := ε) (Ne.symm hv0)
      (Ne.symm hx0) (Ne.symm hxv) (by linarith [hε.2]) (by norm_num) hε.1 (by ring)
      (by rw [smul_zero, zero_add])

theorem flat_rotation {e : Finset ℂ} (he : e ∈ triComplex.faces) (hc : e.card = 2)
    (hball : radialGrid '' Analysis.Convex.openSimplex e ⊆ ball 0 1) :
    HasRealizedRotationSystem (E := Euclidean3) (⇑flatCLM) triComplex radialGrid
      realizationImage lensProj (fun s b => lensSide (flatFace s) b) e := by
  obtain ⟨v, hv, rfl⟩ := interior_edge_eq he hc hball
  have hv0 : v ≠ 0 := fun h => zero_notMem_triVerts (h ▸ hv)
  have hcard : (triVerts.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hv, triVerts_card]
  obtain ⟨a, b, hab, hEr⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ triVerts.erase v := by rw [hEr]; simp
  have hb : b ∈ triVerts.erase v := by rw [hEr]; simp
  obtain ⟨hav, haT⟩ := Finset.mem_erase.mp ha
  obtain ⟨hbv, hbT⟩ := Finset.mem_erase.mp hb
  have ha0 : a ≠ 0 := fun h => zero_notMem_triVerts (h ▸ haT)
  have hb0 : b ≠ 0 := fun h => zero_notMem_triVerts (h ▸ hbT)
  set Oe := flatFace {0, v} with hOe
  have hOeD : Oe ⊆ flatCLM '' ball (0 : ℂ) 1 := flatFace_subset hball
  have hTS := lens_isTwoSided (flatFace_preconnected {0, v}) hOeD
  let germ : Fin (2 * 1) → Finset ℂ := fun j => if j.val = 0 then {0, v, a} else {0, v, b}
  let out : Fin (2 * 1) → Bool := fun j => decide (j.val = 0)
  have hgerm : ∀ k, ∃ x, x ∈ triVerts ∧ x ≠ v ∧ x ≠ 0 ∧ germ k = {0, v, x} := by
    intro k
    by_cases hk : k.val = 0
    · exact ⟨a, haT, hav, ha0, by simp only [germ, hk, ↓reduceIte]⟩
    · exact ⟨b, hbT, hbv, hb0, by simp only [germ, hk, ↓reduceIte]⟩
  have hgD : ∀ k, flatFace (germ k) ⊆ flatCLM '' ball (0 : ℂ) 1 := by
    intro k
    obtain ⟨x, hxT, hxv, -, hk⟩ := hgerm k
    rw [hk]
    exact flatFace_two_subset (germ_face hv hxT hxv).1 (germ_face hv hxT hxv).2
  have hy0 : ∀ k, flatCLM (radialGrid ((1 / 2 : ℝ) • v)) ∈ Oe ∧
      flatCLM (radialGrid ((1 / 2 : ℝ) • v)) ∈ closure (flatFace (germ k)) := by
    intro k
    obtain ⟨x, -, hxv, hx0, hk⟩ := hgerm k
    rw [hk]
    exact half_point hv0 hx0 hxv
  have hrot : ∀ j : Fin (2 * 1), (!out (finRotate (2 * 1) j)) = out j := by decide
  have hopp : ∀ j : Fin (2 * 1), finRotate (2 * 1) (finRotate (2 * 1) j) = j ∧
      finRotate (2 * 1) j ≠ j := by decide
  have hdist : ∀ j k : Fin (2 * 1), j ≠ k → out j = !out k := by decide
  have hab' : ({0, v, a} : Finset ℂ) ≠ {0, v, b} := by
    intro h
    have : a ∈ ({0, v, b} : Finset ℂ) := h ▸ (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h1 | h1
    exacts [ha0 h1, hav h1, hab h1]
  refine ⟨1, germ, fun _ => {0, v}, finRotate (2 * 1), out,
    fun j => lensSide Oe (out j), one_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_contra hne
    have hd := hdist i j hne
    by_cases hi : i.val = 0
    · have hj : j.val ≠ 0 := fun hj => hne (Fin.ext (hi.trans hj.symm))
      simp only [germ, hi, hj, ↓reduceIte] at hij
      exact hab' hij
    · have hj : j.val = 0 := by omega
      simp only [germ, hi, hj, ↓reduceIte] at hij
      exact hab' hij.symm
  · intro s2
    constructor
    · rintro ⟨hs2, hs2c, e', he', -, he's2, hEq⟩
      have he'e : e' = {0, v} := face_eq_of_flatFace_eq he he' hEq
      obtain ⟨τ, hτ, rfl⟩ := triComplex_face_card_three hs2 hs2c
      have h0τ : (0 : ℂ) ∉ τ := fun h0 => zero_notMem_triVerts (hτ.1 h0)
      have hvτ : v ∈ τ := by
        have : v ∈ insert (0 : ℂ) τ := he's2 (he'e ▸ by simp)
        rcases Finset.mem_insert.mp this with h | h
        exacts [absurd h hv0, h]
      have hτc : τ.card = 2 := by
        rw [Finset.card_insert_of_notMem h0τ] at hs2c
        omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_erase_of_mem hvτ, hτc] : (τ.erase v).card = 1)
      have hxτ : x ∈ τ.erase v := by rw [hx]; simp
      obtain ⟨hxv, hxτ'⟩ := Finset.mem_erase.mp hxτ
      have hτeq : τ = {v, x} := by
        rw [← Finset.insert_erase hvτ, hx]
      have hxE : x ∈ triVerts.erase v := Finset.mem_erase.mpr ⟨hxv, hτ.1 hxτ'⟩
      rw [hEr] at hxE
      rcases Finset.mem_insert.mp hxE with rfl | hxb
      · exact ⟨⟨0, by norm_num⟩, by simp [germ, hτeq]⟩
      · rw [Finset.mem_singleton.mp hxb] at hτeq
        exact ⟨⟨1, by norm_num⟩, by simp [germ, hτeq]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨x, hxT, hxv, -, hj⟩ := hgerm j
      refine ⟨by rw [hj]; exact (germ_face hv hxT hxv).1,
        by rw [hj]; exact (germ_face hv hxT hxv).2, {0, v}, he, hc, ?_, rfl⟩
      rw [hj]
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with hu | hu
      exacts [Or.inl hu, Or.inr (Or.inl hu)]
  · intro j
    obtain ⟨x, -, -, -, hj⟩ := hgerm j
    refine ⟨he, hc, ?_, rfl⟩
    rw [hj]
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rcases hu with hu | hu
    exacts [Or.inl hu, Or.inr (Or.inl hu)]
  · intro j
    exact ⟨(hopp j).1, (hopp j).2, rfl⟩
  · intro ht
    exfalso
    obtain ⟨-, ⟨w, -, hwz, hFw⟩, -⟩ :=
      ht.2 _ (mem_image_of_mem _ (show (1 / 2 : ℝ) • v ∈ Analysis.Convex.openSimplex ({0, v} : Finset ℂ) from
        ⟨fun _ => 1 / 2, fun _ _ => by norm_num, by rw [Finset.sum_pair (Ne.symm hv0)]; norm_num,
          by rw [Finset.sum_pair (Ne.symm hv0), smul_zero, zero_add]⟩))
    exact hwz (flatCLM_injective hFw)
  · rw [← hTS.2.1]
    ext q
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      cases hoj : out j
      · rw [hoj] at hj
        exact Or.inr hj
      · rw [hoj] at hj
        exact Or.inl hj
    · rintro (hq | hq)
      · exact ⟨⟨0, by norm_num⟩, hq⟩
      · exact ⟨⟨1, by norm_num⟩, hq⟩
  · intro j k hjk
    change Disjoint (lensSide Oe (out j)) (lensSide Oe (out k))
    rw [hdist j k hjk]
    cases out k
    · exact hTS.1
    · exact hTS.1.symm
  · intro j
    refine ⟨(hTS.2.2 (out j)).1, (hTS.2.2 (out j)).2.2.1,
      closure_lensSide_inter hOeD (out j), ?_,
      closure_lensSide_inter_nonempty (hgD j) hOeD (out j) (hy0 j).1 (hy0 j).2, ?_⟩
    · change closure (lensSide (flatFace (germ (finRotate (2 * 1) j)))
        (!out (finRotate (2 * 1) j))) ∩ _ ⊆ _
      rw [hrot j]
      exact closure_lensSide_inter hOeD (out j)
    · change (closure (lensSide (flatFace (germ (finRotate (2 * 1) j)))
        (!out (finRotate (2 * 1) j))) ∩ _).Nonempty
      rw [hrot j]
      exact closure_lensSide_inter_nonempty (hgD (finRotate (2 * 1) j)) hOeD (out j)
        (hy0 (finRotate (2 * 1) j)).1 (hy0 (finRotate (2 * 1) j)).2

theorem flatDisk_localProduct :
    HasLocalProductCollapse (E := Euclidean3) flatDisk (⇑flatCLM) triComplex
      radialGrid (bipyramidRealization '' bipyramid.space) := by
  rw [realization_image]
  refine ⟨lensProj, lensHom, continuous_lensProj.continuousOn, ?_, ?_,
    continuous_lensHom.continuousOn, ?_, ?_, ?_, ?_,
    fun s b => lensSide (flatFace s) b,
    fun s2 hs2 hc => lens_isTwoSided (flatFace_preconnected s2)
      (flatFace_two_subset hs2 hc),
    fun e he hc hball => flat_rotation he hc hball⟩
  · intro q hq
    have hq' : lensGauge q ≤ 1 := hq
    rw [range_flatDisk]
    refine ⟨planarProjection q, ?_, rfl⟩
    rw [mem_closedBall, dist_zero_right]
    have := abs_nonneg (pzCLM q)
    rw [lensGauge] at hq'
    linarith
  · rintro _ ⟨z, rfl⟩
    change flatCLM (planarProjection (flatCLM z)) = flatCLM z
    rw [flat]
  · intro x _
    simp [lensHom]
  · intro x _
    have hx := decomp x
    change x + (-((1 : ℝ) * pzCLM x)) • e3 = flatCLM (planarProjection x)
    rw [one_mul, neg_smul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
    exact hx.symm
  · rintro t _ ⟨z, rfl⟩
    change flatCLM z + (-((t : ℝ) * pzCLM (flatCLM z))) • e3 = flatCLM z
    rw [pz_flat, mul_zero, neg_zero, zero_smul, add_zero]
  · intro t q hq
    have hq' : lensGauge q ≤ 1 := hq
    change lensGauge (lensHom (t, q)) ≤ 1
    rw [lensGauge, lensHom_planarProjection, lensHom_pz, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr t.2.2)]
    rw [lensGauge] at hq'
    have h1 : (1 - (t : ℝ)) * |pzCLM q| ≤ |pzCLM q| := by
      have := abs_nonneg (pzCLM q)
      nlinarith [t.2.1]
    change ‖planarProjection q‖ + (1 - (t : ℝ)) * |pzCLM q| ≤ 1
    linarith

theorem flatDisk_sectorControlled :
    ∃ (Nb : Set Euclidean3) (R : Euclidean3 → Euclidean3), IsRelRegularNbhd flatDisk Nb R ∧
      IsSectorControlledCollapse (E := Euclidean3) (⇑flatCLM) triComplex radialGrid
        Nb R ∧ HasAmbientCollar Nb ∧
      Nb = bipyramidRealization '' bipyramid.space :=
  relative_regular_nbhd_sector_collar flatDisk_prepared flatDisk_localProduct
    flatDisk_ambientCollar

end DifferentialGeometry.Geometry
