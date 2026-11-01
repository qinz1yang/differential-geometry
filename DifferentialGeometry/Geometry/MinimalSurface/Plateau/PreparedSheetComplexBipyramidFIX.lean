import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.PreparedSheetComplexTriangleFIX
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

set_option autoImplicit false
noncomputable section

open Set Filter Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology ContDiff NNReal

namespace DifferentialGeometry.Geometry

abbrev Euclidean3 := EuclideanSpace ℝ (Fin 3)

def coord (p : Euclidean3) : Fin 3 → ℝ := EuclideanSpace.equiv (Fin 3) ℝ p

def mk3 (x y z : ℝ) : Euclidean3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

theorem coord_mk3 (x y z : ℝ) : coord (mk3 x y z) = ![x, y, z] :=
  (EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply _

theorem coord_injective : Function.Injective coord :=
  (EuclideanSpace.equiv (Fin 3) ℝ).injective

theorem mk3_coord (p : Euclidean3) :
    p = mk3 (coord p 0) (coord p 1) (coord p 2) := by
  apply coord_injective
  rw [coord_mk3]
  ext i; fin_cases i <;> rfl

theorem coord_add (p q : Euclidean3) (i : Fin 3) :
    coord (p + q) i = coord p i + coord q i := by
  simp [coord]

theorem coord_smul (a : ℝ) (p : Euclidean3) (i : Fin 3) :
    coord (a • p) i = a * coord p i := by
  simp [coord]

def flatCLM : ℂ →L[ℝ] Euclidean3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ![Complex.reCLM, Complex.imCLM, 0] i)

theorem coord_flat (z : ℂ) : coord (flatCLM z) = ![z.re, z.im, 0] := by
  have : coord (flatCLM z) = ContinuousLinearMap.pi
      (fun i => ![Complex.reCLM, Complex.imCLM, 0] i) z :=
    (EuclideanSpace.equiv (Fin 3) ℝ).apply_symm_apply _
  rw [this]
  ext i
  fin_cases i <;> simp

theorem flat_eq_mk3 (z : ℂ) : flatCLM z = mk3 z.re z.im 0 :=
  coord_injective (by rw [coord_flat, coord_mk3])

theorem flatCLM_injective : Function.Injective flatCLM := by
  intro z w hzw
  have h := congrArg coord hzw
  rw [coord_flat, coord_flat] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  exact Complex.ext (by simpa using h0) (by simpa using h1)

def pzCLM : Euclidean3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

theorem pzCLM_apply (p : Euclidean3) : pzCLM p = coord p 2 := rfl

def proj12 (p : Euclidean3) : ℂ := ⟨coord p 0, coord p 1⟩

theorem flat (z : ℂ) : proj12 (flatCLM z) = z := by
  simp [proj12, coord_flat]

theorem pz_flat (z : ℂ) : pzCLM (flatCLM z) = 0 := by
  rw [pzCLM_apply, coord_flat]; rfl

theorem pz_mk3 (x y z : ℝ) : pzCLM (mk3 x y z) = z := by
  rw [pzCLM_apply, coord_mk3]; rfl

def flatAffine : ℂ →ᵃ[ℝ] Euclidean3 := flatCLM.toLinearMap.toAffineMap

theorem flatAffine_apply (z : ℂ) : flatAffine z = flatCLM z := rfl

theorem injOn_simplicialMap_flat :
    InjOn (simplicialMap triComplex (⇑flatAffine)) triComplex.space := by
  intro x hx y hy hxy
  rw [simplicialMap_eqOn_affine _ _ hx, simplicialMap_eqOn_affine _ _ hy] at hxy
  exact flatCLM_injective hxy

theorem affineIndependent_flat_faces :
    ∀ σ ∈ triComplex.faces,
      AffineIndependent ℝ ((↑) : {u // u ∈ σ.image (⇑flatAffine)} → Euclidean3) := fun _ hσ =>
  affineIndependent_image_of_injOn_convexHull flatAffine (triComplex.indep hσ)
    (flatCLM_injective.injOn)

def Kflat : Geometry.SimplicialComplex ℝ Euclidean3 :=
  simplicialImage triComplex (⇑flatAffine) affineIndependent_flat_faces
    injOn_simplicialMap_flat

theorem Kflat_space : Kflat.space = flatCLM '' triComplex.space := by
  rw [Kflat, simplicialImage_space]
  exact image_congr (simplicialMap_eqOn_affine _ _)

theorem Kflat_faces_finite : Kflat.faces.Finite :=
  haveI : Finite triComplex.faces := triComplex_faces_finite.to_subtype
  simplicialImage_faces_finite _ _ _ _

theorem pz_eq_zero_of_mem_Kflat {x : Euclidean3} (hx : x ∈ Kflat.space) : pzCLM x = 0 := by
  rw [Kflat_space] at hx
  obtain ⟨z, -, rfl⟩ := hx
  exact pz_flat z

theorem pz_eq_zero_of_mem_face {σ : Finset Euclidean3} (hσ : σ ∈ Kflat.faces) {v : Euclidean3}
    (hv : v ∈ σ) : pzCLM v = 0 :=
  pz_eq_zero_of_mem_Kflat
    (Kflat.convexHull_subset_space hσ (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv)))

theorem isConeBase_Kflat {a : Euclidean3} (ha : pzCLM a ≠ 0) : IsConeBase a Kflat where
  notMem_space := fun h => ha (pz_eq_zero_of_mem_Kflat h)
  indep := by
    intro σ hσ
    have haσ : a ∉ σ := fun h => ha (pz_eq_zero_of_mem_face hσ h)
    have h := (affineIndependent_insert_iff haσ (Kflat.indep hσ)).mpr (by
      rintro ⟨c, -, hc⟩
      have h2 := congrArg pzCLM hc
      rw [map_sum] at h2
      refine ha (h2.symm.trans (Finset.sum_eq_zero fun v hv => ?_))
      rw [map_smul, pz_eq_zero_of_mem_face hσ hv, smul_zero])
    refine AffineIndependent.mono (t := ((insert a σ : Finset Euclidean3) : Set Euclidean3)) h ?_
    rw [Finset.coe_insert]
  radial := by
    intro x hx y hy t _ hyx
    have h1 := congrArg pzCLM hyx
    rw [map_add, map_smul, map_sub, pz_eq_zero_of_mem_Kflat hx, pz_eq_zero_of_mem_Kflat hy,
      smul_eq_mul] at h1
    have ht : t = 1 := by
      have : (1 - t) * pzCLM a = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h ha
    rw [hyx, ht, one_smul, add_sub_cancel]

theorem pz_ne_zero_apex {ε : ℝ} (hε : ε ≠ 0) : pzCLM (mk3 0 0 ε) ≠ 0 := by
  rw [pz_mk3]; exact hε

def coneKflat (ε : ℝ) (hε : ε ≠ 0) : Geometry.SimplicialComplex ℝ Euclidean3 :=
  coneComplex (isConeBase_Kflat (pz_ne_zero_apex hε))

theorem mem_hull_filter {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : E →ₗ[ℝ] ℝ) {s : Finset E} (hs : ∀ v ∈ s, 0 ≤ lam v) {p : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) (hlam : lam p = 0) :
    p ∈ convexHull ℝ ((s.filter (fun v => lam v = 0) : Finset E) : Set E) := by
  obtain ⟨w, hw0, hw1, hwp⟩ := mem_convexHull_iff_exists_weights.mp hp
  have hsum : ∑ v ∈ s, w v * lam v = 0 := by
    rw [← hlam, ← hwp, map_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_eq_mul]
  have hzero : ∀ v ∈ s, w v * lam v = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun v hv => mul_nonneg (hw0 v hv) (hs v hv)).mp hsum
  have hw : ∀ v ∈ s, w v ≠ 0 → lam v = 0 := fun v hv hne =>
    (mul_eq_zero.mp (hzero v hv)).resolve_left hne
  refine mem_convexHull_iff_exists_weights.mpr ⟨w, fun v hv => hw0 v (Finset.mem_filter.mp hv).1,
    ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne fun v hv hne => hw v hv hne, hw1]
  · rw [Finset.sum_filter_of_ne fun v hv hne => hw v hv (fun h => hne (by rw [h, zero_smul])), hwp]

theorem lam_nonneg_of_mem_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (lam : E →ₗ[ℝ] ℝ) {s : Finset E} (hs : ∀ v ∈ s, 0 ≤ lam v) {p : E}
    (hp : p ∈ convexHull ℝ (s : Set E)) : 0 ≤ lam p := by
  obtain ⟨w, hw0, -, hwp⟩ := mem_convexHull_iff_exists_weights.mp hp
  rw [← hwp, map_sum]
  exact Finset.sum_nonneg fun v hv => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hw0 v hv) (hs v hv)

theorem coneKflat_face {ε : ℝ} (hε : ε ≠ 0) {s : Finset Euclidean3}
    (hs : s ∈ (coneKflat ε hε).faces) :
    (∀ v ∈ s, pzCLM v = 0 ∨ v = mk3 0 0 ε) ∧
      (∀ v ∈ s, v ≠ mk3 0 0 ε → pzCLM v = 0) ∧
      ((s.filter (fun v => pzCLM v = 0)).Nonempty →
        s.filter (fun v => pzCLM v = 0) ∈ Kflat.faces) := by
  have hbase : IsConeBase (mk3 0 0 ε) Kflat := isConeBase_Kflat (pz_ne_zero_apex hε)
  have hap : pzCLM (mk3 0 0 ε) ≠ 0 := pz_ne_zero_apex hε
  rcases (mem_coneComplex_faces_iff hbase).mp hs with h | h | ⟨σ, hσ, rfl⟩
  · refine ⟨fun v hv => Or.inl (pz_eq_zero_of_mem_face h hv),
      fun v hv _ => pz_eq_zero_of_mem_face h hv, fun _ => ?_⟩
    rwa [Finset.filter_true_of_mem fun v hv => pz_eq_zero_of_mem_face h hv]
  · subst h
    refine ⟨fun v hv => Or.inr (Finset.mem_singleton.mp hv), fun v hv hne => absurd
      (Finset.mem_singleton.mp hv) hne, fun hne => ?_⟩
    exfalso
    obtain ⟨v, hv⟩ := hne
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
    rw [Finset.mem_singleton.mp hv1] at hv2
    exact hap hv2
  · have haσ : mk3 0 0 ε ∉ σ := fun h => hap (pz_eq_zero_of_mem_face hσ h)
    refine ⟨fun v hv => ?_, fun v hv hne => ?_, fun _ => ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Or.inr rfl
      · exact Or.inl (pz_eq_zero_of_mem_face hσ hv)
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact absurd rfl hne
      · exact pz_eq_zero_of_mem_face hσ hv
    · rw [Finset.filter_insert]
      simp only [hap, ↓reduceIte]
      rw [Finset.filter_true_of_mem fun v hv => pz_eq_zero_of_mem_face hσ hv]
      exact hσ

theorem neg_one_ne_zero : (-1 : ℝ) ≠ 0 := by norm_num

theorem cone_cross_compat :
    ∀ s ∈ (coneKflat 1 one_ne_zero).faces, ∀ t ∈ (coneKflat (-1) neg_one_ne_zero).faces,
      convexHull ℝ (s : Set Euclidean3) ∩ convexHull ℝ (t : Set Euclidean3) ⊆
        convexHull ℝ ((s : Set Euclidean3) ∩ (t : Set Euclidean3)) := by
  intro s hs t ht p ⟨hps, hpt⟩
  obtain ⟨hs1, -, hs3⟩ := coneKflat_face one_ne_zero hs
  obtain ⟨ht1, -, ht3⟩ := coneKflat_face neg_one_ne_zero ht
  have hsn : ∀ v ∈ s, 0 ≤ pzCLM.toLinearMap v := by
    intro v hv
    rcases hs1 v hv with h | rfl
    · rw [ContinuousLinearMap.coe_coe, h]
    · rw [ContinuousLinearMap.coe_coe, pz_mk3]; norm_num
  have htn : ∀ v ∈ t, 0 ≤ (-pzCLM).toLinearMap v := by
    intro v hv
    rcases ht1 v hv with h | rfl
    · rw [ContinuousLinearMap.coe_coe, neg_apply, h]; norm_num
    · rw [ContinuousLinearMap.coe_coe, neg_apply, pz_mk3]; norm_num
  have hp0 : pzCLM p = 0 := by
    have h1 := lam_nonneg_of_mem_hull _ hsn hps
    have h2 := lam_nonneg_of_mem_hull _ htn hpt
    rw [ContinuousLinearMap.coe_coe] at h1
    rw [ContinuousLinearMap.coe_coe, neg_apply] at h2
    linarith
  have h1 := mem_hull_filter _ hsn hps (by rw [ContinuousLinearMap.coe_coe]; exact hp0)
  have h2 := mem_hull_filter _ htn hpt (by
    rw [ContinuousLinearMap.coe_coe, neg_apply, hp0, neg_zero])
  have e1 : s.filter (fun v => pzCLM.toLinearMap v = 0) = s.filter (fun v => pzCLM v = 0) :=
    Finset.filter_congr fun v _ => by rw [ContinuousLinearMap.coe_coe]
  have e2 : t.filter (fun v => (-pzCLM).toLinearMap v = 0) =
      t.filter (fun v => pzCLM v = 0) :=
    Finset.filter_congr fun v _ => by
      rw [ContinuousLinearMap.coe_coe, neg_apply, neg_eq_zero]
  rw [e1] at h1
  rw [e2] at h2
  have hne1 : (s.filter (fun v => pzCLM v = 0)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at h1
    simp at h1
  have hne2 : (t.filter (fun v => pzCLM v = 0)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at h2
    simp at h2
  have h3 := Kflat.inter_subset_convexHull (hs3 hne1) (ht3 hne2) ⟨h1, h2⟩
  exact convexHull_mono (inter_subset_inter (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    (Finset.coe_subset.mpr (Finset.filter_subset _ _))) h3

def bipyramid : Geometry.SimplicialComplex ℝ Euclidean3 :=
  unionComplex (coneKflat 1 one_ne_zero) (coneKflat (-1) neg_one_ne_zero)
    cone_cross_compat

theorem bipyramid_faces_finite : bipyramid.faces.Finite :=
  unionComplex_faces_finite _ _ _ (coneComplex_faces_finite _ Kflat_faces_finite)
    (coneComplex_faces_finite _ Kflat_faces_finite)

def bipyramidSet : Set Euclidean3 := {p | triGauge (proj12 p) + |pzCLM p| ≤ 1}

theorem add (p q : Euclidean3) : proj12 (p + q) = proj12 p + proj12 q := by
  refine Complex.ext ?_ ?_ <;> simp [proj12, coord_add]

theorem smul (a : ℝ) (p : Euclidean3) : proj12 (a • p) = a • proj12 p := by
  refine Complex.ext ?_ ?_ <;> simp [proj12, coord_smul]

theorem convex_bipyramidSet : Convex ℝ bipyramidSet := by
  intro x hx y hy a b ha hb hab
  rw [bipyramidSet, mem_ofPred_eq] at hx hy ⊢
  rw [add, smul, smul, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  have h1 := triGauge_convex ha hb (proj12 x) (proj12 y)
  have h2 : |a * pzCLM x + b * pzCLM y| ≤ a * |pzCLM x| + b * |pzCLM y| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

theorem mem_bipyramidSet_flat {z : ℂ} (hz : triGauge z ≤ 1) :
    flatCLM z ∈ bipyramidSet := by
  rw [bipyramidSet, mem_ofPred_eq, flat, pz_flat, abs_zero, add_zero]
  exact hz

theorem apex_mem_bipyramidSet {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    mk3 0 0 ε ∈ bipyramidSet := by
  have h0 : proj12 (mk3 0 0 ε) = 0 := by
    refine Complex.ext ?_ ?_ <;> simp [proj12, coord_mk3]
  rw [bipyramidSet, mem_ofPred_eq, h0, pz_mk3, triGauge_zero]
  rcases hε with rfl | rfl <;> norm_num

theorem cone_space_subset_bipyramidSet {ε : ℝ} (hε0 : ε ≠ 0) (hε : ε = 1 ∨ ε = -1) :
    (coneKflat ε hε0).space ⊆ bipyramidSet := by
  refine coneComplex_space_subset_convex convex_bipyramidSet (apex_mem_bipyramidSet hε)
    (isConeBase_Kflat (pz_ne_zero_apex hε0)) ?_
  intro x hx
  rw [Kflat_space] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  rw [triComplex_space] at hz
  exact mem_bipyramidSet_flat hz

theorem apex_combo (ε s x y : ℝ) :
    mk3 0 0 ε + s • (mk3 x y 0 - mk3 0 0 ε) =
      mk3 (s * x) (s * y) (ε + -(s * ε)) := by
  ext i
  fin_cases i <;> simp [mk3]

theorem planarProjection_mk3 (x y z : ℝ) : proj12 (mk3 x y z) = ⟨x, y⟩ := by
  simp [proj12, coord_mk3]

theorem mk3_mem_cone_space {ε : ℝ} (hε0 : ε ≠ 0) (hε : ε = 1 ∨ ε = -1) (x y z : ℝ)
    (hp : mk3 x y z ∈ bipyramidSet) (hpz : 0 ≤ ε * z) :
    mk3 x y z ∈ (coneKflat ε hε0).space := by
  rw [bipyramidSet, mem_ofPred_eq, planarProjection_mk3, pz_mk3] at hp
  rw [coneKflat, mem_coneComplex_space_iff]
  have habs : |z| = ε * z := by
    rcases hε with rfl | rfl
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  have hg0 := triGauge_nonneg (⟨x, y⟩ : ℂ)
  by_cases hone : |z| = 1
  · left
    have hu0 : (⟨x, y⟩ : ℂ) = 0 := by
      by_contra h
      have := triGauge_pos h
      linarith
    have hx : x = 0 := congrArg Complex.re hu0
    have hy : y = 0 := congrArg Complex.im hu0
    have hzε : z = ε := by
      rcases hε with rfl | rfl <;> linarith
    rw [hx, hy, hzε]
  · right
    have hlt : |z| < 1 := lt_of_le_of_ne (by linarith) hone
    have hs : 0 < 1 - |z| := by linarith
    have hs1 : 1 - |z| ≤ 1 := by linarith [abs_nonneg z]
    refine ⟨flatCLM ((1 - |z|)⁻¹ • (⟨x, y⟩ : ℂ)), ?_, 1 - |z|, hs, hs1, ?_⟩
    · rw [Kflat_space]
      refine ⟨(1 - |z|)⁻¹ • (⟨x, y⟩ : ℂ), ?_, rfl⟩
      rw [triComplex_space, mem_ofPred_eq, triGauge_smul (inv_nonneg.mpr hs.le),
        inv_mul_le_iff₀ hs]
      linarith
    · rw [flat_eq_mk3, apex_combo]
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hs.ne', mul_inv_cancel_left₀ hs.ne']
      congr 1
      rw [show ε + -((1 - |z|) * ε) = |z| * ε by ring, habs]
      rcases hε with rfl | rfl <;> ring

theorem bipyramid_space : bipyramid.space = bipyramidSet := by
  rw [bipyramid, unionComplex_space]
  refine Subset.antisymm (union_subset
    (cone_space_subset_bipyramidSet one_ne_zero (Or.inl rfl))
    (cone_space_subset_bipyramidSet neg_one_ne_zero (Or.inr rfl))) fun p hp => ?_
  rw [mk3_coord p] at hp ⊢
  have hz : coord p 2 = pzCLM p := rfl
  rcases le_total 0 (coord p 2) with h | h
  · exact Or.inl (mk3_mem_cone_space one_ne_zero (Or.inl rfl) _ _ _ hp (by linarith))
  · exact Or.inr (mk3_mem_cone_space neg_one_ne_zero (Or.inr rfl) _ _ _ hp (by linarith))

theorem isCompact_bipyramidSet : IsCompact bipyramidSet := by
  rw [← bipyramid_space]
  exact bipyramid_faces_finite.isCompact_biUnion
    (fun s _ => s.finite_toSet.isCompact_convexHull ℝ)

def coordCLM (i : Fin 3) : Euclidean3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

theorem coordCLM_apply (i : Fin 3) (p : Euclidean3) : coordCLM i p = coord p i := rfl

theorem abs_coord_le_norm (p : Euclidean3) (i : Fin 3) : |coord p i| ≤ ‖p‖ := by
  have h := PiLp.norm_apply_le p i
  rwa [Real.norm_eq_abs] at h

def hplanes : Fin 6 → Euclidean3 →L[ℝ] ℝ :=
  ![-coordCLM 1 + coordCLM 2, -coordCLM 1 - coordCLM 2,
    coordCLM 0 + coordCLM 1 + coordCLM 2,
    coordCLM 0 + coordCLM 1 - coordCLM 2,
    -coordCLM 0 + coordCLM 2, -coordCLM 0 - coordCLM 2]

theorem hplanes_apply (p : Euclidean3) :
    hplanes 0 p = -coord p 1 + coord p 2 ∧
    hplanes 1 p = -coord p 1 - coord p 2 ∧
    hplanes 2 p = coord p 0 + coord p 1 + coord p 2 ∧
    hplanes 3 p = coord p 0 + coord p 1 - coord p 2 ∧
    hplanes 4 p = -coord p 0 + coord p 2 ∧
    hplanes 5 p = -coord p 0 - coord p 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hplanes, coordCLM_apply]

theorem bipyramidSet_eq_halfspaces :
    bipyramidSet =
      {p | ∀ i, (fun i => (hplanes i).toLinearMap) i p ≤ (fun _ => (1 : ℝ)) i} := by
  ext p
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hplanes_apply p
  have hz := abs_cases (coord p 2)
  constructor
  · intro hp i
    rw [bipyramidSet, mem_ofPred_eq] at hp
    have h1 := triGauge_ge_re (proj12 p)
    have h2 := triGauge_ge_im (proj12 p)
    have h3 := triGauge_ge_sum (proj12 p)
    simp only [proj12] at h1 h2 h3 hp
    rw [pzCLM_apply] at hp
    fin_cases i
    · change hplanes 0 p ≤ 1
      rw [q0]; rcases hz with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
    · change hplanes 1 p ≤ 1
      rw [q1]; rcases hz with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
    · change hplanes 2 p ≤ 1
      rw [q2]; rcases hz with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
    · change hplanes 3 p ≤ 1
      rw [q3]; rcases hz with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
    · change hplanes 4 p ≤ 1
      rw [q4]; rcases hz with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
    · change hplanes 5 p ≤ 1
      rw [q5]; rcases hz with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith
  · intro h
    rw [bipyramidSet, mem_ofPred_eq, pzCLM_apply]
    have h0 : hplanes 0 p ≤ 1 := h 0
    have h1 : hplanes 1 p ≤ 1 := h 1
    have h2 : hplanes 2 p ≤ 1 := h 2
    have h3 : hplanes 3 p ≤ 1 := h 3
    have h4 : hplanes 4 p ≤ 1 := h 4
    have h5 : hplanes 5 p ≤ 1 := h 5
    rw [q0] at h0
    rw [q1] at h1
    rw [q2] at h2
    rw [q3] at h3
    rw [q4] at h4
    rw [q5] at h5
    unfold triGauge
    simp only [proj12]
    rw [← max_add_add_right, ← max_add_add_right]
    refine max_le (max_le ?_ ?_) ?_ <;> rcases hz with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> linarith

theorem isHPolytope_bipyramidSet : IsHPolytope bipyramidSet :=
  ⟨isCompact_bipyramidSet, Fin 6, inferInstance, fun i => (hplanes i).toLinearMap,
    fun _ => 1, bipyramidSet_eq_halfspaces⟩

theorem zero_mem_interior_bipyramidSet : (0 : Euclidean3) ∈ interior bipyramidSet := by
  refine mem_interior.mpr ⟨ball 0 (1 / 4), fun p hp => ?_, isOpen_ball, mem_ball_self (by norm_num)⟩
  rw [mem_ball, dist_zero_right] at hp
  rw [bipyramidSet, mem_ofPred_eq, pzCLM_apply]
  have h0 := abs_coord_le_norm p 0
  have h1 := abs_coord_le_norm p 1
  have h2 := abs_coord_le_norm p 2
  have hg : triGauge (proj12 p) ≤ |coord p 0| + |coord p 1| := by
    unfold triGauge
    simp only [proj12]
    refine max_le (max_le ?_ ?_) ?_
    · linarith [neg_le_abs (coord p 0), abs_nonneg (coord p 1)]
    · linarith [neg_le_abs (coord p 1), abs_nonneg (coord p 0)]
    · linarith [le_abs_self (coord p 0), le_abs_self (coord p 1)]
  linarith

theorem isPLBall_bipyramid_space : IsPLBall 3 bipyramid.space := by
  rw [bipyramid_space]
  have h := isHPolytope_bipyramidSet.isPLBall ⟨0, zero_mem_interior_bipyramidSet⟩
  rwa [finrank_euclideanSpace_fin] at h

theorem bipyramid_manifold : IsCombinatorialManifoldWithBoundary 3 bipyramid := by
  have : Finite bipyramid.faces := bipyramid_faces_finite.to_subtype
  have hball := isPLBall_bipyramid_space
  let _ : DecidableEq Euclidean3 := fun a b => Classical.propDecidable (a = b)
  intro v hv
  exact isPLSphere_or_isPLBall_geometricLink_of_isPLBall bipyramid (n := 2) hball hv

def flatDisk : C(closedDisk, Euclidean3) :=
  ⟨fun z => flatCLM z, flatCLM.continuous.comp continuous_subtype_val⟩

def bipyramidRealization (p : Euclidean3) : Euclidean3 :=
  diskExtension flatDisk (radialGrid (proj12 p)) + pzCLM p • mk3 0 0 1

theorem mk3_add_smul (a b c : ℝ) : mk3 a b 0 + c • mk3 0 0 1 = mk3 a b c := by
  ext i
  fin_cases i <;> simp [mk3]

theorem diskExtension_flat {w : ℂ} (hw : ‖w‖ ≤ 1) :
    diskExtension flatDisk w = flatCLM w := by
  have := diskExtension_coe flatDisk ⟨w, by rwa [mem_closedBall, dist_zero_right]⟩
  simpa [flatDisk] using this

theorem realization_eq {p : Euclidean3} (hp : p ∈ bipyramidSet) :
    bipyramidRealization p = mk3 (radialGrid (proj12 p)).re
      (radialGrid (proj12 p)).im (pzCLM p) := by
  have hp' := hp
  rw [bipyramidSet, mem_ofPred_eq] at hp'
  have hn : ‖radialGrid (proj12 p)‖ ≤ 1 := by
    rw [norm_radialGrid]
    linarith [abs_nonneg (pzCLM p)]
  rw [bipyramidRealization, diskExtension_flat hn, flat_eq_mk3, mk3_add_smul]

def realizationImage : Set Euclidean3 := {q | ‖proj12 q‖ + |pzCLM q| ≤ 1}

theorem planarProjection_apply (q : Euclidean3) : proj12 q = ⟨coord q 0, coord q 1⟩ := rfl

theorem realization_image :
    bipyramidRealization '' bipyramid.space = realizationImage := by
  rw [bipyramid_space]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' := hp
    rw [bipyramidSet, mem_ofPred_eq] at hp'
    rw [realizationImage, mem_ofPred_eq, realization_eq hp, planarProjection_mk3, pz_mk3]
    have : ‖(⟨(radialGrid (proj12 p)).re, (radialGrid (proj12 p)).im⟩ : ℂ)‖ =
        triGauge (proj12 p) := by
      rw [← norm_radialGrid]
    rw [this]
    exact hp'
  · intro hq
    rw [realizationImage, mem_ofPred_eq] at hq
    have hu : proj12 q ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall, dist_zero_right]
      linarith [abs_nonneg (pzCLM q)]
    obtain ⟨z₀, hz₀, hαz⟩ := radialGrid_surjOn hu
    rw [mem_ofPred_eq] at hz₀
    have hpmem : mk3 z₀.re z₀.im (pzCLM q) ∈ bipyramidSet := by
      rw [bipyramidSet, mem_ofPred_eq, planarProjection_mk3, pz_mk3]
      have : (⟨z₀.re, z₀.im⟩ : ℂ) = z₀ := rfl
      rw [this, ← norm_radialGrid, hαz]
      exact hq
    refine ⟨_, hpmem, ?_⟩
    rw [realization_eq hpmem, planarProjection_mk3, pz_mk3]
    have : (⟨z₀.re, z₀.im⟩ : ℂ) = z₀ := rfl
    rw [this, hαz]
    exact (mk3_coord q).symm

theorem realization_injOn : InjOn bipyramidRealization bipyramid.space := by
  rw [bipyramid_space]
  intro p hp q hq hpq
  rw [realization_eq hp, realization_eq hq] at hpq
  have h := congrArg coord hpq
  rw [coord_mk3, coord_mk3] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2
  have hα : radialGrid (proj12 p) = radialGrid (proj12 q) := Complex.ext h0 h1
  have hmem : ∀ r : Euclidean3, r ∈ bipyramidSet → proj12 r ∈ {z : ℂ | triGauge z ≤ 1} := by
    intro r hr
    rw [bipyramidSet, mem_ofPred_eq] at hr
    rw [mem_ofPred_eq]
    linarith [abs_nonneg (pzCLM r)]
  have hπ : proj12 p = proj12 q := radialGrid_injective hα
  rw [mk3_coord p, mk3_coord q]
  have e0 : coord p 0 = coord q 0 := congrArg Complex.re hπ
  have e1 : coord p 1 = coord q 1 := congrArg Complex.im hπ
  have e2 : coord p 2 = coord q 2 := h2
  rw [e0, e1, e2]

theorem continuous_coord (i : Fin 3) : Continuous fun p : Euclidean3 => coord p i :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous

theorem continuous_proj12 : Continuous proj12 := by
  have : proj12 =
      fun q => ((coord q 0 : ℝ) : ℂ) + ((coord q 1 : ℝ) : ℂ) * Complex.I := by
    funext q
    refine Complex.ext ?_ ?_ <;> simp [proj12]
  rw [this]
  exact (Complex.continuous_ofReal.comp (continuous_coord 0)).add
    ((Complex.continuous_ofReal.comp (continuous_coord 1)).mul continuous_const)

theorem continuous_realization : Continuous bipyramidRealization := by
  unfold bipyramidRealization
  exact ((flatDisk.continuous.comp diskRetraction_lipschitz.continuous).comp
    (radialGrid_continuous.comp continuous_proj12)).add
    (pzCLM.continuous.smul continuous_const)

theorem continuous_realizationGauge :
    Continuous fun q : Euclidean3 => ‖proj12 q‖ + |pzCLM q| :=
  (continuous_proj12.norm).add pzCLM.continuous.abs

theorem flat_mem_interior {z : ℂ} (hz : ‖z‖ < 1) :
    flatCLM z ∈ interior realizationImage := by
  refine mem_interior.mpr ⟨{q : Euclidean3 | ‖proj12 q‖ + |pzCLM q| < 1},
    fun q hq => by
      rw [realizationImage, mem_ofPred_eq]
      exact le_of_lt hq,
    isOpen_lt continuous_realizationGauge continuous_const, ?_⟩
  rw [mem_ofPred_eq, flat, pz_flat, abs_zero, add_zero]
  exact hz

theorem flat_mem_frontier {w : ℂ} (hw : ‖w‖ = 1) :
    flatCLM w ∈ frontier realizationImage := by
  refine mem_frontier_sublevel (F := fun q : Euclidean3 => ‖proj12 q‖ + |pzCLM q|)
    continuous_realizationGauge (fun t q ht => ?_) ?_
  · simp only [smul, map_smul, smul_eq_mul, norm_smul, abs_mul, Real.norm_eq_abs,
      abs_of_nonneg ht]
    ring
  · simp only [flat, pz_flat, abs_zero, add_zero]
    exact hw

end DifferentialGeometry.Geometry
