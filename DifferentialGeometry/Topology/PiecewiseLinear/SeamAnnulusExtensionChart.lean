module

public import DifferentialGeometry.Topology.PiecewiseLinear.DiskBoundaryCollar
public import DifferentialGeometry.Topology.PiecewiseLinear.AnnularBandUniqueness
public import DifferentialGeometry.Topology.PiecewiseLinear.PLAnnulusTopology
public import DifferentialGeometry.Topology.Compactness.Tube

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear


theorem exists_lateral_collar_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) P)
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {W : Set (E × ℝ)} {ρ : (E × ℝ) × ℝ → E × ℝ}
    (hρ : IsPLHomeomorphOn ρ (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ (r '' stdSimplexBoundary 2) ×ˢ {a}, ρ (z, c) = z)
    (hWA : W ⊆ (r '' stdSimplexBoundary 2) ×ˢ Icc a b)
    (hWtop : Disjoint W ((r '' stdSimplexBoundary 2) ×ˢ {b})) :
    ∃ η : (Fin 3 → ℝ) × ℝ → E × ℝ,
      IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (closure (((r '' stdSimplexBoundary 2) ×ˢ Icc a b) \ W)) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {0}) =
        ρ '' (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ {d}) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {1}) = (r '' stdSimplexBoundary 2) ×ˢ {b} ∧
      closure (((r '' stdSimplexBoundary 2) ×ˢ Icc a b) \ W) ∩ W =
        ρ '' (((r '' stdSimplexBoundary 2) ×ˢ {a}) ×ˢ {d}) ∧
      W ∪ closure (((r '' stdSimplexBoundary 2) ×ˢ Icc a b) \ W) =
        (r '' stdSimplexBoundary 2) ×ˢ Icc a b := by
  let J := r '' stdSimplexBoundary 2
  let A := J ×ˢ Icc a b
  let D₀ := P ×ˢ {a}
  let D₁ := P ×ˢ {b}
  let J₀ := J ×ˢ {a}
  let J₁ := J ×ˢ {b}
  let L := ρ '' (J₀ ×ˢ {d})
  let S := P ×ˢ {a, b} ∪ A
  have hP : IsPLBall 2 P := ⟨r, hr⟩
  have hJP : J ⊆ P := (image_mono (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hS : IsPLSphere 2 S := hr.isPLSphere_prism_boundary hab
  have hr₀ := hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const a)
  have hr₁ := hr.trans (hP.isPolyhedron.isPLHomeomorphOn_prod_const b)
  have hb₀ : ((fun x : E => (x, a)) ∘ r) '' stdSimplexBoundary 2 = J₀ := by
    rw [image_comp, ← prod_singleton]
  have hb₁ : ((fun x : E => (x, b)) ∘ r) '' stdSimplexBoundary 2 = J₁ := by
    rw [image_comp, ← prod_singleton]
  have hJ₀W : J₀ ⊆ W := fun z hz => hzero z hz ▸ hρ.bijOn.mapsTo ⟨hz, le_rfl, hcd.le⟩
  have hWD : W ∩ D₀ = J₀ := by
    apply Subset.antisymm
    · intro z hz
      exact ⟨(hWA hz.1).1, hz.2.2⟩
    · intro z hz
      exact ⟨hJ₀W hz, hJP hz.1, hz.2⟩
  have hρ' : IsPLHomeomorphOn ρ
      ((((fun x : E => (x, a)) ∘ r) '' stdSimplexBoundary 2) ×ˢ Icc c d) W := by
    rwa [hb₀]
  obtain ⟨q, hq, hqb, -⟩ := hr₀.exists_isPLHomeomorphOn_union_collar hcd hρ'
    (fun z hz => hzero z (hb₀.subset hz)) (by rwa [hb₀])
  rw [hb₀] at hqb
  change q '' stdSimplexBoundary 2 = L at hqb
  have hLW : L ⊆ W := by
    apply (image_mono _).trans hρ.image_eq.subset
    intro z hz
    exact ⟨hz.1, hz.2.symm ▸ ⟨hcd.le, le_rfl⟩⟩
  have hD₀S : D₀ ⊆ S := fun z hz => Or.inl ⟨hz.1, Or.inl hz.2⟩
  have hD₁S : D₁ ⊆ S := fun z hz => Or.inl ⟨hz.1, Or.inr hz.2⟩
  have hWS : W ⊆ S := hWA.trans subset_union_right
  have hdis : Disjoint (D₀ ∪ W) D₁ := by
    apply disjoint_left.mpr
    intro z hz hz₁
    rcases hz with hz | hz
    · exact hab.ne (hz.2.symm.trans hz₁.2)
    · exact disjoint_left.mp hWtop hz ⟨(hWA hz).1, hz₁.2⟩
  obtain ⟨η, hη, hηS, hη₀, hη₁, hηD₀, hηD₁, hcover⟩ :=
    exists_isPLHomeomorphOn_lateral_annulus_cover_of_disjoint_disks
      hS hq hr₁ hqb hb₁ (union_subset hD₀S hWS) hD₁S hdis
  let B := η '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
  have hLB : L ⊆ B := by
    rw [← hη₀]
    apply image_mono
    intro z hz
    exact ⟨hz.1, hz.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
  have hJ₁B : J₁ ⊆ B := by
    rw [← hη₁]
    apply image_mono
    intro z hz
    exact ⟨hz.1, hz.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
  have hBA : B ⊆ A := by
    intro z hz
    rcases hηS hz with ⟨hzP, hza | hzb⟩ | hzA
    · exact hWA (hLW (hηD₀ ▸ ⟨hz, Or.inl ⟨hzP, hza⟩⟩))
    · have hzJ : z ∈ J₁ := hηD₁ ▸ ⟨hz, hzP, hzb⟩
      exact ⟨hzJ.1, hzb.symm ▸ ⟨hab.le, le_rfl⟩⟩
    · exact hzA
  have hBW : B ∩ W = L := by
    apply Subset.antisymm
    · exact fun z hz => hηD₀ ▸ ⟨hz.1, Or.inr hz.2⟩
    · exact fun z hz => ⟨hLB hz, hLW hz⟩
  have hAB : W ∪ B = A := by
    apply Subset.antisymm (union_subset hWA hBA)
    intro z hz
    rcases hcover (Or.inr hz) with ((hzD | hzW) | hzD) | hzB
    · exact Or.inl (hJ₀W ⟨hz.1, hzD.2⟩)
    · exact Or.inl hzW
    · exact Or.inr (hJ₁B ⟨hz.1, hzD.2⟩)
    · exact Or.inr hzB
  have hAnn : IsAnnulusOn B L J₁ := by
    have h := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
      hη.isPiecewiseAffineOn.continuousOn hη.bijOn.injOn
    rwa [hη₀, hη₁] at h
  have hBcl : IsClosed B := hAnn.isCompact.isClosed
  have heq : closure (A \ W) = B := by
    apply Subset.antisymm
    · apply closure_minimal _ hBcl
      intro z hz
      exact (hAB.symm.subset hz.1).resolve_left hz.2
    · rw [← hAnn.closure_sdiff_ends]
      apply closure_mono
      intro z hz
      exact ⟨hBA hz.1, fun hzW => hz.2 (Or.inl (hBW ▸ ⟨hz.1, hzW⟩))⟩
  exact ⟨η, heq.symm ▸ hη, hη₀, hη₁, by rw [heq]; exact hBW,
    by rw [heq]; exact hAB⟩




theorem exists_collar_complement_of_rim_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {A W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc a b) A)
    {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ ((φ '' (stdSimplexBoundary 2 ×ˢ {a})) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {a}), ρ (z, c) = z)
    (hWA : W ⊆ A) (hWtop : Disjoint W (φ '' (stdSimplexBoundary 2 ×ˢ {b}))) :
    ∃ η : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc a b) (closure (A \ W)) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {a}) =
        ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {a})) ×ˢ {d}) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {b}) = φ '' (stdSimplexBoundary 2 ×ˢ {b}) ∧
      closure (A \ W) ∩ W = ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {a})) ×ˢ {d}) ∧
      W ∪ closure (A \ W) = A := by
  let V := stdSimplexBoundary 2 ×ˢ Icc a b
  let B₀ := stdSimplexBoundary 2 ×ˢ {a}
  let B₁ := stdSimplexBoundary 2 ×ˢ {b}
  let τ := Function.invFunOn φ V
  let W₀ := τ '' W
  have hbd : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hV : IsPolyhedron V := hbd.prod isHPolytope_Icc.isPolyhedron
  have hB₀ : IsPolyhedron B₀ := hbd.prod (isHPolytope_singleton _).isPolyhedron
  have hB₀V : B₀ ⊆ V := fun z hz => ⟨hz.1, by rw [show z.2 = a from hz.2]; exact ⟨le_rfl, hab.le⟩⟩
  have hbase := hφ.restrict hB₀ hB₀V
  have hW : IsPolyhedron W := by
    rw [← hρ.image_eq]
    exact ((hB₀.image_of_isPiecewiseAffineOn hbase.isPiecewiseAffineOn hbase.bijOn.injOn).prod
      isHPolytope_Icc.isPolyhedron).image_of_isPiecewiseAffineOn
        hρ.isPiecewiseAffineOn hρ.bijOn.injOn
  have hτW : IsPLHomeomorphOn τ W W₀ := hφ.symm.restrict hW hWA
  have hW₀ : IsPolyhedron W₀ :=
    hW.image_of_isPiecewiseAffineOn hτW.isPiecewiseAffineOn hτW.bijOn.injOn
  have hW₀V : W₀ ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hφ.symm.bijOn.mapsTo (hWA hz)
  have hback : φ '' W₀ = W := by
    rw [image_image]
    exact (image_congr fun z hz => hφ.bijOn.invOn_invFunOn.2 (hWA hz)).trans (image_id _)
  let ψ := τ ∘ ρ ∘ Prod.map φ id
  have hψ : IsPLHomeomorphOn ψ (B₀ ×ˢ Icc c d) W₀ :=
    ((hbase.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hρ).trans hτW
  have hψzero : ∀ z ∈ B₀, ψ (z, c) = z := by
    intro z hz
    change τ (ρ (φ z, c)) = z
    rw [hzero (φ z) (mem_image_of_mem φ hz)]
    exact hφ.bijOn.invOn_invFunOn.1 (hB₀V hz)
  have hdis : Disjoint W₀ B₁ := by
    apply disjoint_left.mpr
    intro z hzW hzB
    exact disjoint_left.mp hWtop (hback.subset (mem_image_of_mem φ hzW))
      (mem_image_of_mem φ hzB)
  have hid := (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  obtain ⟨η, hη, hη₀, hη₁, hmeet, hcover⟩ :=
    exists_lateral_collar_complement hid hab hcd
      (by simpa only [image_id] using hψ) (by simpa only [image_id] using hψzero)
      (by simpa only [image_id] using hW₀V) (by simpa only [image_id] using hdis)
  simp only [image_id] at hη hη₀ hη₁ hmeet hcover
  let σ : ℝ → ℝ := fun t => (t - a) / (b - a)
  let T : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ := Prod.map id σ
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hσ : IsPLHomeomorphOn σ (Icc a b) (Icc 0 1) := by
    have hp : IsPolyhedron (Icc a b) := isHPolytope_Icc.isPolyhedron
    have haff : IsPiecewiseAffineOn
        (fun t : ℝ => (b - a)⁻¹ * t + (-a / (b - a))) univ :=
      isPiecewiseAffineOn_of_affine
        ((b - a)⁻¹ • (AffineMap.id ℝ ℝ) + AffineMap.const ℝ ℝ (-a / (b - a)))
        isOpen_univ
    have hpl' : IsPiecewiseAffineOn
        (fun t : ℝ => (b - a)⁻¹ * t + (-a / (b - a))) (Icc a b) :=
      haff.mono_of_isPolyhedron hp (subset_univ _)
    have hpl : IsPiecewiseAffineOn σ (Icc a b) := by
      convert hpl' using 1
      ext t
      dsimp [σ]
      field_simp [hba]
      ring
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp hpl ?_
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      change 0 ≤ (t - a) / (b - a) ∧ (t - a) / (b - a) ≤ 1
      constructor
      · exact div_nonneg (by linarith [ht.1]) (by linarith)
      · rw [div_le_one (by linarith)]
        linarith [ht.2]
    · intro x hx y hy hxy
      change (x - a) / (b - a) = (y - a) / (b - a) at hxy
      field_simp [hba] at hxy
      linarith
    · intro t ht
      refine ⟨a + (b - a) * t, ⟨?_, ?_⟩, ?_⟩
      · nlinarith [ht.1]
      · nlinarith [ht.2]
      · change (a + (b - a) * t - a) / (b - a) = t
        field_simp [hba]
        ring
  have hT : IsPLHomeomorphOn T V (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) :=
    hbd.isPLHomeomorphOn_id.prodMap hσ
  have hTa : T '' (stdSimplexBoundary 2 ×ˢ {a}) = stdSimplexBoundary 2 ×ˢ {0} := by
    change Prod.map id σ '' (stdSimplexBoundary 2 ×ˢ {a}) = _
    rw [prodMap_image_prod, image_id, image_singleton]
    have hσa : σ a = 0 := by
      dsimp [σ]
      field_simp [hba]
      ring
    rw [hσa]
  have hTb : T '' (stdSimplexBoundary 2 ×ˢ {b}) = stdSimplexBoundary 2 ×ˢ {1} := by
    change Prod.map id σ '' (stdSimplexBoundary 2 ×ˢ {b}) = _
    rw [prodMap_image_prod, image_id, image_singleton]
    have hσb : σ b = 1 := by
      dsimp [σ]
      field_simp [hba]
    rw [hσb]
  have hηT : IsPLHomeomorphOn (η ∘ T) V (closure (V \ W₀)) := hT.trans hη
  let C := closure (V \ W₀)
  have hCV : C ⊆ V := closure_minimal sdiff_subset hV.isClosed
  have hC : IsPolyhedron C := hV.closure_sdiff hW₀
  have himage : φ '' C = closure (A \ W) := by
    rw [show C = closure (V \ W₀) from rfl,
      image_closure_of_isCompact (hV.isCompact.of_isClosed_subset isClosed_closure hCV)
        (hφ.isPiecewiseAffineOn.continuousOn.mono hCV),
      hφ.bijOn.injOn.image_sdiff_subset hW₀V, hφ.image_eq, hback]
  have hlevel : φ '' (ψ '' (B₀ ×ˢ {d})) = ρ '' ((φ '' B₀) ×ˢ {d}) := by
    rw [image_image]
    have heq : EqOn (φ ∘ ψ) (ρ ∘ Prod.map φ id) (B₀ ×ˢ {d}) := by
      intro z hz
      have hz' : z ∈ B₀ ×ˢ Icc c d := ⟨hz.1, hz.2.symm ▸ ⟨hcd.le, le_rfl⟩⟩
      exact hφ.bijOn.invOn_invFunOn.2 (hWA (hρ.bijOn.mapsTo
        ⟨mem_image_of_mem φ hz'.1, hz'.2⟩))
    change (φ ∘ ψ) '' (B₀ ×ˢ {d}) = _
    rw [heq.image_eq, image_comp, prodMap_image_prod, image_id]
  refine ⟨(φ ∘ η) ∘ T, ?_, ?_, ?_, ?_, ?_⟩
  · exact himage ▸ hηT.trans (hφ.restrict hC hCV)
  · rw [image_comp, hTa, image_comp, hη₀]
    exact hlevel
  · rw [image_comp, hTb, image_comp, hη₁]
  · rw [← himage, ← hback, ← hφ.bijOn.injOn.image_inter hCV hW₀V, hmeet, hlevel]
  · rw [← himage, ← hback, ← image_union, hcover, hφ.image_eq]

end DifferentialGeometry.Topology.PiecewiseLinear

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphOn.exists_annulus_complement_of_rim_collar
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} (hcd : c < d) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ (z, c) = z)
    (hWA : W ⊆ A) (hWtop : Disjoint W (φ '' (stdSimplexBoundary 2 ×ˢ {1}))) :
    ∃ η : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (closure (A \ W)) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {0}) =
        ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {d}) ∧
      η '' (stdSimplexBoundary 2 ×ˢ {1}) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
      closure (A \ W) ∩ W = ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {d}) ∧
      W ∪ closure (A \ W) = A :=
  exists_collar_complement_of_rim_collar (by norm_num : (0 : ℝ) < 1) hcd hφ hρ hzero hWA hWtop

theorem IsPLHomeomorphOn.exists_short_rim_collar_annulus_complement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A W : Set E} {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    {c d : ℝ} (hcd : c < d) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c d) W)
    (hzero : ∀ z ∈ φ '' (stdSimplexBoundary 2 ×ˢ {0}), ρ (z, c) = z)
    (hWA : W ⊆ A) :
    ∃ e : ℝ, c < e ∧ e ≤ d ∧
      let W' := ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ Icc c e)
      ∃ η : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn η (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) (closure (A \ W')) ∧
        η '' (stdSimplexBoundary 2 ×ˢ {0}) =
          ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {e}) ∧
        η '' (stdSimplexBoundary 2 ×ˢ {1}) = φ '' (stdSimplexBoundary 2 ×ˢ {1}) ∧
        closure (A \ W') ∩ W' = ρ '' ((φ '' (stdSimplexBoundary 2 ×ˢ {0})) ×ˢ {e}) ∧
        W' ∪ closure (A \ W') = A := by
  let J₀ := φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})
  let J₁ := φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})
  have hbd : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  have hJ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsPolyhedron (φ '' (stdSimplexBoundary 2 ×ˢ {t})) := by
    have hpoly := hbd.prod (isHPolytope_singleton t).isPolyhedron
    have hsub : stdSimplexBoundary 2 ×ˢ {t} ⊆ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
      fun z hz => ⟨hz.1, hz.2.symm ▸ ht⟩
    exact hpoly.image_of_isPiecewiseAffineOn
      (hφ.isPiecewiseAffineOn.mono_of_isPolyhedron hpoly hsub) (hφ.bijOn.injOn.mono hsub)
  have hdis : Disjoint J₀ J₁ := by
    apply disjoint_left.mpr
    rintro z ⟨x, hx, hxz⟩ ⟨y, hy, hyz⟩
    have heq := hφ.bijOn.injOn
      (show x ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 from
        ⟨hx.1, hx.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩)
      (show y ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 from
        ⟨hy.1, hy.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩) (hxz.trans hyz.symm)
    exact zero_ne_one (hx.2.symm.trans ((congrArg Prod.snd heq).trans hy.2))
  have hO : J₁ᶜ ∈ 𝓝ˢ[A] J₀ := mem_nhdsSetWithin.mpr
    ⟨J₁ᶜ, (hJ 1 (by norm_num)).isClosed.isOpen_compl,
      fun z hz => fun hz' => disjoint_left.mp hdis hz hz', inter_subset_left⟩
  obtain ⟨e, hce, hed, he⟩ := IsCompact.exists_image_prod_Icc_subset
    (hJ 0 (by norm_num)).isCompact hcd hρ.isPiecewiseAffineOn.continuousOn
    (hρ.bijOn.mapsTo.mono_right hWA) (fun z hz => by rw [hzero z hz]; exact hz) hO
  have hsub : J₀ ×ˢ Icc c e ⊆ J₀ ×ˢ Icc c d :=
    prod_mono_right (Icc_subset_Icc le_rfl hed)
  have hρ' := hρ.restrict ((hJ 0 (by norm_num)).prod isHPolytope_Icc.isPolyhedron) hsub
  refine ⟨e, hce, hed, exists_collar_complement_of_rim_collar (by norm_num : (0 : ℝ) < 1) hce hφ hρ' hzero
    ((image_mono hsub).trans hρ.image_eq.subset |>.trans hWA) ?_⟩
  exact disjoint_left.mpr fun z hz hz' => he hz hz'

end DifferentialGeometry.Topology.PiecewiseLinear
