module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Convex.GaugeRescale
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.TietzeExtension
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney.Defs
public import DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleLevels
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

public section

set_option autoImplicit false

open Set Filter
open DifferentialGeometry.Topology.Morse.Attachment.ModelCell (morseNorm morseNormalForm negPart posPart
  recombine)
open scoped Manifold ContDiff _root_.Topology

noncomputable section

namespace DifferentialGeometry.Topology
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

theorem exists_nonvanishing_path {s : ℕ} (hs : 2 ≤ s) {t₀ t₁ δ : ℝ} (hδ : 0 < δ)
    (ht : t₀ + δ < t₁ - δ) {e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin s)}
    (he₁ : ContinuousOn e₁ (Icc t₀ (t₀ + δ))) (he₂ : ContinuousOn e₂ (Icc (t₁ - δ) t₁))
    (h₁ : ∀ t ∈ Icc t₀ (t₀ + δ), e₁ t ≠ 0) (h₂ : ∀ t ∈ Icc (t₁ - δ) t₁, e₂ t ≠ 0) :
    ∃ e : ℝ → EuclideanSpace ℝ (Fin s), ContinuousOn e (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, e t ≠ 0) ∧ EqOn e e₁ (Icc t₀ (t₀ + δ)) ∧ EqOn e e₂ (Icc (t₁ - δ) t₁) := by
  set a := t₀ + δ with ha
  set b := t₁ - δ with hb
  have hab : a < b := ht
  have hta : t₀ ≤ a := by rw [ha]; linarith
  have hbt : b ≤ t₁ := by rw [hb]; linarith
  have ha₁ : a ∈ Icc t₀ (t₀ + δ) := ⟨hta, le_rfl⟩
  have hb₂ : b ∈ Icc (t₁ - δ) t₁ := ⟨le_rfl, hbt⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin s)) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace_fin]
    omega
  have hpc : IsPathConnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin s))) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  have hjoin : JoinedIn ({0}ᶜ : Set (EuclideanSpace ℝ (Fin s))) (e₁ a) (e₂ b) :=
    hpc.joinedIn _ (h₁ a ha₁) _ (h₂ b hb₂)
  set γ := hjoin.somePath with hγ
  have hγmem : ∀ u, γ u ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin s))) := hjoin.somePath_mem
  let g : ℝ → EuclideanSpace ℝ (Fin s) := fun t => γ.extend ((t - a) / (b - a))
  have hgc : Continuous g :=
    γ.continuous_extend.comp ((continuous_id.sub continuous_const).div_const _)
  have hga : g a = e₁ a := by
    simp only [g, sub_self, zero_div, Path.extend_zero]
  have hgb : g b = e₂ b := by
    simp only [g, div_self (sub_ne_zero.mpr hab.ne'), Path.extend_one]
  have hgne : ∀ t, g t ≠ 0 := by
    intro t
    simp only [g]
    rw [Path.extend]
    exact hγmem _
  refine ⟨fun t => if t ≤ a then e₁ t else if t ≤ b then g t else e₂ t, ?_, ?_, ?_, ?_⟩
  · have hI : Icc t₀ t₁ = (Icc t₀ a ∪ Icc a b) ∪ Icc b t₁ := by
      rw [Icc_union_Icc_eq_Icc hta hab.le, Icc_union_Icc_eq_Icc (hta.trans hab.le) hbt]
    rw [hI]
    refine ContinuousOn.union_of_isClosed
      (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc) ?_
      (isClosed_Icc.union isClosed_Icc) isClosed_Icc
    · refine (he₁.mono (fun t ht => by exact ⟨ht.1, ht.2⟩)).congr ?_
      intro t ht
      simp only [ite_eq_left ht.2]
    · refine hgc.continuousOn.congr ?_
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        simp only [le_refl, ite_true, hga]
      · simp only [ite_eq_right (not_le.mpr h), ite_eq_left ht.2]
    · refine (he₂.mono (fun t ht => by exact ⟨ht.1, ht.2⟩)).congr ?_
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h
        simp only [ite_eq_right (not_le.mpr hab), le_refl, ite_true, hgb]
      · simp only [ite_eq_right (not_le.mpr (hab.trans h)), ite_eq_right (not_le.mpr h)]
  · intro t ht
    dsimp only
    split_ifs with h1 h2
    · exact h₁ t ⟨ht.1, h1⟩
    · exact hgne t
    · exact h₂ t ⟨(not_le.mp h2).le, ht.2⟩
  · intro t ht
    simp only [ite_eq_left ht.2]
  · intro t ht
    dsimp only
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]
      simp only [ite_eq_right (not_le.mpr hab), le_refl, ite_true, hgb]
    · simp only [ite_eq_right (not_le.mpr (hab.trans h)), ite_eq_right (not_le.mpr h)]

variable {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {f : M → ℝ}

theorem exists_levelField_at (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {s : ℕ}
    {G : M → EuclideanSpace ℝ (Fin s)} {O S : Set M} (hO : IsOpen O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O) (hS : IsClosed S) (hSO : S ⊆ O)
    (hsub : ∀ z ∈ S, ∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I z,
      mfderiv I 𝓘(ℝ, ℝ) f z v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z v = w)
    {z₀ : M} (hz₀ : mfderiv I 𝓘(ℝ, ℝ) f z₀ ≠ 0) (v₀ : TangentSpace I z₀)
    (hv₀ : mfderiv I 𝓘(ℝ, ℝ) f z₀ v₀ = 0)
    (hv₀G : z₀ ∈ S → mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z₀ v₀ = 0) :
    ∃ Z : LevelField I f, Z.Y z₀ = v₀ ∧ ∀ z ∈ S, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' (Z.Y z') = 0 := by
  classical
  have gen : ∀ (s' : ℕ) (G' : M → EuclideanSpace ℝ (Fin s')) (N₀ : Set M), N₀ ∈ 𝓝 z₀ →
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) ∞ G' N₀ →
      (∀ w : EuclideanSpace ℝ (Fin s'), ∃ v : TangentSpace I z₀,
        mfderiv I 𝓘(ℝ, ℝ) f z₀ v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) G' z₀ v = w) →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) G' z₀ v₀ = 0 →
      ∃ (k : ℕ) (Ys : Fin k → LevelField I f) (N : Set M), N ∈ 𝓝 z₀ ∧
        (∀ z ∈ N, ∀ j, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) G' z ((Ys j).Y z) = 0) ∧
        ∃ c : Fin k → ℝ, ∑ j, c j • (Ys j).Y z₀ = v₀ := by
    intro s' G' N₀ hN₀ hG' hsub' hv'
    let A : (Fin n → ℝ) →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f z₀
    let B : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin s') :=
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s')) G' z₀
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin s') :=
      LinearMap.prod A.toLinearMap B.toLinearMap
    have hL : ∀ v, L v = (A v, B v) := fun v => rfl
    obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, A u = 1 := by
      obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin n → ℝ, A u₀ ≠ 0 := by
        by_contra hC
        exact hz₀ (ContinuousLinearMap.ext fun u₀ => by
          by_contra h
          exact hC ⟨u₀, h⟩)
      refine ⟨(A u₀)⁻¹ • u₀, ?_⟩
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu₀]
    have hsurj : Function.Surjective L := by
      rintro ⟨a, w⟩
      obtain ⟨v', hv1, hv2⟩ := hsub' (w - a • B u)
      let v : Fin n → ℝ := v'
      refine ⟨a • u + v, ?_⟩
      rw [hL]
      have e1 : A (a • u + v) = a := by
        rw [map_add, map_smul, hu]
        rw [show A v = 0 from hv1]; simp
      have e2 : B (a • u + v) = w := by
        rw [map_add, map_smul]
        rw [show B v = w - a • B u from hv2]; abel
      rw [e1, e2]
    have hrank := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod,
      finrank_euclideanSpace_fin, Module.finrank_self, Module.finrank_fin_fun] at hrank
    obtain ⟨Ys, N, hN, htan, hind⟩ := exists_adaptedFields hf
      (k := Module.finrank ℝ L.ker) (s := s') (by omega) G' z₀ ⟨N₀, hN₀, hG'⟩ hz₀ hsub'
    refine ⟨Module.finrank ℝ L.ker, Ys, N, hN, htan, ?_⟩
    let Yv : Fin (Module.finrank ℝ L.ker) → (Fin n → ℝ) := fun j => (Ys j).Y z₀
    have hind' : LinearIndependent ℝ Yv := hind
    have hmem : ∀ j, Yv j ∈ LinearMap.ker L := by
      intro j
      refine LinearMap.mem_ker.2 ?_
      rw [hL (Yv j)]
      have h1 : A (Yv j) = 0 := (Ys j).level z₀
      have h2 : B (Yv j) = 0 := htan z₀ (mem_of_mem_nhds hN) j
      rw [h1, h2]; rfl
    have hspan : Submodule.span ℝ (Set.range Yv) = LinearMap.ker L := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.2 (Set.range_subset_iff.2 hmem)) ?_
      rw [finrank_span_eq_card hind', Fintype.card_fin]
    let w₀ : Fin n → ℝ := v₀
    have hv₀L : w₀ ∈ LinearMap.ker L := by
      refine LinearMap.mem_ker.2 ?_
      rw [hL w₀]
      have h1 : A w₀ = 0 := hv₀
      have h2 : B w₀ = 0 := hv'
      rw [h1, h2]; rfl
    rw [← hspan] at hv₀L
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv₀L
    exact ⟨c, hc⟩
  have tail : ∀ (k : ℕ) (Ys : Fin k → LevelField I f) (W : Set M), IsOpen W → z₀ ∈ W →
      (∀ z ∈ S ∩ W, ∃ N ∈ 𝓝 z, ∀ z' ∈ N, ∀ j,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' ((Ys j).Y z') = 0) →
      (∃ c : Fin k → ℝ, ∑ j, c j • (Ys j).Y z₀ = v₀) →
      ∃ Z : LevelField I f, Z.Y z₀ = v₀ ∧ ∀ z ∈ S, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' (Z.Y z') = 0 := by
    rintro k Ys W hW hz₀W htanW ⟨c, hc⟩
    obtain ⟨t, χ, hχs, -, -, hχW, hχt, -, hχ1⟩ :=
      exists_finite_smoothPartition (I := I) (ι := Unit) (K := {z₀}) isCompact_singleton
        (U := fun _ => W) (fun _ => hW)
        (fun x hx => mem_iUnion.2 ⟨(), by rw [mem_singleton_iff.1 hx]; exact hz₀W⟩)
    have hsum : ∀ x, ∑ i ∈ t, χ i x = χ () x := by
      intro x
      rw [Finset.sum_subset (Finset.subset_univ t) (fun i _ hi => by rw [hχt i hi]; rfl),
        Fintype.sum_unique]
    have h1 : χ () z₀ = 1 := by
      rw [← hsum]
      exact (hχ1.filter_mono (nhds_le_nhdsSet (mem_singleton z₀))).self_of_nhds
    obtain ⟨Z, hZ⟩ := LevelField.exists_sum_smul (Finset.univ : Finset (Fin k))
      (χ := fun j x => c j * χ () x) (fun j _ => contMDiff_const.mul (hχs ())) Ys
    refine ⟨Z, ?_, ?_⟩
    · rw [hZ, ← hc]
      simp [h1]
    · intro z hz
      by_cases hzt : z ∈ tsupport (χ ())
      · obtain ⟨N, hN, hNt⟩ := htanW z ⟨hz, hχW () hzt⟩
        refine ⟨N, hN, fun z' hz' => ?_⟩
        rw [hZ, map_sum]
        exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hNt z' hz' j, smul_zero]
      · refine ⟨(tsupport (χ ()))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hzt,
          fun z' hz' => ?_⟩
        have h0 : χ () z' = 0 := image_eq_zero_of_notMem_tsupport hz'
        rw [hZ]
        simp [h0]
  by_cases hz₀S : z₀ ∈ S
  · obtain ⟨k, Ys, N, hN, htan, hc⟩ :=
      gen s G O (hO.mem_nhds (hSO hz₀S)) hG (hsub z₀ hz₀S) (hv₀G hz₀S)
    exact tail k Ys (interior N) isOpen_interior (mem_interior_iff_mem_nhds.2 hN)
      (fun z hz => ⟨N, mem_interior_iff_mem_nhds.1 hz.2, fun z' hz' j => htan z' hz' j⟩) hc
  · obtain ⟨k, Ys, -, -, -, hc⟩ := gen 0 (fun _ => 0) univ univ_mem contMDiffOn_const
      (fun w => ⟨0, map_zero _, by rw [map_zero]; exact Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩)
      (by rw [mfderiv_const]; rfl)
    exact tail k Ys Sᶜ hS.isOpen_compl hz₀S (fun z hz => absurd hz.1 hz.2) hc

theorem exists_levelField_approx (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {s : ℕ}
    {G : M → EuclideanSpace ℝ (Fin s)} {O S : Set M} (hO : IsOpen O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O) (hS : IsClosed S) (hSO : S ⊆ O)
    (hsub : ∀ z ∈ S, ∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I z,
      mfderiv I 𝓘(ℝ, ℝ) f z v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z v = w)
    {m r : ℕ} {K : Set (Fin m → ℝ)} (hK : IsCompact K) {ψ : (Fin m → ℝ) → M}
    (hψ : ContinuousOn ψ K) (hψi : InjOn ψ K)
    (hreg : ∀ y ∈ K, mfderiv I 𝓘(ℝ, ℝ) f (ψ y) ≠ 0)
    {E : (Fin m → ℝ) → Fin r → (Fin n → ℝ)}
    (hEc : ∀ k, ContinuousOn (fun y => (⟨ψ y, E y k⟩ : TangentBundle I M)) K)
    (hEf : ∀ y ∈ K, ∀ k, mfderiv I 𝓘(ℝ, ℝ) f (ψ y) (E y k) = 0)
    (hEi : ∀ y ∈ K, LinearIndependent ℝ (E y))
    (hEs : ∀ y ∈ K, ∀ v : TangentSpace I (ψ y), mfderiv I 𝓘(ℝ, ℝ) f (ψ y) v = 0 →
      v ∈ Submodule.span ℝ (Set.range (E y)))
    {cf : (Fin m → ℝ) → Fin r → ℝ} (hcf : ContinuousOn cf K)
    (hcfS : ∀ y ∈ K, ψ y ∈ S →
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (ψ y) (frameVec E y (cf y)) = 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ Y : LevelField I f,
      (∀ z ∈ S, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' (Y.Y z') = 0) ∧
      ∀ y ∈ K, ∃ c' : Fin r → ℝ, Y.Y (ψ y) = frameVec E y c' ∧ ∀ k, |c' k - cf y k| < η := by
  classical
  have hloc : ∀ y₀ ∈ K, ∃ (Z : LevelField I f) (U : Set M), IsOpen U ∧ ψ y₀ ∈ U ∧
      (∀ z ∈ S, ∃ N ∈ 𝓝 z, ∀ z' ∈ N,
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G z' (Z.Y z') = 0) ∧
      ∃ c : (Fin m → ℝ) → Fin r → ℝ, ∀ y ∈ K, Z.Y (ψ y) = frameVec E y (c y) ∧
        (ψ y ∈ U → ∀ k, |c y k - cf y k| < η) := by
    intro y₀ hy₀
    have hv₀ : mfderiv I 𝓘(ℝ, ℝ) f (ψ y₀)
        (frameVec E y₀ (cf y₀) : TangentSpace I (ψ y₀)) = 0 := by
      have h := map_sum (mfderiv I 𝓘(ℝ, ℝ) f (ψ y₀)) (fun k => cf y₀ k • E y₀ k) Finset.univ
      refine h.trans (Finset.sum_eq_zero fun k _ => ?_)
      have h2 := (mfderiv I 𝓘(ℝ, ℝ) f (ψ y₀)).map_smul (cf y₀ k) (E y₀ k)
      refine h2.trans ?_
      rw [hEf y₀ hy₀ k, smul_zero]
    obtain ⟨Z, hZ₀, hZS⟩ := exists_levelField_at hf hO hG hS hSO hsub (hreg y₀ hy₀)
      (frameVec E y₀ (cf y₀) : TangentSpace I (ψ y₀)) hv₀ (hcfS y₀ hy₀)
    have hZc : ContinuousOn (fun y => (⟨ψ y, Z.Y (ψ y)⟩ : TangentBundle I M)) K :=
      Z.smooth.continuous.comp_continuousOn hψ
    have hspan : ∀ y ∈ K, Z.Y (ψ y) ∈ Submodule.span ℝ (Set.range (E y)) := by
      intro y hy
      have h := Z.level (ψ y)
      unfold dfV at h
      exact hEs y hy _ h
    obtain ⟨c, hcc, hcE⟩ := exists_continuousOn_frameCoeff (I := I) hψ hEc hEi
      (v := fun y => Z.Y (ψ y)) hZc hspan
    have hc₀ : c y₀ = cf y₀ := by
      have h1 : ∑ k, (c y₀ k - cf y₀ k) • E y₀ k = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        exact (hcE y₀ hy₀).trans hZ₀
      funext k
      have := Fintype.linearIndependent_iff.1 (hEi y₀ hy₀) _ h1 k
      linarith
    let T : Set (Fin r → ℝ) := ⋂ k, {d | |d k| < η}
    have hT : IsOpen T := isOpen_iInter_of_finite fun k =>
      isOpen_lt (continuous_abs.comp (continuous_apply k)) continuous_const
    obtain ⟨V, hV, hVK⟩ := (continuousOn_iff'.1 (hcc.sub hcf)) T hT
    have hmemV : ∀ y ∈ K, y ∈ V ↔ ∀ k, |c y k - cf y k| < η := by
      intro y hy
      have h2 : y ∈ (c - cf) ⁻¹' T ∩ K ↔ y ∈ V ∩ K := by rw [hVK]
      simp only [Set.mem_inter_iff, Set.mem_preimage, T, Set.mem_iInter, Set.mem_ofPred_eq,
        Pi.sub_apply, hy, and_true] at h2
      exact h2.symm
    refine ⟨Z, (ψ '' (K \ V))ᶜ, ?_, ?_, hZS, c, fun y hy => ⟨(hcE y hy).symm, fun hyU => ?_⟩⟩
    · exact (((hK.diff hV).image_of_continuousOn (hψ.mono sdiff_subset)).isClosed).isOpen_compl
    · rintro ⟨y, ⟨hyK, hyV⟩, hyψ⟩
      have hyy := hψi hyK hy₀ hyψ
      subst hyy
      exact hyV ((hmemV y hyK).2 (fun k => by rw [hc₀, sub_self, abs_zero]; exact hη))
    · have hyV : y ∈ V := by
        by_contra h
        exact hyU ⟨y, ⟨hy, h⟩, rfl⟩
      exact (hmemV y hy).1 hyV
  choose Z U hUo hψU hZS c hc using hloc
  obtain ⟨t, χ, hχs, hχ0, -, hχU, -, -, hχ1⟩ := exists_finite_smoothPartition (I := I)
    (hK.image_of_continuousOn hψ) (U := fun j : K => U j.1 j.2) (fun j => hUo j.1 j.2) (by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hψU y hy⟩)
  obtain ⟨Y, hY⟩ := LevelField.exists_sum_smul t (fun j _ => hχs j) (fun j : K => Z j.1 j.2)
  refine ⟨Y, ?_, ?_⟩
  · intro z hz
    choose N hN hNZ using fun j : K => hZS j.1 j.2 z hz
    refine ⟨⋂ j ∈ t, N j, (Filter.biInter_finset_mem t).2 fun j _ => hN j, fun z' hz' => ?_⟩
    rw [hY, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [map_smul, hNZ j z' (mem_iInter₂.1 hz' j hj), smul_zero]
  · intro y hy
    have h1 : ∑ j ∈ t, χ j (ψ y) = 1 := hχ1.self_of_nhdsSet (ψ y) ⟨y, hy, rfl⟩
    refine ⟨∑ j ∈ t, χ j (ψ y) • c j.1 j.2 y, ?_, fun k => ?_⟩
    · rw [hY]
      simp only [frameVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul,
        mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hc j.1 j.2 y hy).1, frameVec]
      exact Finset.smul_sum (N := Fin n → ℝ)
    · have hk : (∑ j ∈ t, χ j (ψ y) • c j.1 j.2 y) k - cf y k =
          ∑ j ∈ t, χ j (ψ y) * (c j.1 j.2 y k - cf y k) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
          ← Finset.sum_mul, h1, one_mul]
      rw [hk]
      obtain ⟨j₀, hj₀t, hj₀⟩ : ∃ j ∈ t, 0 < χ j (ψ y) := by
        by_contra hne
        push Not at hne
        have : ∑ j ∈ t, χ j (ψ y) ≤ 0 := Finset.sum_nonpos hne
        linarith
      have hlt : ∀ j, χ j (ψ y) ≠ 0 → |c j.1 j.2 y k - cf y k| < η := by
        intro j hj
        have hmem : ψ y ∈ U j.1 j.2 := hχU j (subset_tsupport _ (Function.mem_support.2 hj))
        exact (hc j.1 j.2 y hy).2 hmem k
      calc |∑ j ∈ t, χ j (ψ y) * (c j.1 j.2 y k - cf y k)|
          ≤ ∑ j ∈ t, |χ j (ψ y) * (c j.1 j.2 y k - cf y k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ t, χ j (ψ y) * |c j.1 j.2 y k - cf y k| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hχ0 j (ψ y))]
        _ < ∑ j ∈ t, χ j (ψ y) * η := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j₀, hj₀t, ?_⟩
          · rcases eq_or_ne (χ j (ψ y)) 0 with h0 | h0
            · rw [h0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hlt j h0).le (hχ0 j (ψ y))
          · exact mul_lt_mul_of_pos_left (hlt j₀ hj₀.ne') hj₀
        _ = η := by rw [← Finset.sum_mul, h1, one_mul]

theorem exists_levelField_along_arc (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {s : ℕ} {γ : ℝ → M}
    (hγ : Continuous γ) {t₀ t₁ : ℝ} (hinj : InjOn γ (Icc t₀ t₁))
    (hreg : ∀ t ∈ Icc t₀ t₁, mfderiv I 𝓘(ℝ, ℝ) f (γ t) ≠ 0)
    {G : M → EuclideanSpace ℝ (Fin s)} {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Icc t₀ t₁, γ t ∈ O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O)
    (hsub : ∀ t ∈ Icc t₀ t₁, ∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I (γ t),
      mfderiv I 𝓘(ℝ, ℝ) f (γ t) v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) v = w)
    {e : ℝ → EuclideanSpace ℝ (Fin s)} (he : ContinuousOn e (Icc t₀ t₁)) {η : ℝ} (hη : 0 < η) :
    ∃ Z : LevelField I f, ∀ t ∈ Icc t₀ t₁,
      ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (Z.Y (γ t))) - e t‖ < η := by
  classical
  have hZex : ∀ t : Icc t₀ t₁, ∃ Z : LevelField I f,
      (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (Z.Y (γ t)) :
        EuclideanSpace ℝ (Fin s)) = e t := by
    intro t
    obtain ⟨v, hvf, hvG⟩ := hsub t t.2 (e t)
    obtain ⟨Z, hZ, -⟩ := exists_levelField_at (I := I) (f := f) hf (G := G) (O := O)
      (S := (∅ : Set M)) hO hG isClosed_empty (empty_subset O)
      (fun z hz => absurd hz (notMem_empty z)) (hreg t t.2) v hvf
      (fun h => absurd h (notMem_empty _))
    exact ⟨Z, by rw [hZ]; exact hvG⟩
  choose Z hZ using hZex
  have hG1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) 1 G O := hG.of_le (by simp)
  have hcont : ∀ i : Icc t₀ t₁, ContinuousOn (fun t' : ℝ =>
      ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t') ((Z i).Y (γ t'))) - e t'‖)
      (Icc t₀ t₁) := by
    intro i
    have h1 := continuousOn_mfderiv_apply (I := I) hO hG1
      (Y := (Z i).Y) (Z i).smooth.continuous.continuousOn
    have h2 : ContinuousOn (fun t' : ℝ =>
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t') ((Z i).Y (γ t')) :
          EuclideanSpace ℝ (Fin s))) (Icc t₀ t₁) :=
      h1.comp hγ.continuousOn (fun t' ht' => hγO t' ht')
    exact (h2.sub he).norm
  let C : Icc t₀ t₁ → Set ℝ := fun i => Icc t₀ t₁ ∩ (fun t' : ℝ =>
      ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t') ((Z i).Y (γ t'))) - e t'‖) ⁻¹'
        (Ici η)
  have hCc : ∀ i, IsCompact (C i) := fun i =>
    isCompact_Icc.of_isClosed_subset
      ((hcont i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  let V : Icc t₀ t₁ → Set M := fun i => (γ '' C i)ᶜ
  have hVo : ∀ i, IsOpen (V i) := fun i => ((hCc i).image hγ).isClosed.isOpen_compl
  have hV : ∀ i : Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁, γ t' ∈ V i →
      ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t') ((Z i).Y (γ t'))) - e t'‖ < η := by
    intro i t' ht' hV
    by_contra hlt
    exact hV ⟨t', ⟨ht', le_of_not_gt hlt⟩, rfl⟩
  have hKV : γ '' Icc t₀ t₁ ⊆ ⋃ i, V i := by
    rintro _ ⟨t, ht, rfl⟩
    refine mem_iUnion.2 ⟨⟨t, ht⟩, ?_⟩
    rintro ⟨c, ⟨hc, hcη⟩, hγc⟩
    have hct : c = t := hinj hc ht hγc
    subst hct
    have h0 := hZ ⟨c, ht⟩
    simp only [mem_preimage, mem_Ici] at hcη
    have h0' : (show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ c) ((Z ⟨c, ht⟩).Y (γ c))) = e c := h0
    change η ≤ ‖(show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ c) ((Z ⟨c, ht⟩).Y (γ c))) - e c‖ at hcη
    rw [h0', sub_self, norm_zero] at hcη
    linarith
  obtain ⟨T, χ, hχs, hχ0, -, hχV, -, -, hχ1⟩ :=
    exists_finite_smoothPartition (I := I) (isCompact_Icc.image hγ) hVo hKV
  obtain ⟨Y, hY⟩ := LevelField.exists_sum_smul T (fun i _ => hχs i) Z
  refine ⟨Y, fun t ht => ?_⟩
  have hsum1 : ∑ i ∈ T, χ i (γ t) = 1 := hχ1.self_of_nhdsSet (γ t) ⟨t, ht, rfl⟩
  have hexp : (show EuclideanSpace ℝ (Fin s) from
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (Y.Y (γ t))) - e t =
      ∑ i ∈ T, χ i (γ t) • ((show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) ((Z i).Y (γ t))) - e t) := by
    have halg : ∀ a : Icc t₀ t₁ → EuclideanSpace ℝ (Fin s),
        ∑ i ∈ T, χ i (γ t) • a i - e t = ∑ i ∈ T, χ i (γ t) • (a i - e t) := by
      intro a
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    rw [← halg (fun i => (show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) ((Z i).Y (γ t))))]
    rw [hY (γ t), map_sum]
    simp only [map_smul]
    rfl
  rw [hexp]
  refine lt_of_le_of_lt (norm_sum_le _ _) ?_
  have hterm : ∀ i ∈ T, ‖χ i (γ t) • ((show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) ((Z i).Y (γ t))) - e t)‖ ≤
        χ i (γ t) * η := by
    intro i _
    rw [norm_smul, Real.norm_of_nonneg (hχ0 i _)]
    rcases eq_or_lt_of_le (hχ0 i (γ t)) with h | h
    · rw [← h]; simp
    · refine mul_le_mul_of_nonneg_left (hV i t ht (hχV i ?_)).le h.le
      exact subset_tsupport _ (ne_of_gt h)
  have hpos : ∃ i ∈ T, 0 < χ i (γ t) := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have : ∑ i ∈ T, χ i (γ t) ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨i₀, hi₀, hi₀p⟩ := hpos
  have hlt : ∑ i ∈ T, ‖χ i (γ t) • ((show EuclideanSpace ℝ (Fin s) from
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) ((Z i).Y (γ t))) - e t)‖ <
        ∑ i ∈ T, χ i (γ t) * η := by
    refine Finset.sum_lt_sum hterm ⟨i₀, hi₀, ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (hχ0 i₀ _)]
    exact mul_lt_mul_of_pos_left (hV i₀ t ht (hχV i₀ (subset_tsupport _ (ne_of_gt hi₀p)))) hi₀p
  rwa [← Finset.sum_mul, hsum1, one_mul] at hlt

theorem exists_levelField_arc (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {s : ℕ} (hs : 2 ≤ s)
    {γ : ℝ → M} (hγ : Continuous γ) {t₀ t₁ δ : ℝ} (hδ : 0 < δ) (ht : t₀ + δ < t₁ - δ)
    (hinj : InjOn γ (Icc t₀ t₁)) (hreg : ∀ t ∈ Icc t₀ t₁, mfderiv I 𝓘(ℝ, ℝ) f (γ t) ≠ 0)
    {G : M → EuclideanSpace ℝ (Fin s)} {O : Set M} (hO : IsOpen O)
    (hγO : ∀ t ∈ Icc t₀ t₁, γ t ∈ O)
    (hG : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) ∞ G O)
    (hsub : ∀ t ∈ Icc t₀ t₁, ∀ w : EuclideanSpace ℝ (Fin s), ∃ v : TangentSpace I (γ t),
      mfderiv I 𝓘(ℝ, ℝ) f (γ t) v = 0 ∧ mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) v = w)
    (X₁ X₂ : LevelField I f)
    (hX₁ : ∀ t ∈ Icc t₀ (t₀ + δ),
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X₁.Y (γ t)) ≠ 0)
    (hX₂ : ∀ t ∈ Icc (t₁ - δ) t₁,
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X₂.Y (γ t)) ≠ 0) :
    ∃ X : LevelField I f,
      (∀ t ∈ Icc t₀ t₁, mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X.Y (γ t)) ≠ 0) ∧
      (∃ V₁ ∈ nhdsSet (γ '' Icc t₀ (t₀ + δ / 2)), ∀ x ∈ V₁, X.Y x = X₁.Y x) ∧
      ∃ V₂ ∈ nhdsSet (γ '' Icc (t₁ - δ / 2) t₁), ∀ x ∈ V₂, X.Y x = X₂.Y x := by
  classical
  set A : Set ℝ := Icc t₀ t₁ with hA
  have hG1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) 1 G O := hG.of_le (by simp)
  set e₁ : ℝ → EuclideanSpace ℝ (Fin s) := fun t =>
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X₁.Y (γ t)) : EuclideanSpace ℝ (Fin s))
    with he₁
  set e₂ : ℝ → EuclideanSpace ℝ (Fin s) := fun t =>
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) (X₂.Y (γ t)) : EuclideanSpace ℝ (Fin s))
    with he₂
  have hsub₁ : Icc t₀ (t₀ + δ) ⊆ A := Icc_subset_Icc le_rfl (by linarith)
  have hsub₂ : Icc (t₁ - δ) t₁ ⊆ A := Icc_subset_Icc (by linarith) le_rfl
  have he₁c : ContinuousOn e₁ (Icc t₀ (t₀ + δ)) := by
    have h := continuousOn_mfderiv_apply hO hG1 (Y := X₁.Y) X₁.smooth.continuous.continuousOn
    exact h.comp hγ.continuousOn (fun t ht => hγO t (hsub₁ ht))
  have he₂c : ContinuousOn e₂ (Icc (t₁ - δ) t₁) := by
    have h := continuousOn_mfderiv_apply hO hG1 (Y := X₂.Y) X₂.smooth.continuous.continuousOn
    exact h.comp hγ.continuousOn (fun t ht => hγO t (hsub₂ ht))
  obtain ⟨e, hec, hene, hee₁, hee₂⟩ :=
    exists_nonvanishing_path hs hδ ht he₁c he₂c hX₁ hX₂
  have hAne : A.Nonempty := ⟨t₀, le_rfl, by linarith⟩
  obtain ⟨tm, htm, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hAne (continuous_norm.comp_continuousOn hec)
  set μ : ℝ := ‖e tm‖ with hμ
  have hμpos : 0 < μ := norm_pos_iff.mpr (hene tm htm)
  have hμle : ∀ t ∈ A, μ ≤ ‖e t‖ := fun t ht => hmin ht
  obtain ⟨Z, hZ⟩ := exists_levelField_along_arc hf hγ hinj hreg hO hγO hG hsub hec hμpos
  set K₁ : Set M := γ '' Icc t₀ (t₀ + δ / 2) with hK₁
  set K₂ : Set M := γ '' Icc (t₁ - δ / 2) t₁ with hK₂
  set L₁ : Set M := γ '' Icc (t₀ + 3 * δ / 4) t₁ with hL₁
  set L₂ : Set M := γ '' Icc t₀ (t₁ - 3 * δ / 4) with hL₂
  have hK₁c : IsCompact K₁ := isCompact_Icc.image hγ
  have hK₂c : IsCompact K₂ := isCompact_Icc.image hγ
  have hL₁c : IsCompact L₁ := isCompact_Icc.image hγ
  have hL₂c : IsCompact L₂ := isCompact_Icc.image hγ
  have hdisj₁ : Disjoint K₁ L₁ := by
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hinj (show b ∈ A from ⟨by linarith [hb.1], hb.2⟩)
      (show a ∈ A from ⟨ha.1, by linarith [ha.2]⟩) hab
    linarith [ha.2, hb.1]
  have hdisj₂ : Disjoint K₂ L₂ := by
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have := hinj (show b ∈ A from ⟨hb.1, by linarith [hb.2]⟩)
      (show a ∈ A from ⟨by linarith [ha.1], ha.2⟩) hab
    linarith [ha.1, hb.2]
  have hK₂L₁ : K₂ ⊆ L₁ := image_mono (Icc_subset_Icc (by linarith) le_rfl)
  obtain ⟨U₁, U₁', hU₁o, hU₁'o, hKU₁, hLU₁', hUU₁⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK₁c hL₁c hdisj₁
  obtain ⟨U₂, U₂', hU₂o, hU₂'o, hKU₂, hLU₂', hUU₂⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK₂c hL₂c hdisj₂
  set W₁ : Set M := U₁ with hW₁
  set W₂ : Set M := U₂ ∩ U₁' with hW₂
  have hW₁o : IsOpen W₁ := hU₁o
  have hW₂o : IsOpen W₂ := hU₂o.inter hU₁'o
  have hKW₁ : K₁ ⊆ W₁ := hKU₁
  have hKW₂ : K₂ ⊆ W₂ := subset_inter hKU₂ (hK₂L₁.trans hLU₁')
  have hWW : ∀ x, x ∈ W₁ → x ∉ W₂ := fun x h1 h2 =>
    Set.disjoint_left.mp hUU₁ h1 h2.2
  have hW₁A : ∀ t ∈ A, γ t ∈ W₁ → t ∈ Icc t₀ (t₀ + δ) := by
    intro t ht hγt
    refine ⟨ht.1, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hL : γ t ∈ L₁ := ⟨t, ⟨by linarith, ht.2⟩, rfl⟩
    exact Set.disjoint_left.mp hUU₁ hγt (hLU₁' hL)
  have hW₂A : ∀ t ∈ A, γ t ∈ W₂ → t ∈ Icc (t₁ - δ) t₁ := by
    intro t ht hγt
    refine ⟨?_, ht.2⟩
    by_contra hlt
    rw [not_le] at hlt
    have hL : γ t ∈ L₂ := ⟨t, ⟨ht.1, by linarith⟩, rfl⟩
    exact Set.disjoint_left.mp hUU₂ hγt.1 (hLU₂' hL)
  have hbump : ∀ (K W : Set M), IsCompact K → IsOpen W → K ⊆ W →
      ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧
        (∀ x, x ∉ W → χ x = 0) ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1 := by
    intro K W hK hW hKW
    obtain ⟨t, χ', hχs, hχn, -, hχW, -, hχ1, hχK⟩ :=
      exists_finite_smoothPartition (I := I) (ι := Unit) hK (U := fun _ => W) (fun _ => hW)
        (fun x hx => mem_iUnion.2 ⟨(), hKW hx⟩)
    refine ⟨fun x => ∑ i ∈ t, χ' i x, contMDiff_finsetSum fun i _ => hχs i,
      fun x => Finset.sum_nonneg fun i _ => hχn i x, hχ1, ?_, hχK⟩
    intro x hx
    refine Finset.sum_eq_zero fun i _ => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx (hχW i h)
  obtain ⟨χ₁, hχ₁s, hχ₁n, hχ₁1, hχ₁W, hχ₁K⟩ := hbump K₁ W₁ hK₁c hW₁o hKW₁
  obtain ⟨χ₂, hχ₂s, hχ₂n, hχ₂1, hχ₂W, hχ₂K⟩ := hbump K₂ W₂ hK₂c hW₂o hKW₂
  obtain ⟨X, hX⟩ := LevelField.exists_sum_smul (Finset.univ : Finset (Fin 3))
    (χ := ![χ₁, χ₂, fun x => 1 - χ₁ x - χ₂ x]) (by
      intro i _
      fin_cases i
      · exact hχ₁s
      · exact hχ₂s
      · exact (contMDiff_const.sub hχ₁s).sub hχ₂s) ![X₁, X₂, Z]
  have hXe : ∀ x, X.Y x = χ₁ x • X₁.Y x + χ₂ x • X₂.Y x + (1 - χ₁ x - χ₂ x) • Z.Y x := by
    intro x
    rw [hX x, Fin.sum_univ_three]
    rfl
  refine ⟨X, ?_, ?_, ?_⟩
  · intro t ht
    set L := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin s)) G (γ t) with hL
    set a := χ₁ (γ t)
    set b := χ₂ (γ t)
    set w : EuclideanSpace ℝ (Fin s) := L (Z.Y (γ t)) with hw
    have hv : (L (X.Y (γ t)) : EuclideanSpace ℝ (Fin s)) = a • e t + b • e t + (1 - a - b) • w := by
      rw [hXe, map_add, map_add, map_smul, map_smul, map_smul]
      have h1 : a • (L (X₁.Y (γ t)) : EuclideanSpace ℝ (Fin s)) = a • e t := by
        by_cases ha : a = 0
        · rw [ha, zero_smul, zero_smul]
          rfl
        · have hmem : γ t ∈ W₁ := by
            by_contra hn
            exact ha (hχ₁W _ hn)
          rw [hee₁ (hW₁A t ht hmem)]
          rfl
      have h2 : b • (L (X₂.Y (γ t)) : EuclideanSpace ℝ (Fin s)) = b • e t := by
        by_cases hb : b = 0
        · rw [hb, zero_smul, zero_smul]
          rfl
        · have hmem : γ t ∈ W₂ := by
            by_contra hn
            exact hb (hχ₂W _ hn)
          rw [hee₂ (hW₂A t ht hmem)]
          rfl
      rw [← h1, ← h2]
      rfl
    have hab : a = 0 ∨ b = 0 := by
      by_cases ha : a = 0
      · exact Or.inl ha
      · right
        have hmem : γ t ∈ W₁ := by
          by_contra hn
          exact ha (hχ₁W _ hn)
        exact hχ₂W _ (hWW _ hmem)
    have ha0 : 0 ≤ a := hχ₁n _
    have hb0 : 0 ≤ b := hχ₂n _
    have ha1 : a ≤ 1 := hχ₁1 _
    have hb1 : b ≤ 1 := hχ₂1 _
    have hc0 : 0 ≤ 1 - a - b := by rcases hab with h | h <;> rw [h] <;> linarith
    have hc1 : 1 - a - b ≤ 1 := by linarith
    have hZt : ‖w - e t‖ < μ := hZ t ht
    have hdiff : (a • e t + b • e t + (1 - a - b) • w) - e t = (1 - a - b) • (w - e t) := by
      rw [smul_sub]
      module
    have hnorm : ‖(a • e t + b • e t + (1 - a - b) • w) - e t‖ < ‖e t‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hc0]
      calc (1 - a - b) * ‖w - e t‖ ≤ 1 * ‖w - e t‖ :=
            mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
        _ = ‖w - e t‖ := one_mul _
        _ < μ := hZt
        _ ≤ ‖e t‖ := hμle t ht
    intro h0
    change (L (X.Y (γ t)) : EuclideanSpace ℝ (Fin s)) = 0 at h0
    rw [hv] at h0
    rw [h0] at hnorm
    have h' : ‖(0 : EuclideanSpace ℝ (Fin s)) - e t‖ < ‖e t‖ := hnorm
    rw [zero_sub, norm_neg] at h'
    exact lt_irrefl _ h'
  · refine ⟨{x | χ₁ x = 1} ∩ W₁, Filter.inter_mem hχ₁K (hW₁o.mem_nhdsSet.2 hKW₁), ?_⟩
    rintro x ⟨hx1, hxW⟩
    have hx2 : χ₂ x = 0 := hχ₂W _ (hWW _ hxW)
    change χ₁ x = 1 at hx1
    rw [hXe, hx1, hx2]
    simp
  · refine ⟨{x | χ₂ x = 1} ∩ W₂, Filter.inter_mem hχ₂K (hW₂o.mem_nhdsSet.2 hKW₂), ?_⟩
    rintro x ⟨hx1, hxW⟩
    have hx2 : χ₁ x = 0 := hχ₁W _ (fun h => hWW _ h hxW)
    change χ₂ x = 1 at hx1
    rw [hXe, hx1, hx2]
    simp

end DifferentialGeometry.Topology
end
