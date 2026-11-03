module

public import DifferentialGeometry.Topology.Ehresmann.LocalTriviality

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

variable {EX HX X EB HB B EC EY HY Y : Type*}
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [IX.Boundaryless]
  [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X] [T2Space X] [SigmaCompactSpace X]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} [IB.Boundaryless]
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  [TopologicalSpace Y] [ChartedSpace HY Y]

private theorem exists_contMDiffOn_localSection_of_isProperMap
    {f : X → B} (hf : ContMDiff IX IB ∞ f) (hproper : IsProperMap f)
    (hsub : ∀ x, Function.Surjective (mfderiv IX IB f x)) (x₀ : X) :
    ∃ Q : TopologicalSpace.Opens B, f x₀ ∈ Q ∧ ∃ s : B → X,
      ContMDiffOn IB IX ∞ s Q ∧ s (f x₀) = x₀ ∧ ∀ b ∈ Q, f (s b) = b := by
  classical
  let Kf := Fin (Module.finrank ℝ EX - Module.finrank ℝ EB) → ℝ
  let _ := regularFiberChartedSpace (I := IX) (J := IB) f (f x₀) hf
    (fun x _ => hsub x)
  obtain ⟨Q, hQ, Θ, hfΘ, hxΘ⟩ :=
    DifferentialGeometry.Topology.Ehresmann.ehresmann_local_triviality
      (I := IX) (J := IB) f hf hproper hsub (f x₀)
  let xf : {x : X // f x = f x₀} := ⟨x₀, rfl⟩
  let U : TopologicalSpace.Opens X :=
    ⟨f ⁻¹' Q, Q.isOpen.preimage hf.continuous⟩
  let s : B → X := fun b => if hb : b ∈ Q then (Θ (xf, ⟨b, hb⟩)).1 else x₀
  have hformula : ContMDiff IB IX ∞ (fun b : Q => (Θ (xf, b)).1) := by
    have hpair : ContMDiff IB (𝓘(ℝ, Kf).prod IB) ∞ (Prod.mk xf) :=
      contMDiff_const.prodMk (contMDiff_id (I := IB) (M := Q))
    have hΘ : ContMDiff (𝓘(ℝ, Kf).prod IB) IX ∞
        (fun p : {x : X // f x = f x₀} × Q => (Θ p).1) :=
      (contMDiff_subtype_val (I := IX) (U := U) (n := ∞)).comp Θ.contMDiff
    exact hΘ.comp hpair
  have hs : ContMDiffOn IB IX ∞ s Q := by
    intro b hb
    have hb' : ContMDiffAt IB IX ∞ (fun b : Q => (Θ (xf, b)).1) ⟨b, hb⟩ := hformula _
    have hb'' : ContMDiffAt IB IX ∞ s b := by
      refine (contMDiffAt_subtype_iff (I := IB) (I' := IX) (U := Q) (f := s)
        (x := ⟨b, hb⟩)).mp ?_
      convert hb' using 1
      ext x
      simp [s, x.2]
    exact hb''.contMDiffWithinAt
  refine ⟨Q, hQ, s, hs, ?_, ?_⟩
  · change (if h : f x₀ ∈ Q then (Θ (xf, ⟨f x₀, h⟩)).1 else x₀) = x₀
    rw [dite_eq_left hQ]
    exact hxΘ xf
  · intro b hb
    change f (if h : b ∈ Q then (Θ (xf, ⟨b, h⟩)).1 else x₀) = b
    rw [dite_eq_left hb]
    exact hfΘ (xf, ⟨b, hb⟩)

theorem exists_contMDiffOn_descend_of_isProperMap
    {f : X → B} (hf : ContMDiff IX IB ∞ f) (hproper : IsProperMap f)
    (hsub : ∀ x, Function.Surjective (mfderiv IX IB f x))
    {g : X → Y} (hg : ContMDiff IX IY ∞ g)
    (hconst : ∀ x y, f x = f y → g x = g y) (x₀ : X) :
    ∃ V : TopologicalSpace.Opens B, f x₀ ∈ V ∧ ∃ gb : B → Y,
      ContMDiffOn IB IY ∞ gb V ∧ ∀ x, f x ∈ V → g x = gb (f x) := by
  obtain ⟨Q, hQ, s, hs, -, hfs⟩ :=
    exists_contMDiffOn_localSection_of_isProperMap hf hproper hsub x₀
  refine ⟨Q, hQ, fun b => g (s b), hg.comp_contMDiffOn hs, ?_⟩
  intro x hx
  exact hconst x (s (f x)) (hfs (f x) hx).symm

theorem exists_contMDiffOn_descend_of_isProperMap_of_contMDiffOn
    {f : X → B} (hf : ContMDiff IX IB ∞ f) (hproper : IsProperMap f)
    (hsub : ∀ x, Function.Surjective (mfderiv IX IB f x))
    (x₀ : X) {S : Set X} (hS : IsOpen S) (hx₀S : x₀ ∈ S)
    {g : X → Y} (hg : ContMDiffOn IX IY ∞ g S)
    (hconst : ∀ x y, f x = f y → x ∈ S → y ∈ S → g x = g y) :
    ∃ V : TopologicalSpace.Opens B, f x₀ ∈ V ∧ ∃ gb : B → Y,
      ContMDiffOn IB IY ∞ gb V ∧ ∀ x, f x ∈ V → x ∈ S → g x = gb (f x) := by
  classical
  obtain ⟨Q, hQ, s, hs, hs₀, hfs⟩ :=
    exists_contMDiffOn_localSection_of_isProperMap hf hproper hsub x₀
  have hcont : ContinuousAt s (f x₀) :=
    hs.continuousOn.continuousAt (Q.isOpen.mem_nhds hQ)
  have hpre : s ⁻¹' S ∈ 𝓝 (f x₀) :=
    hcont.preimage_mem_nhds (hS.mem_nhds (by rw [hs₀]; exact hx₀S))
  obtain ⟨U, hUS, hUo, hxU⟩ := mem_nhds_iff.mp hpre
  let V : TopologicalSpace.Opens B := Q ⊓ ⟨U, hUo⟩
  have hxV : f x₀ ∈ V := ⟨hQ, hxU⟩
  have hVQ : (V : Set B) ⊆ Q := inter_subset_left
  have hVS : ∀ b ∈ V, s b ∈ S := fun b hb => hUS hb.2
  have hgs : ContMDiffOn IB IY ∞ (fun b => g (s b)) V :=
    hg.comp (hs.mono hVQ) (fun b hb => hVS b hb)
  have hgb : ContMDiffOn IB IY ∞
      (fun b => if hb : s b ∈ S then g (s b) else g x₀) V := by
    refine hgs.congr ?_
    intro b hb
    rw [dite_eq_left (hVS b hb)]
  refine ⟨V, hxV, _, hgb, ?_⟩
  intro x hx hxS
  have hfx : f (s (f x)) = f x := hfs (f x) (hVQ hx)
  have hsxS : s (f x) ∈ S := hVS (f x) hx
  have hEq : g x = g (s (f x)) := hconst x (s (f x)) hfx.symm hxS hsxS
  rw [hEq]
  rw [show (if hb : s (f x) ∈ S then g (s (f x)) else g x₀) = g (s (f x))
    from dite_eq_left hsxS]

omit [FiniteDimensional ℝ EX] [IX.Boundaryless] [IsManifold IX ∞ X] [T2Space X]
  [SigmaCompactSpace X] in
theorem contMDiffAt_comp_of_contDiffOn
    {q : X → EC} {hh : EC → ℝ} {N : Set EC} {x : X}
    (hq : ContMDiffAt IX 𝓘(ℝ, EC) ∞ q x)
    (hhN : ContDiffOn ℝ ∞ hh N) (hN : IsOpen N) (hxN : q x ∈ N) :
    ContMDiffAt IX 𝓘(ℝ, ℝ) ∞ (fun y => hh (q y)) x :=
  ((hhN.contDiffAt (hN.mem_nhds hxN)).contMDiffAt).comp x hq

omit [FiniteDimensional ℝ EX] [IX.Boundaryless] [IsManifold IX ∞ X] [T2Space X]
  [SigmaCompactSpace X] in
theorem mfderiv_comp_of_contDiffOn
    {q : X → EC} {hh : EC → ℝ} {N : Set EC} {F : X → ℝ} {x : X}
    (hq : ContMDiffAt IX 𝓘(ℝ, EC) ∞ q x)
    (hhN : ContDiffOn ℝ ∞ hh N) (hN : IsOpen N) (hxN : q x ∈ N)
    (hF : ∀ y, F y = hh (q y)) :
    mfderiv IX 𝓘(ℝ, ℝ) F x =
      (mfderiv 𝓘(ℝ, EC) 𝓘(ℝ, ℝ) hh (q x)).comp
        (mfderiv IX 𝓘(ℝ, EC) q x) := by
  have hh_at : ContMDiffAt 𝓘(ℝ, EC) 𝓘(ℝ, ℝ) ∞ hh (q x) :=
    (hhN.contDiffAt (hN.mem_nhds hxN)).contMDiffAt
  rw [show F = fun y => hh (q y) from funext hF]
  exact mfderiv_comp x (hh_at.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ EX] [FiniteDimensional ℝ EB] [IX.Boundaryless]
  [IsManifold IX ∞ X] [T2Space X] [SigmaCompactSpace X] [IB.Boundaryless]
  [IsManifold IB ∞ B] [T2Space B] in
theorem mfderiv_comp_eq_comp_of_comp
    {q : X → B} {e : B → EC} {hh : EC → ℝ} {N : Set EC} {F : X → ℝ} {x : X}
    (hq : ContMDiffAt IX IB ∞ q x)
    (he : ContMDiffAt IB 𝓘(ℝ, EC) ∞ e (q x))
    (hhN : ContDiffOn ℝ ∞ hh N) (hN : IsOpen N) (hxN : e (q x) ∈ N)
    (hF : ∀ y, F y = hh (e (q y))) :
    mfderiv IX 𝓘(ℝ, ℝ) F x =
      (mfderiv IB 𝓘(ℝ, ℝ) (fun b => hh (e b)) (q x)).comp
        (mfderiv IX IB q x) := by
  have hh_at : ContMDiffAt 𝓘(ℝ, EC) 𝓘(ℝ, ℝ) ∞ hh (e (q x)) :=
    (hhN.contDiffAt (hN.mem_nhds hxN)).contMDiffAt
  have hq' : ContMDiffAt IX 𝓘(ℝ, EC) ∞ (e ∘ q) x := he.comp x hq
  have h1 := mfderiv_comp_of_contDiffOn (q := e ∘ q) (x := x) hq' hhN hN hxN
    (F := F) (by simpa [Function.comp_def] using hF)
  rw [h1]
  change (mfderiv 𝓘(ℝ, EC) 𝓘(ℝ, ℝ) hh (e (q x))).comp
      (mfderiv IX 𝓘(ℝ, EC) (e ∘ q) x) =
    (mfderiv IB 𝓘(ℝ, ℝ) (hh ∘ e) (q x)).comp (mfderiv IX IB q x)
  rw [mfderiv_comp (q x) (hh_at.mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))]
  rw [mfderiv_comp x (he.mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))]
  exact ContinuousLinearMap.comp_assoc _ _ _

end DifferentialGeometry.Topology.Manifold
