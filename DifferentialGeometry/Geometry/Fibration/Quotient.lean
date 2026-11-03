module

public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.OpenCodRestrict
public import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Product
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Fibration

variable {EB HB EF HF EM HM EC HC : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EF] [NormedSpace ℝ EF] [TopologicalSpace HF]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IP : ModelWithCorners ℝ EB HB} {IF : ModelWithCorners ℝ EF HF}
  {IM : ModelWithCorners ℝ EM HM} {IC : ModelWithCorners ℝ EC HC}
  {B F M C : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IP ∞ B]
  [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [TopologicalSpace C] [ChartedSpace HC C] [IsManifold IC ∞ C]

omit [IsManifold IP ∞ B] [IsManifold IF ∞ F] [IsManifold IM ∞ M] [IsManifold IC ∞ C] in
theorem exists_fibreBundle_of_freeInvolution
    (sigma : B ≃ B) (alpha : F ≃ F) (p : B → M) (q : B × F → C) (P : C → M)
    (hp : IsLocalDiffeomorph IP IM ∞ p) (hps : Function.Surjective p)
    (hp_fib : ∀ x y, p x = p y ↔ y = x ∨ y = sigma x)
    (hq : IsLocalDiffeomorph (IP.prod IF) IC ∞ q) (hqs : Function.Surjective q)
    (hq_fib : ∀ x y, q x = q y ↔ y = x ∨ y = (sigma x.1, alpha x.2))
    (hP : ∀ x : B × F, P (q x) = p x.1) (hPcont : Continuous P) (hfree : ∀ x, sigma x ≠ x) (b : M) :
    ∃ V : TopologicalSpace.Opens M, b ∈ V ∧
      ∃ e : ↥(TopologicalSpace.Opens.comap (⟨P, hPcont⟩ : C(C, M)) V) ≃ₘ⟮IC, IM.prod IF⟯ (V × F),
        ∀ x, (e x).1.val = P x.val := by
  obtain ⟨a, ha⟩ := hps b
  let hπ := hp a
  let V : TopologicalSpace.Opens M := ⟨hπ.localInverse.source, hπ.localInverse.open_source⟩
  have hb : b ∈ V := ha ▸ hπ.localInverse_mem_source
  let α : V → B := fun v => hπ.localInverse v.val
  have hα : IsLocalDiffeomorph IM IP ∞ α :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open V
      (fun v => hπ.localInverse.isLocalDiffeomorphAt _ _ ∞ v.property)
  have hαbase (v : V) : p (α v) = v.val :=
    hπ.localInverse_right_inv v.property
  let W := TopologicalSpace.Opens.comap (⟨P, hPcont⟩ : C(C, M)) V
  let f : V × F → C := fun r => q (α r.1, r.2)
  have hf : IsLocalDiffeomorph (IM.prod IF) IC ∞ f :=
    DifferentialGeometry.isLocalDiffeomorph_comp hq
      (hα.prodMap (Diffeomorph.refl IF F ∞).isLocalDiffeomorph)
  have hfP (q : V × F) : P (f q) = q.1.val :=
    (hP (α q.1, q.2)).trans (hαbase q.1)
  have hfW (q : V × F) : f q ∈ W := by
    change P (f q) ∈ V
    rw [hfP q]
    exact q.1.property
  let E : V × F → W := fun q => ⟨f q, hfW q⟩
  have hE : IsLocalDiffeomorph (IM.prod IF) IC ∞ E := by
    intro q
    exact DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict hfW (hf q)
  have hsigp (x : B) : p (sigma x) = p x :=
    ((hp_fib x (sigma x)).mpr (Or.inr rfl)).symm
  have hsigma (x : B) : sigma (sigma x) = x := by
    rcases (hp_fib (sigma x) x).mp (hsigp x) with h | h
    · exact False.elim (hfree x h.symm)
    · exact h.symm
  have hEinj : Function.Injective E := by
    intro q0 r0 he
    have hc : q (α q0.1, q0.2) = q (α r0.1, r0.2) :=
      congrArg (fun w : W => w.val) he
    rcases (hq_fib (α q0.1, q0.2) (α r0.1, r0.2)).mp hc with hs | hs
    · have hsbase : α r0.1 = α q0.1 :=
        congrArg (fun p : B × F => p.1) hs
      apply Prod.ext
      · apply Subtype.ext
        exact (hαbase q0.1).symm.trans
          ((congrArg p hsbase.symm).trans (hαbase r0.1))
      · exact (congrArg (fun p : B × F => p.2) hs).symm
    · have hsbase : α r0.1 = sigma (α q0.1) :=
        congrArg (fun p : B × F => p.1) hs
      have hqr : r0.1 = q0.1 := by
        apply Subtype.ext
        exact (hαbase r0.1).symm.trans
          ((congrArg p hsbase).trans ((hsigp (α q0.1)).trans (hαbase q0.1)))
      have hfix : sigma (α q0.1) = α q0.1 :=
        hsbase.symm.trans (congrArg α hqr)
      exact False.elim (hfree (α q0.1) hfix)
  have hEsurj : Function.Surjective E := by
    intro w
    obtain ⟨x, hx⟩ := hqs w.val
    have hpb : p x.1 ∈ V := by
      rw [← hP x, hx]
      exact w.property
    let v : V := ⟨p x.1, hpb⟩
    have hπeq : p x.1 = p (α v) := (hαbase v).symm
    rcases (hp_fib x.1 (α v)).mp hπeq with hs | hs
    · refine ⟨(v, x.2), ?_⟩
      apply Subtype.ext
      change q (α v, x.2) = w.val
      rw [hs]
      exact hx
    · refine ⟨(v, alpha.symm x.2), ?_⟩
      apply Subtype.ext
      change q (α v, alpha.symm x.2) = w.val
      have hqeq : q (α v, alpha.symm x.2) = q x := by
        apply (hq_fib (α v, alpha.symm x.2) x).mpr
        have hs' : sigma (α v) = x.1 := (congrArg sigma hs).trans (hsigma x.1)
        exact Or.inr (Prod.ext hs'.symm (by simp))
      rw [hqeq, hx]
  let D := hE.diffeomorphOfBijective ⟨hEinj, hEsurj⟩
  refine ⟨V, hb, D.symm, ?_⟩
  intro x
  exact (hfP (D.symm x)).symm.trans
    (congrArg P (congrArg (fun w : W => w.val) (D.apply_symm_apply x)))

end DifferentialGeometry.Geometry.Fibration
