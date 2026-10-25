import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring
import DifferentialGeometry.Geometry.Metric.Duality
import DifferentialGeometry.Geometry.Metric.OrthonormalFrame.Parseval
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.Tensor02
import DifferentialGeometry.Geometry.TensorField.SlotSubstitution
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.OrthonormalFrame.TensorRS
import DifferentialGeometry.Analysis.InnerProductSpace.TensorProduct

open DifferentialGeometry.Analysis.InnerProductSpace
open DifferentialGeometry.TensorMetric
  (coframeS coframeS_apply fiberNormSqComponent riemannianFiberNormSq
    riemannianFiberNormSq_eq_sum_component_sq_of_basis tensorInnerPointwise
    tensorInnerPointwise_eq_sum_componentS_mul)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.TensorMetric.multilinear_slot_pairing_le
    (g₀ : SmoothRiemannianMetric I M) (x : M) {r : ℕ} (j : Fin r)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hadj : ∀ a b : TangentSpace I x, g₀.inner x (Λ a) b = g₀.inner x a (Λ b))
    {κ : ℝ}
    (hbound : ∀ v : TangentSpace I x, g₀.inner x (Λ v) v ≤ κ * g₀.inner x v v)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (horth : ∀ i k, g₀.inner x (e i) (e k) = if i = k then (1 : ℝ) else 0)
    (Wm : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ TangentSpace I x) ℝ)
    (z : Fin r → TangentSpace I x) :
    (∑ a : Fin (Module.finrank ℝ E),
        Wm (Function.update z j (e a)) *
          Wm (Function.update z j (Λ (e a))))
      ≤ κ * ∑ a : Fin (Module.finrank ℝ E),
          Wm (Function.update z j (e a)) ^ 2 :=
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) :=
    g₀.toRiemannianMetric.toCore x
  let hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g₀.toRiemannianMetric.continuousAt x
  let hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g₀.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  letI : NormedAddCommGroup (TangentSpace I x) := nag
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  letI : InnerProductSpace ℝ (TangentSpace I x) := ips
  by
    classical
    have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g₀.inner x u v :=
        fun u v => rfl
    have hadj' : ∀ a b : TangentSpace I x, ⟪Λ a, b⟫ = ⟪a, Λ b⟫ := by
      intro a b
      rw [hinner_eq, hinner_eq]
      exact hadj a b
    have hbound' : ∀ v : TangentSpace I x, ⟪Λ v, v⟫ ≤ κ * ⟪v, v⟫ := by
      intro v
      rw [hinner_eq, hinner_eq]
      exact hbound v
    have hONe : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro i k
      rw [hinner_eq (e i) (e k), horth i k]
    have hli : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hcsum a
      have h : g₀.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e a) = 0 := by
        simpa using congrArg (fun v => g₀.inner x v (e a)) hcsum
      have hsum : (∑ i : Fin (Module.finrank ℝ E),
          c i * g₀.inner x (e i) (e a)) = c a := by
        rw [Finset.sum_eq_single a]
        · rw [horth a a, ite_eq_left rfl, mul_one]
        · intro i _ hia
          rw [horth i a, ite_eq_right hia, mul_zero]
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      have hcalc : g₀.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e a) =
          c a := by
        calc
          g₀.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e a)
              = ∑ i : Fin (Module.finrank ℝ E),
                  c i * g₀.inner x (e i) (e a) := by
                simp [map_sum, map_smul]
          _ = c a := hsum
      rw [hcalc] at h
      exact h
    have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
        Module.finrank ℝ (TangentSpace I x) := by
      rw [Fintype.card_fin]
      rfl
    let bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
      basisOfLinearIndependentOfCardEqFinrank' e hli hcard
    have hbse : ∀ i, bse i = e i := by
      intro i
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e hli hcard) i
    have hbse_fun : (⇑bse : Fin (Module.finrank ℝ E) → TangentSpace I x) = e :=
      funext hbse
    have hONb : Orthonormal ℝ bse := by
      rw [hbse_fun]
      exact hONe
    let ob : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
      bse.toOrthonormalBasis hONb
    have hob : ∀ i, ob i = e i := by
      intro i
      rw [Module.Basis.coe_toOrthonormalBasis bse hONb]
      exact hbse i
    have h := tensorInner_slotMap_le Λ hadj' hbound' Wm j ob z
    have hL : (∑ a : Fin (Module.finrank ℝ E),
        Wm (Function.update z j (ob a)) *
          Wm (Function.update z j (Λ (ob a)))) =
        ∑ a : Fin (Module.finrank ℝ E),
          Wm (Function.update z j (e a)) *
            Wm (Function.update z j (Λ (e a))) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hob a]
    have hR : (∑ a : Fin (Module.finrank ℝ E),
        Wm (Function.update z j (ob a)) ^ 2) =
        ∑ a : Fin (Module.finrank ℝ E),
          Wm (Function.update z j (e a)) ^ 2 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hob a]
    simpa only [hL, hR] using h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private theorem slotFib_eval_at (r : ℕ) (j : Fin r) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (A : Tensor0SSpace r I x) (v : Fin r → TangentSpace I x) :
    (slotInsertEndoFib r j x Λ A) v = A (Function.update v j (Λ (v j))) := by
  exact slotInsertEndoFib_apply_natural (I := I) (M := M) r j x Λ A v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
private theorem inner_slotAt_le
    (g₀ : SmoothRiemannianMetric I M) (r : ℕ) (j : Fin r) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hadj : ∀ a b : TangentSpace I x, g₀.inner x (Λ a) b = g₀.inner x a (Λ b))
    {κ : ℝ}
    (hbound : ∀ v : TangentSpace I x, g₀.inner x (Λ v) v ≤ κ * g₀.inner x v v)
    (W : TensorRSSpace 0 r I x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hbse : ∀ i, bse i = e i)
    (horth : ∀ a b, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    tensorInnerPointwise g₀ 0 r x
        (TensorRSSpace.toModel W)
        (TensorRSSpace.toModel
          (show TensorRSSpace 0 r I x from
            TensorRSSpace.ofCLM ((slotInsertEndoFib r j x Λ).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W))))
      ≤ κ * tensorInnerPointwise g₀ 0 r x
          (TensorRSSpace.toModel W) (TensorRSSpace.toModel W) := by
  classical
  set slotW : TensorRSSpace 0 r I x :=
    TensorRSSpace.ofCLM ((slotInsertEndoFib r j x Λ).comp
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W)) with hslotW
  set Wm : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ TangentSpace I x) ℝ :=
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W)
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun k ↦ g₀.inner x (e ((Fin.elim0 : Fin 0 → Fin (Module.finrank ℝ E)) k)))))
      with hWm
  have hcompW : ∀ (K : Fin 0 → Fin (Module.finrank ℝ E))
      (J : Fin r → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 r W
          (Module.finrank ℝ E) e K J = Wm (fun k ↦ e (J k)) := by
    intro K J
    rw [hWm]
    rfl
  have hcompSlot : ∀ (K : Fin 0 → Fin (Module.finrank ℝ E))
      (J : Fin r → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 r slotW
          (Module.finrank ℝ E) e K J =
        Wm (Function.update (fun k ↦ e (J k)) j (Λ (e (J j)))) := by
    intro K J
    rw [hWm, hslotW]
    rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 0 r
          (TensorRSSpace.ofCLM ((slotInsertEndoFib r j x Λ).comp
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W)))
          (Module.finrank ℝ E) e K J =
        (slotInsertEndoFib r j x Λ
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W)
            ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
              (fun k ↦ g₀.inner x (e (K k)))))) (fun k ↦ e (J k)) from rfl,
      slotFib_eval_at]
    rfl
  rw [tensorInnerPointwise_eq_sum_componentS_mul (I := I) (M := M) g₀ 0 r x
    e bse rfl hbse horth W slotW]
  rw [tensorInnerPointwise_eq_sum_componentS_mul (I := I) (M := M) g₀ 0 r x
    e bse rfl hbse horth W W]
  have hKcollapse : ∀ (F : (Fin 0 → Fin (Module.finrank ℝ E)) → ℝ),
      (∑ K : Fin 0 → Fin (Module.finrank ℝ E), F K) = F Fin.elim0 := by
    intro F
    rw [Finset.sum_eq_single Fin.elim0]
    · intro b _ hb
      exact absurd (Subsingleton.elim b Fin.elim0) hb
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hKcollapse, hKcollapse]
  have hLHS : ∀ J : Fin r → Fin (Module.finrank ℝ E),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 r W
          (Module.finrank ℝ E) e Fin.elim0 J *
        fiberNormSqComponent (I := I) (M := M) g₀ x 0 r slotW
          (Module.finrank ℝ E) e Fin.elim0 J =
        Wm (fun k ↦ e (J k)) *
          Wm (Function.update (fun k ↦ e (J k)) j (Λ (e (J j)))) := by
    intro J
    rw [hcompW, hcompSlot]
  have hRHS : ∀ J : Fin r → Fin (Module.finrank ℝ E),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 r W
          (Module.finrank ℝ E) e Fin.elim0 J *
        fiberNormSqComponent (I := I) (M := M) g₀ x 0 r W
          (Module.finrank ℝ E) e Fin.elim0 J = Wm (fun k ↦ e (J k)) ^ 2 := by
    intro J
    rw [hcompW]
    ring
  rw [Finset.sum_congr rfl (fun J _ ↦ hLHS J),
    Finset.sum_congr rfl (fun J _ ↦ hRHS J)]
  set ee := Equiv.funSplitAt j (Fin (Module.finrank ℝ E)) with hee
  have hsplit : ∀ q : (Fin r → Fin (Module.finrank ℝ E)) → ℝ,
      (∑ J : Fin r → Fin (Module.finrank ℝ E), q J) =
        ∑ ρ : {i : Fin r // i ≠ j} → Fin (Module.finrank ℝ E),
          ∑ a : Fin (Module.finrank ℝ E), q (ee.symm (a, ρ)) := by
    intro q
    rw [← (Equiv.sum_comp ee.symm q), Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsplit, hsplit, Finset.mul_sum]
  refine Finset.sum_le_sum (fun ρ _ ↦ ?_)
  let z : Fin r → TangentSpace I x := fun k ↦
    if hkj : k = j then 0 else e (ρ ⟨k, hkj⟩)
  have hkval : ∀ a : Fin (Module.finrank ℝ E), (ee.symm (a, ρ)) j = a := by
    intro a
    rw [hee]
    simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have hcoe : ∀ (a : Fin (Module.finrank ℝ E)) (k : Fin r) (hkj : k ≠ j),
      (ee.symm (a, ρ)) k = ρ ⟨k, hkj⟩ := by
    intro a k hkj
    rw [hee]
    simp [Equiv.funSplitAt, Equiv.piSplitAt, hkj]
  have harg : ∀ a : Fin (Module.finrank ℝ E),
      (fun k ↦ e ((ee.symm (a, ρ)) k)) = Function.update z j (e a) := by
    intro a
    funext k
    by_cases hkj : k = j
    · subst k
      rw [Function.update_self, hkval]
    · rw [Function.update_of_ne hkj, hcoe a k hkj]
      simp [z, hkj]
  simpa only [harg, hkval, Function.update_idem] using
    (TensorMetric.multilinear_slot_pairing_le (I := I) (M := M) g₀ x j Λ hadj hbound e horth Wm z)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.TensorMetric.tensorInnerPointwise_slot_insert_le
    (g₀ : SmoothRiemannianMetric I M) (r : ℕ) (j : Fin r) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hadj : ∀ a b : TangentSpace I x, g₀.inner x (Λ a) b = g₀.inner x a (Λ b))
    {κ : ℝ}
    (hbound : ∀ v : TangentSpace I x, g₀.inner x (Λ v) v ≤ κ * g₀.inner x v v)
    (W : TensorRSSpace 0 r I x) :
    tensorInnerPointwise g₀ 0 r x
        (TensorRSSpace.toModel W)
        (TensorRSSpace.toModel
          (show TensorRSSpace 0 r I x from
            TensorRSSpace.ofCLM ((slotInsertEndoFib r j x Λ).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from W))))
      ≤ κ * tensorInnerPointwise g₀ 0 r x
          (TensorRSSpace.toModel W) (TensorRSSpace.toModel W) := by
  obtain ⟨n, e, bse, hn, hbse, horth, _, _, _⟩ :=
    TensorMetric.exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g₀ x
  change n = Module.finrank ℝ E at hn
  subst n
  exact inner_slotAt_le (I := I) (M := M) g₀ r j x Λ hadj hbound W e bse hbse horth

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem multilinear_firstSlot_pairing_le
    (g₀ : SmoothRiemannianMetric I M) (x : M) {s : ℕ}
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hadj : ∀ a b : TangentSpace I x, g₀.inner x (Λ a) b = g₀.inner x a (Λ b))
    {κ : ℝ}
    (hbound : ∀ v : TangentSpace I x, g₀.inner x (Λ v) v ≤ κ * g₀.inner x v v)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (horth : ∀ i j, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (Wm : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => TangentSpace I x) ℝ)
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    (∑ a : Fin (Module.finrank ℝ E),
        Wm (Fin.cons (e a) (fun k => e (J' k))) *
          Wm (Fin.cons (Λ (e a)) (fun k => e (J' k))))
      ≤ κ * ∑ a : Fin (Module.finrank ℝ E),
          Wm (Fin.cons (e a) (fun k => e (J' k))) ^ 2 := by
  classical
  simpa only [Fin.update_cons_zero] using
    TensorMetric.multilinear_slot_pairing_le (I := I) (M := M) g₀ x 0 Λ hadj hbound e horth Wm
      (Fin.cons (0 : TangentSpace I x) (fun k => e (J' k)))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem slotInsertEndoFib_bundle_eval (s : ℕ) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (A : Tensor0SSpace (s + 1) I x) (v : Fin (s + 1) → TangentSpace I x) :
    (slotInsertEndoFib (s + 1) 0 x Λ A) v = A (Function.update v 0 (Λ (v 0))) := by
  exact slotInsertEndoFib_apply_natural (I := I) (M := M) (s + 1) 0 x Λ A v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem exists_orthoFrame_basis_E (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
      (bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)),
      (∀ i : Fin (Module.finrank ℝ E), bse i = e i) ∧
      (∀ a b : Fin (Module.finrank ℝ E),
        g.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) := by
  obtain ⟨n, e, bse, hn, hbse, horth, _, _, _⟩ :=
    TensorMetric.exists_tangent_orthonormalBasis_with_norm_sum (I := I) (M := M) g x
  change n = Module.finrank ℝ E at hn
  subst n
  exact ⟨e, bse, hbse, horth⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorInnerPointwise_slotΛ_le
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hadj : ∀ a b : TangentSpace I x, g₀.inner x (Λ a) b = g₀.inner x a (Λ b))
    {κ : ℝ}
    (hbound : ∀ v : TangentSpace I x, g₀.inner x (Λ v) v ≤ κ * g₀.inner x v v)
    (W : TensorRSSpace 0 (s+1) I x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hbse : ∀ i, bse i = e i)
    (horth : ∀ a b, g₀.inner x (e a) (e b) = if a = b then (1:ℝ) else 0) :
    tensorInnerPointwise g₀ 0 (s+1) x
        (TensorRSSpace.toModel W)
        (TensorRSSpace.toModel
          (show TensorRSSpace 0 (s+1) I x from
            TensorRSSpace.ofCLM ((slotInsertEndoFib (s+1) 0 x Λ).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s+1) I x from W))))
      ≤ κ * tensorInnerPointwise g₀ 0 (s+1) x
          (TensorRSSpace.toModel W) (TensorRSSpace.toModel W) := by
  exact inner_slotAt_le
    (I := I) (M := M) g₀ (s + 1) 0 x Λ hadj hbound W e bse hbse horth

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem multilinear_slot0_pairing_self_adjoint
    (g₀ : SmoothRiemannianMetric I M) (x : M) {s : ℕ}
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hadj : ∀ a b : TangentSpace I x, g₀.inner x (Λ a) b = g₀.inner x a (Λ b))
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (horth : ∀ i j, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (Am Bm : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => TangentSpace I x) ℝ)
    (J' : Fin s → Fin (Module.finrank ℝ E)) :
    (∑ a : Fin (Module.finrank ℝ E),
        Am (Fin.cons (e a) (fun k => e (J' k))) *
          Bm (Fin.cons (Λ (e a)) (fun k => e (J' k))))
      = ∑ a : Fin (Module.finrank ℝ E),
          Am (Fin.cons (Λ (e a)) (fun k => e (J' k))) *
            Bm (Fin.cons (e a) (fun k => e (J' k))) :=
  let cd : InnerProductSpace.Core ℝ (TangentSpace I x) :=
    g₀.toRiemannianMetric.toCore x
  let hc : ContinuousAt (fun v : TangentSpace I x => cd.inner v v) 0 :=
    g₀.toRiemannianMetric.continuousAt x
  let hbnd : Bornology.IsVonNBounded ℝ {v : TangentSpace I x |
      RCLike.re (cd.inner v v) < 1} :=
    g₀.toRiemannianMetric.isVonNBounded x
  let nag : NormedAddCommGroup (TangentSpace I x) :=
    cd.toNormedAddCommGroupOfTopology hc hbnd
  letI : NormedAddCommGroup (TangentSpace I x) := nag
  let ips : InnerProductSpace ℝ (TangentSpace I x) :=
    InnerProductSpace.ofCoreOfTopology cd hc hbnd
  letI : InnerProductSpace ℝ (TangentSpace I x) := ips
  by
    classical
    have hinner_eq : ∀ u v : TangentSpace I x, (inner ℝ u v : ℝ) = g₀.inner x u v :=
      fun u v => rfl
    have hadj' : ∀ a b : TangentSpace I x, ⟪Λ a, b⟫ = ⟪a, Λ b⟫ := by
      intro a b
      rw [hinner_eq, hinner_eq]
      exact hadj a b
    have hONe : Orthonormal ℝ e := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [hinner_eq (e i) (e j), horth i j]
    have hli : LinearIndependent ℝ e := by
      rw [Fintype.linearIndependent_iff]
      intro c hcsum j
      have h : g₀.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e j) = 0 := by
        simpa using congrArg (fun v => g₀.inner x v (e j)) hcsum
      have hsum : (∑ i : Fin (Module.finrank ℝ E),
          c i * g₀.inner x (e i) (e j)) = c j := by
        rw [Finset.sum_eq_single j]
        · rw [horth j j, ite_eq_left rfl, mul_one]
        · intro i _ hij
          rw [horth i j, ite_eq_right hij, mul_zero]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hcalc : g₀.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e j) =
          c j := by
        calc
          g₀.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e j)
              = ∑ i : Fin (Module.finrank ℝ E),
                  c i * g₀.inner x (e i) (e j) := by
                simp [map_sum, map_smul]
          _ = c j := hsum
      rw [hcalc] at h
      exact h
    have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
        Module.finrank ℝ (TangentSpace I x) := by
      rw [Fintype.card_fin]
      rfl
    let bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
      basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hbse : ∀ i, bse i = e i := by
      intro i
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) i
    have hbse_fun : (⇑bse : Fin (Module.finrank ℝ E) → TangentSpace I x) = e :=
      funext hbse
    have hONb : Orthonormal ℝ bse := by
      rw [hbse_fun]
      exact hONe
    let ob : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
      bse.toOrthonormalBasis hONb
    have hob : ∀ i, ob i = e i := by
      intro i
      rw [Module.Basis.coe_toOrthonormalBasis bse hONb]
      exact hbse i
    have hob_fun : ob = (fun i => e i) := funext hob
    let z : Fin (s + 1) → TangentSpace I x :=
      Fin.cons (0 : TangentSpace I x) (fun k => e (J' k))
    have h := sum_slotMap_self_adjoint Λ hadj' Am Bm 0 ob z
    have hL : (∑ a : Fin (Module.finrank ℝ E),
        Am (Function.update z 0 (Λ (ob a))) * Bm (Function.update z 0 (ob a))) =
        ∑ a : Fin (Module.finrank ℝ E),
          Am (Function.update z 0 (Λ (e a))) * Bm (Function.update z 0 (e a)) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hob a]
    have hR : (∑ a : Fin (Module.finrank ℝ E),
        Am (Function.update z 0 (ob a)) * Bm (Function.update z 0 (Λ (ob a)))) =
        ∑ a : Fin (Module.finrank ℝ E),
          Am (Function.update z 0 (e a)) * Bm (Function.update z 0 (Λ (e a))) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [hob a]
    have hcombined := (hL.symm.trans (h.trans hR)).symm
    simpa [z, Fin.update_cons_zero] using hcombined

omit [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem tensorInnerPointwise_slotΛ_self_adjoint
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hadj : ∀ a b : TangentSpace I x, g₀.inner x (Λ a) b = g₀.inner x a (Λ b))
    (A B : TensorRSSpace 0 (s + 1) I x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x))
    (hbse : ∀ i, bse i = e i)
    (horth : ∀ a b, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0) :
    tensorInnerPointwise g₀ 0 (s + 1) x
        (TensorRSSpace.toModel
          (show TensorRSSpace 0 (s + 1) I x from
            TensorRSSpace.ofCLM ((slotInsertEndoFib (s + 1) 0 x Λ).comp
              (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from A))))
        (TensorRSSpace.toModel B)
      = tensorInnerPointwise g₀ 0 (s + 1) x
          (TensorRSSpace.toModel A)
          (TensorRSSpace.toModel
            (show TensorRSSpace 0 (s + 1) I x from
              TensorRSSpace.ofCLM ((slotInsertEndoFib (s + 1) 0 x Λ).comp
                (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from B)))) := by
  classical
  set slotA : TensorRSSpace 0 (s + 1) I x :=
    TensorRSSpace.ofCLM ((slotInsertEndoFib (s + 1) 0 x Λ).comp
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from A)) with hslotA
  set slotB : TensorRSSpace 0 (s + 1) I x :=
    TensorRSSpace.ofCLM ((slotInsertEndoFib (s + 1) 0 x Λ).comp
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from B)) with hslotB
  set Am : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => TangentSpace I x) ℝ :=
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from A)
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun k => g₀.inner x (e ((Fin.elim0 : Fin 0 → Fin (Module.finrank ℝ E)) k))))) with hAm
  set Bm : ContinuousMultilinearMap ℝ (fun _ : Fin (s + 1) => TangentSpace I x) ℝ :=
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from B)
      ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
        (fun k => g₀.inner x (e ((Fin.elim0 : Fin 0 → Fin (Module.finrank ℝ E)) k))))) with hBm
  have hcompA : ∀ (K : Fin 0 → Fin (Module.finrank ℝ E))
    (J : Fin (s + 1) → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1) A (Module.finrank ℝ E) e K J
        = Am (fun k => e (J k)) := by
    intro K J; rw [hAm]; rfl
  have hcompB : ∀ (K : Fin 0 → Fin (Module.finrank ℝ E))
    (J : Fin (s + 1) → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1) B (Module.finrank ℝ E) e K J
        = Bm (fun k => e (J k)) := by
    intro K J; rw [hBm]; rfl
  have hcompSlotA : ∀ (K : Fin 0 → Fin (Module.finrank ℝ E))
    (J : Fin (s + 1) → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1) slotA (Module.finrank ℝ E) e K J
        = Am (Function.update (fun k => e (J k)) 0 (Λ (e (J 0)))) := by
    intro K J
    rw [hAm, hslotA]
    rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1)
          (TensorRSSpace.ofCLM ((slotInsertEndoFib (s + 1) 0 x Λ).comp
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from A))) (Module.finrank ℝ E)
              e K J
        = (slotInsertEndoFib (s + 1) 0 x Λ
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from A)
              ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
                (fun k => g₀.inner x (e (K k)))))) (fun k => e (J k)) from rfl,
      slotInsertEndoFib_bundle_eval]
    rfl
  have hcompSlotB : ∀ (K : Fin 0 → Fin (Module.finrank ℝ E))
    (J : Fin (s + 1) → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1) slotB (Module.finrank ℝ E) e K J
        = Bm (Function.update (fun k => e (J k)) 0 (Λ (e (J 0)))) := by
    intro K J
    rw [hBm, hslotB]
    rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1)
          (TensorRSSpace.ofCLM ((slotInsertEndoFib (s + 1) 0 x Λ).comp
            (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from B))) (Module.finrank ℝ E)
              e K J
        = (slotInsertEndoFib (s + 1) 0 x Λ
            ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 1) I x from B)
              ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 0) ℝ).compContinuousLinearMap
                (fun k => g₀.inner x (e (K k)))))) (fun k => e (J k)) from rfl,
      slotInsertEndoFib_bundle_eval]
    rfl
  rw [tensorInnerPointwise_eq_sum_componentS_mul (I := I) (M := M) g₀ 0 (s + 1) x e bse rfl hbse
    horth slotA B]
  rw [tensorInnerPointwise_eq_sum_componentS_mul (I := I) (M := M) g₀ 0 (s + 1) x e bse rfl hbse
    horth A slotB]
  have hKcollapse : ∀ (F : (Fin 0 → Fin (Module.finrank ℝ E)) → ℝ),
      (∑ K : Fin 0 → Fin (Module.finrank ℝ E), F K) = F Fin.elim0 := by
    intro F
    rw [Finset.sum_eq_single Fin.elim0]
    · intro b _ hb; exact absurd (Subsingleton.elim b Fin.elim0) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hKcollapse, hKcollapse]
  have hLHS : ∀ J : Fin (s + 1) → Fin (Module.finrank ℝ E),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1) slotA (Module.finrank ℝ E) e Fin.elim0 J
        *
        fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1) B (Module.finrank ℝ E) e Fin.elim0 J
      = Am (Function.update (fun k => e (J k)) 0 (Λ (e (J 0)))) * Bm (fun k => e (J k)) := by
    intro J; rw [hcompSlotA, hcompB]
  have hRHS : ∀ J : Fin (s + 1) → Fin (Module.finrank ℝ E),
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1) A (Module.finrank ℝ E) e Fin.elim0 J *
        fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 1) slotB (Module.finrank ℝ E) e Fin.elim0
          J
      = Am (fun k => e (J k)) * Bm (Function.update (fun k => e (J k)) 0 (Λ (e (J 0)))) := by
    intro J; rw [hcompSlotB, hcompA]
  rw [Finset.sum_congr rfl (fun J _ => hLHS J), Finset.sum_congr rfl (fun J _ => hRHS J)]
  have hsplit : ∀ G : (Fin (s + 1) → Fin (Module.finrank ℝ E)) → ℝ,
      (∑ J : Fin (s + 1) → Fin (Module.finrank ℝ E), G J)
        = ∑ J' : Fin s → Fin (Module.finrank ℝ E), ∑ a : Fin (Module.finrank ℝ E), G
          (Fin.cons a J') := by
    intro G
    rw [← (Fin.consEquiv (fun _ : Fin (s + 1) => Fin (Module.finrank ℝ E))).sum_comp G,
      Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hsplit (fun J => Am (Function.update (fun k => e (J k)) 0 (Λ (e (J 0)))) * Bm
    (fun k => e (J k))),
    hsplit (fun J => Am (fun k => e (J k)) * Bm
      (Function.update (fun k => e (J k)) 0 (Λ (e (J 0)))))]
  refine Finset.sum_congr rfl (fun J' _ => ?_)
  have hkey := multilinear_slot0_pairing_self_adjoint (I := I) (M := M) g₀ x Λ hadj e horth Bm Am J'
  have hLHSeq : (∑ a : Fin (Module.finrank ℝ E),
        Am (Function.update (fun k => e
          ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k)) 0
            (Λ (e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) 0)))) *
          Bm (fun k => e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k)))
      = ∑ a : Fin (Module.finrank ℝ E),
          Am (Fin.cons (Λ (e a)) (fun k => e (J' k))) *
            Bm (Fin.cons (e a) (fun k => e (J' k))) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (fun k => e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k))
        = Fin.cons (e a) (fun k => e (J' k)) := by
      funext i; rcases Fin.eq_zero_or_eq_succ i with hi|⟨j,rfl⟩
      · subst hi; simp
      · simp
    have h2 : Function.update
      (fun k => e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k)) 0
          (Λ (e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) 0)))
        = Fin.cons (Λ (e a)) (fun k => e (J' k)) := by
      rw [show ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) 0) = a from rfl]
      funext i; rcases Fin.eq_zero_or_eq_succ i with hi|⟨j,rfl⟩
      · subst hi; simp
      · simp
    rw [h2, h1]
  have hRHSeq : (∑ a : Fin (Module.finrank ℝ E),
        Am (fun k => e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k)) *
          Bm (Function.update (fun k => e
            ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k)) 0
            (Λ (e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) 0)))))
      = ∑ a : Fin (Module.finrank ℝ E),
          Am (Fin.cons (e a) (fun k => e (J' k))) *
            Bm (Fin.cons (Λ (e a)) (fun k => e (J' k))) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : (fun k => e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k))
        = Fin.cons (e a) (fun k => e (J' k)) := by
      funext i; rcases Fin.eq_zero_or_eq_succ i with hi|⟨j,rfl⟩
      · subst hi; simp
      · simp
    have h2 : Function.update
      (fun k => e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) k)) 0
          (Λ (e ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) 0)))
        = Fin.cons (Λ (e a)) (fun k => e (J' k)) := by
      rw [show ((Fin.cons a J' : Fin (s + 1) → Fin (Module.finrank ℝ E)) 0) = a from rfl]
      funext i; rcases Fin.eq_zero_or_eq_succ i with hi|⟨j,rfl⟩
      · subst hi; simp
      · simp
    rw [h2, h1]
  rw [hLHSeq, hRHSeq]
  have hkey' : (∑ a : Fin (Module.finrank ℝ E),
        Am (Fin.cons (Λ (e a)) (fun k => e (J' k))) *
          Bm (Fin.cons (e a) (fun k => e (J' k))))
      = ∑ a : Fin (Module.finrank ℝ E),
          Am (Fin.cons (e a) (fun k => e (J' k))) *
            Bm (Fin.cons (Λ (e a)) (fun k => e (J' k))) := by
    have hkeyL : (∑ a : Fin (Module.finrank ℝ E),
          Am (Fin.cons (Λ (e a)) (fun k => e (J' k))) *
            Bm (Fin.cons (e a) (fun k => e (J' k))))
        = ∑ a : Fin (Module.finrank ℝ E),
            Bm (Fin.cons (e a) (fun k => e (J' k))) *
              Am (Fin.cons (Λ (e a)) (fun k => e (J' k))) :=
      Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    have hkeyR : (∑ a : Fin (Module.finrank ℝ E),
          Bm (Fin.cons (Λ (e a)) (fun k => e (J' k))) *
            Am (Fin.cons (e a) (fun k => e (J' k))))
        = ∑ a : Fin (Module.finrank ℝ E),
            Am (Fin.cons (e a) (fun k => e (J' k))) *
              Bm (Fin.cons (Λ (e a)) (fun k => e (J' k))) :=
      Finset.sum_congr rfl (fun a _ => mul_comm _ _)
    rw [hkeyL, hkey, hkeyR]
  rw [hkey']


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem fiberComponent_slotInsertEndoFib_eq_card
    (g₀ : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (k : Fin s)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (K J : Fin s → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x s s
        (show TensorRSSpace s s I x from
          TensorRSSpace.ofCLM (slotInsertEndoFib (I := I) (M := M) s k x Λ)) n e K J =
      g₀.inner x (e (K k)) (Λ (e (J k))) *
        ∏ l ∈ Finset.univ.erase k, (if K l = J l then (1 : ℝ) else 0) := by
  have hcomp : fiberNormSqComponent (I := I) (M := M) g₀ x s s
      (show TensorRSSpace s s I x from
        TensorRSSpace.ofCLM (slotInsertEndoFib (I := I) (M := M) s k x Λ)) n e K J =
      Tensor0SSpace.eval
        ((slotInsertEndoFib (I := I) (M := M) s k x Λ)
          (coframeS (I := I) (M := M) g₀ x s e K))
        (fun l => e (J l)) := by
    unfold fiberNormSqComponent coframeS
    rfl
  rw [hcomp, slotInsertEndoFib_apply_natural]
  rw [Tensor0SSpace.eval_eq]
  rw [coframeS_apply]
  rw [← Finset.prod_erase_mul Finset.univ
    (fun l => g₀.inner x (e (K l))
      (Function.update (fun l => e (J l)) k (Λ (e (J k))) l)) (Finset.mem_univ k)]
  rw [Function.update_self]
  rw [g₀.symm x (e (K k)) (Λ (e (J k)))]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl (fun l hl => ?_)
  have hlk : l ≠ k := Finset.ne_of_mem_erase hl
  rw [Function.update_of_ne hlk, horth (K l) (J l)]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private theorem sum_compSq_slotInsertEndoFib_eq_card
    (g₀ : SmoothRiemannianMetric I M) (x : M) (s : ℕ) (k : Fin s)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ i j : Fin n, g₀.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hpars : ∀ v : TangentSpace I x, ∑ i : Fin n, g₀.inner x (e i) v ^ 2 = g₀.inner x v v)
    (J : Fin s → Fin n) :
    (∑ K : Fin s → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x s s
          (show TensorRSSpace s s I x from
            TensorRSSpace.ofCLM (slotInsertEndoFib (I := I) (M := M) s k x Λ)) n e K J) ^ 2) =
      g₀.inner x (Λ (e (J k))) (Λ (e (J k))) := by
  classical
  have hcompsq : ∀ K : Fin s → Fin n,
      (fiberNormSqComponent (I := I) (M := M) g₀ x s s
        (show TensorRSSpace s s I x from
          TensorRSSpace.ofCLM (slotInsertEndoFib (I := I) (M := M) s k x Λ)) n e K J) ^ 2 =
        (g₀.inner x (e (K k)) (Λ (e (J k)))) ^ 2 *
          ∏ l ∈ Finset.univ.erase k, (if K l = J l then (1 : ℝ) else 0) := by
    intro K
    rw [fiberComponent_slotInsertEndoFib_eq_card (I := I) g₀ x s k Λ e horth K J]
    rw [mul_pow]
    congr 1
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl (fun l _ => ?_)
    by_cases hkj : K l = J l
    · simp [hkj]
    · simp [hkj]
  rw [Finset.sum_congr rfl (fun K _ => hcompsq K)]
  set ee := Equiv.funSplitAt k (Fin n) with hee
  rw [← (Equiv.sum_comp ee.symm
    (fun K : Fin s → Fin n => (g₀.inner x (e (K k)) (Λ (e (J k)))) ^ 2 *
      ∏ l ∈ Finset.univ.erase k, (if K l = J l then (1 : ℝ) else 0)))]
  rw [Fintype.sum_prod_type]
  have hkval : ∀ (m : Fin n) (ρ : {i : Fin s // i ≠ k} → Fin n), (ee.symm (m, ρ)) k = m := by
    intro m ρ; rw [hee]; simp [Equiv.funSplitAt, Equiv.piSplitAt]
  have hinner : ∀ m : Fin n,
      (∑ ρ : {i : Fin s // i ≠ k} → Fin n,
        (g₀.inner x (e ((ee.symm (m, ρ)) k)) (Λ (e (J k)))) ^ 2 *
          ∏ l ∈ Finset.univ.erase k,
            (if (ee.symm (m, ρ)) l = J l then (1 : ℝ) else 0)) =
        (g₀.inner x (e m) (Λ (e (J k)))) ^ 2 := by
    intro m
    have hcoe : ∀ (ρ : {i : Fin s // i ≠ k} → Fin n) (l : Fin s) (hl : l ≠ k),
        (ee.symm (m, ρ)) l = ρ ⟨l, hl⟩ := by
      intro ρ l hl
      rw [hee]; simp [Equiv.funSplitAt, Equiv.piSplitAt, hl]
    have hindic : ∀ ρ : {i : Fin s // i ≠ k} → Fin n,
        (∏ l ∈ Finset.univ.erase k,
          (if (ee.symm (m, ρ)) l = J l then (1 : ℝ) else 0)) =
          (if ρ = (fun j : {i : Fin s // i ≠ k} => J j) then (1 : ℝ) else 0) := by
      intro ρ
      by_cases hρ : ρ = (fun j : {i : Fin s // i ≠ k} => J j)
      · rw [ite_eq_left hρ]
        refine Finset.prod_eq_one (fun l hl => ?_)
        have hlk : l ≠ k := Finset.ne_of_mem_erase hl
        rw [hcoe ρ l hlk, hρ, ite_eq_left rfl]
      · rw [ite_eq_right hρ]
        obtain ⟨j, hj⟩ : ∃ j : {i : Fin s // i ≠ k}, ρ j ≠ J j := by
          by_contra hcon
          exact hρ (funext (fun j => not_not.mp (fun h => hcon ⟨j, h⟩)))
        refine Finset.prod_eq_zero (i := (j : Fin s))
          (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩) ?_
        rw [hcoe ρ (j : Fin s) j.2, ite_eq_right hj]
    rw [Finset.sum_congr rfl (fun ρ _ => by rw [hkval m ρ, hindic ρ] :
      ∀ ρ ∈ Finset.univ,
        (g₀.inner x (e ((ee.symm (m, ρ)) k)) (Λ (e (J k)))) ^ 2 *
          ∏ l ∈ Finset.univ.erase k,
            (if (ee.symm (m, ρ)) l = J l then (1 : ℝ) else 0) =
        (g₀.inner x (e m) (Λ (e (J k)))) ^ 2 *
          (if ρ = (fun j : {i : Fin s // i ≠ k} => J j) then (1 : ℝ) else 0))]
    rw [← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ (fun j : {i : Fin s // i ≠ k} => J j) (fun _ => (1 : ℝ))]
    simp
  rw [Finset.sum_congr rfl (fun m _ => hinner m)]
  exact hpars (Λ (e (J k)))

private lemma sum_fixed_slot {n s : ℕ} (k : Fin (s + 1)) (f : Fin n → ℝ) :
    (∑ J : Fin (s + 1) → Fin n, f (J k)) =
      (n : ℝ) ^ s * ∑ a : Fin n, f a := by
  classical
  rw [← (Fin.insertNthEquiv (fun _ : Fin (s + 1) => Fin n) k).sum_comp
    (fun J : Fin (s + 1) → Fin n => f (J k))]
  rw [Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
  have hcard : ∀ a : Fin n,
      (∑ _j : Fin s → Fin n, f a) = (Fintype.card (Fin s → Fin n) : ℝ) * f a := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hcard]
  rw [← Finset.mul_sum]
  congr 1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  norm_num

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Geometry.Metric.riemannianFiberNormSq_slotInsertEndoFib_eq_card_mul_sum_sq_norm
    (g : SmoothRiemannianMetric I M) (x : M) {s : ℕ} (k : Fin s)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x)
    (e : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (horth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    riemannianFiberNormSq (I := I) (M := M) g s s x
        (show TensorRSSpace s s I x from
          TensorRSSpace.ofCLM (slotInsertEndoFib (I := I) (M := M) s k x A)) =
      (Module.finrank ℝ E : ℝ) ^ (s - 1) *
        ∑ i : Fin (Module.finrank ℝ E), g.inner x (A (e i)) (A (e i)) := by
  classical
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h : g.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e j) = 0 := by
      simpa using congrArg (fun v => g.inner x v (e j)) hc
    have hsum : (∑ i : Fin (Module.finrank ℝ E),
        c i * g.inner x (e i) (e j)) = c j := by
      rw [Finset.sum_eq_single j]
      · rw [horth j j, ite_eq_left rfl, mul_one]
      · intro i _ hij
        rw [horth i j, ite_eq_right hij, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hcalc : g.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e j) =
        c j := by
      calc
        g.inner x (∑ i : Fin (Module.finrank ℝ E), c i • e i) (e j)
            = ∑ i : Fin (Module.finrank ℝ E),
                c i * g.inner x (e i) (e j) := by
              simp [map_sum, map_smul]
        _ = c j := hsum
    rw [hcalc] at h
    exact h
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  let bse : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank' e hli hcard
  have hbse : ∀ i, bse i = e i := by
    intro i
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e hli hcard) i
  have hcoeff : ∀ (v : TangentSpace I x) (j : Fin (Module.finrank ℝ E)),
      bse.repr v j = g.inner x (e j) v := by
    intro v j
    have h := congrArg (fun w => g.inner x (e j) w) (bse.sum_repr v)
    simpa [hbse, horth, Finset.sum_eq_single j, map_sum, map_smul] using h
  have hW : ∀ v : TangentSpace I x,
      (∑ i : Fin (Module.finrank ℝ E), g.inner x (e i) v • e i) = v := by
    intro v
    calc
      (∑ i : Fin (Module.finrank ℝ E), g.inner x (e i) v • e i)
          = ∑ i : Fin (Module.finrank ℝ E), bse.repr v i • bse i := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [hcoeff v i, hbse i]
      _ = v := bse.sum_repr v
  have hpars : ∀ v : TangentSpace I x,
      ∑ i : Fin (Module.finrank ℝ E), g.inner x (e i) v ^ 2 = g.inner x v v := by
    intro v
    simpa only [pow_two] using
      parseval_family_inner_mul_sum (I := I) g x (fun i => e i) hW v v
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis (I := I) (M := M) g s s x _
    e bse rfl hbse horth]
  rw [Finset.sum_comm]
  have hsum : ∀ J : Fin s → Fin (Module.finrank ℝ E),
      (∑ K : Fin s → Fin (Module.finrank ℝ E),
        (fiberNormSqComponent (I := I) (M := M) g x s s
          (show TensorRSSpace s s I x from
            TensorRSSpace.ofCLM (slotInsertEndoFib (I := I) (M := M) s k x A))
          (Module.finrank ℝ E) (fun i => e i) K J) ^ 2) =
        g.inner x (A (e (J k))) (A (e (J k))) := by
    intro J
    exact sum_compSq_slotInsertEndoFib_eq_card (I := I) g x s k A
      (fun i => e i) horth hpars J
  simp_rw [hsum]
  cases s with
  | zero => exact Fin.elim0 k
  | succ s =>
      simpa [Nat.succ_sub_one] using
        sum_fixed_slot (n := Module.finrank ℝ E) (s := s) k
          (fun i => g.inner x (A (e i)) (A (e i)))

end DifferentialGeometry.Analysis.Sobolev.TensorHilbert

end
