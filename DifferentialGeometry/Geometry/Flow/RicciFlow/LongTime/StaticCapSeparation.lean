module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowDisjointness

public section

set_option autoImplicit false

noncomputable section

open Set Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {parameters : CutoffParameters}

theorem not_regularCrossing_window_tip {j : Fin H.eventCount}
    (G : GeometricCutoffRecord H j parameters) (b : (H.event j).RetainedBoundaryIndex)
    (hx : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow parameters.modelRadius)
    (p : (H.stage j.castSucc).Carrier) :
    ¬ (H.event j).RegularCrossing p ((G.static b).window ⟨0, hx⟩) := by
  rintro ⟨o, -, -, ho⟩
  obtain ⟨k, hk1, hk⟩ := (G.static b).witness.tip_interior
  have hP := (H.event j).transition.trace.presentation.injective
  have htip : (G.static b).window ⟨0, hx⟩ =
      (G.static b).inclusion (G.static b).witness.tip :=
    congrArg (G.static b).inclusion ((G.static b).witness.window_tip hx)
  have hcore : (H.event j).transition.trace.capping.coreInclusion o.1 =
      (H.event j).transition.trace.capping.cap b.1 k := by
    apply hP
    rw [(H.event j).oldOutput_eq o, (G.static b).cap_eq k, ho, htip, hk]
  have hmem : (H.event j).transition.trace.capping.cap b.1 k ∈
      Set.range (H.event j).transition.trace.capping.coreInclusion ∩
        Set.range ((H.event j).transition.trace.capping.cap b.1) :=
    ⟨⟨o.1, hcore⟩, ⟨k, rfl⟩⟩
  rw [(H.event j).transition.trace.capping.core_cap_intersection] at hmem
  obtain ⟨ζ, hζ⟩ := hmem
  have hb := (H.event j).transition.trace.capping.boundary_eq b.1
    (((H.event j).transition.trace.capping.attaching b.1).symm ζ)
  rw [Homeomorph.apply_symm_apply] at hb
  have hkk : Topology.Manifold.sphereToThreeBall (((H.event j).transition.trace.capping.attaching b.1).symm ζ) =
      k := ((H.event j).transition.trace.capping.capEmbedding b.1).injective (hb.trans hζ)
  have hnorm : ‖(Topology.Manifold.sphereToThreeBall
      (((H.event j).transition.trace.capping.attaching b.1).symm ζ)).1‖ = 1 :=
    mem_sphere_zero_iff_norm.mp
      (((H.event j).transition.trace.capping.attaching b.1).symm ζ).2
  rw [hkk] at hnorm
  linarith

theorem exists_neckChart_of_regularCrossing_window {i : Fin H.eventCount}
    (G : GeometricCutoffRecord H i parameters) (b : (H.event i).RetainedBoundaryIndex)
    (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow parameters.modelRadius) {y : (H.stage i.castSucc).Carrier}
    (hy : (H.event i).RegularCrossing y ((G.static b).window z)) :
    ∃ w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.delta b.1.1), ((G.neck b.1.1).chart w).1 = y ∧
      |w.1.2| ≤ 1 + ((G.static b).delta)⁻¹ := by
  obtain ⟨o, -, hoy, ho⟩ := hy
  have hP := (H.event i).transition.trace.presentation.injective
  have hC := (H.event i).transition.trace.capping.coreEmbedding.injective
  have hO := (H.event i).oldOutput_eq o
  rw [ho] at hO
  have hsδ : 0 < ((G.static b).delta)⁻¹ := inv_pos.mpr (G.static b).neck.delta_pos
  rcases (G.static b).window_mem_cases z with ⟨r, hr⟩ | ⟨k, hk⟩
  · have h1 : o.1 = ((G.static b).retainedPoint r).1 := hC (hP (hO.trans hr.symm))
    have hrb : r.1 ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G.static b).delta := by
      constructor <;> linarith [r.2.1, r.2.2]
    refine ⟨⟨(r.1.1, (if b.1.2 then (1 : ℝ) else -1) * (1 + r.1.2)),
      G.recenter_in_buffer b ⟨r.1, hrb⟩⟩, ?_, ?_⟩
    · rw [← G.staticNeckChart_eq_neckChart b ⟨r.1, hrb⟩,
        ← (G.static b).retained_point_eq r hrb, ← h1]
      exact hoy
    · change |(if b.1.2 then (1 : ℝ) else -1) * (1 + r.1.2)| ≤ _
      have hr0 : 0 ≤ r.1.2 := r.2.1
      have hr1 : r.1.2 < ((G.static b).delta)⁻¹ := r.2.2
      cases b.1.2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [abs_le]
        constructor <;> linarith
      · simp only [↓reduceIte]
        rw [abs_le]
        constructor <;> linarith
  · have h1 : (H.event i).transition.trace.capping.coreInclusion o.1 =
        (H.event i).transition.trace.capping.cap b.1 k := hP (hO.trans hk.symm)
    have hmem : (H.event i).transition.trace.capping.coreInclusion o.1 ∈
        Set.range (H.event i).transition.trace.capping.coreInclusion ∩
          Set.range ((H.event i).transition.trace.capping.cap b.1) :=
      ⟨⟨o.1, rfl⟩, ⟨k, h1.symm⟩⟩
    rw [(H.event i).transition.trace.capping.core_cap_intersection] at hmem
    obtain ⟨ζ, hζ⟩ := hmem
    have h2 : (H.event i).transition.trace.tubes.coreBoundarySphere b.1 ζ = o.1 := hC hζ
    have hw := G.tube_in_buffer b.1.1 (ζ, DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel b.1.2)
    refine ⟨⟨_, hw⟩, ?_, ?_⟩
    · have h := G.tube_eq b.1.1 (ζ, DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel b.1.2) hw
      rw [← h, ← hoy, ← h2]
      rfl
    · have hlev : |((DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel b.1.2 : Icc (-2 : ℝ) 2) : ℝ)| = 1 := by
        cases b.1.2 <;> simp [DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel]
      change |((DifferentialGeometry.Topology.ThreeManifold.TubeSystem.boundaryLevel b.1.2 : Icc (-2 : ℝ) 2) : ℝ)| ≤ _
      rw [hlev]
      linarith

end GeometricCutoffRecord

namespace IncomingBackwardNeck

variable {H : EventData.ObservedHistory.{u}}

theorem backwardTrace_point_eq_stageChart {i j : Fin H.eventCount}
    {δ : ℝ} {k : ℕ} {neck : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}
    (B : IncomingBackwardNeck H i neck r) (w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
    {hl : j.succ ≤ i.castSucc} {y : (H.stage i.castSucc).Carrier}
    (A : BackwardPointTrace H j.succ i.castSucc hl y) (hy : (neck.chart w).1 = y) :
    ∀ (d : ℕ) (m : Fin H.eventCount), i.val - m.val = d →
      ∀ (hjm : j.succ ≤ m.castSucc) (hmi : m.val ≤ i.val)
        (ham : H.time i.succ - r ^ 2 < H.time m.succ),
      A.point m.castSucc hjm (Fin.castSucc_le_castSucc_iff.mpr hmi) =
        B.stageChart m hmi ham w := by
  intro d
  induction d with
  | zero =>
    intro m hd hjm hmi ham
    have hmi' : m = i := Fin.ext (by omega)
    subst hmi'
    exact A.endpoint_eq.trans (hy.symm.trans (B.terminal_chart ham w).symm)
  | succ d ih =>
    intro m hd hjm hmi ham
    have hlt : m.val < i.val := by omega
    let m' : Fin H.eventCount := ⟨m.val + 1, by omega⟩
    have hmm' : m.succ ≤ m'.castSucc := le_rfl
    have hm'd : i.val - m'.val = d := by
      change i.val - (m.val + 1) = d
      omega
    have ham' : H.time i.succ - r ^ 2 < H.time m'.succ :=
      ham.trans (H.time_strictMono (Fin.succ_lt_succ_iff.mpr (Fin.lt_def.mpr
        (Nat.lt_succ_self m.val))))
    have hjm' : j.succ ≤ m'.castSucc :=
      hjm.trans ((Fin.castSucc_lt_succ (i := m)).le.trans hmm')
    have hm'i : m'.val ≤ i.val := by
      change m.val + 1 ≤ i.val
      omega
    have hih := ih m' hm'd hjm' hm'i ham'
    have hsl : m.succ ≤ i.castSucc := hmm'.trans (Fin.castSucc_le_castSucc_iff.mpr hm'i)
    have hA := A.crossing m hjm hsl
    have hB := B.crossing m hlt ham ham' w
    have hA' : (H.event m).RegularCrossing
        (A.point m.castSucc hjm ((Fin.castSucc_lt_succ (i := m)).le.trans hsl))
        (B.stageChart m' hm'i ham' w) := by
      rw [← hih]
      exact hA
    exact (H.event m).regularCrossing_left_unique hA' hB

end IncomingBackwardNeck

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {parameters : CutoffParameters}

theorem stageChart_ne_window_tip {i j : Fin H.eventCount} (hji : j.val < i.val)
    (G : GeometricCutoffRecord H j parameters) (b : (H.event j).RetainedBoundaryIndex)
    (hx : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow parameters.modelRadius)
    {δ : ℝ} {k : ℕ} {neck : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}
    (B : IncomingBackwardNeck H i neck r) (ha : H.time i.succ - r ^ 2 < H.time j.succ)
    (hn : H.time i.succ - r ^ 2 <
      H.time (⟨j.val + 1, by omega⟩ : Fin H.eventCount).succ)
    (w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) :
    B.stageChart ⟨j.val + 1, by omega⟩ (by change j.val + 1 ≤ i.val; omega) hn w ≠
      (G.static b).window ⟨0, hx⟩ := by
  intro h
  have hc := B.crossing j hji ha hn w
  rw [h] at hc
  exact G.not_regularCrossing_window_tip b hx _ hc

theorem time_sub_le_half_nominalRadius_sq {i j : Fin H.eventCount}
    (G : GeometricCutoffRecord H i parameters) (b : (H.event i).RetainedBoundaryIndex)
    {Bq Q θ : ℝ} (hQ : 0 < Q) (hθ : 0 ≤ θ) (hBθ : 16 * (Bq * θ) ≤ 1)
    (hscale : (G.static b).neck.scale ≤ 4 * (Bq * Q))
    (hRc : parameters.recenterConstant * G.delta b.1.1 ≤ 1 / 2)
    (hT : H.time i.succ - H.time j.succ ≤ θ / Q) :
    H.time i.succ - H.time j.succ ≤ (G.nominalRadius ⟨b.1.1⟩) ^ 2 / 2 := by
  have hsr : 0 < (G.neck b.1.1).scale := (G.neck b.1.1).scale_pos
  have hcmp := (abs_le.mp ((G.recenter_scale_comparison b).trans hRc)).1
  have h1 : 1 / 2 * (G.neck b.1.1).scale ≤ (G.static b).neck.scale := by
    have h := (le_div_iff₀ hsr).mp (show (1 / 2 : ℝ) ≤ (G.static b).neck.scale /
      (G.neck b.1.1).scale by linarith)
    linarith
  have h3 : (G.neck b.1.1).scale ≤ 8 * (Bq * Q) := by linarith
  have hr2 : (G.nominalRadius ⟨b.1.1⟩) ^ 2 = ((G.neck b.1.1).scale)⁻¹ := by
    rw [G.scale_eq b.1.1, inv_inv]
  have h4 : θ * 2 * (G.neck b.1.1).scale ≤ Q := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hθ]
  have h5 : θ * 2 ≤ Q / (G.neck b.1.1).scale := (le_div_iff₀ hsr).mpr h4
  refine hT.trans ?_
  rw [hr2, div_le_div_iff₀ hQ (by norm_num : (0 : ℝ) < 2), ← div_eq_inv_mul]
  exact h5

theorem sep_static {e₁ e₂ : Fin H.eventCount} (hl : e₁.succ ≤ e₂.castSucc)
    (G₁ : GeometricCutoffRecord H e₁ parameters) (G₂ : GeometricCutoffRecord H e₂ parameters)
    {y : (H.stage e₂.castSucc).Carrier} (A : BackwardPointTrace H e₁.succ e₂.castSucc hl y)
    (b : (H.event e₁).RetainedBoundaryIndex) (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow parameters.modelRadius)
    (hanchor : A.point e₁.succ le_rfl hl = (G₁.static b).window x)
    (hx0 : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow parameters.modelRadius)
    {y₂ : (H.stage e₂.succ).Carrier} (hcross : (H.event e₂).RegularCrossing y y₂)
    (b₂ : (H.event e₂).RetainedBoundaryIndex) (z₂ : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow parameters.modelRadius)
    (heq : (G₂.static b₂).window z₂ = y₂)
    (hT : H.time e₂.succ - (G₂.nominalRadius ⟨b₂.1.1⟩) ^ 2 < H.time e₁.succ) :
    ∃ (hji : e₁.val < e₂.val) (hn : H.time e₂.succ - (G₂.nominalRadius ⟨b₂.1.1⟩) ^ 2 <
        H.time (⟨e₁.val + 1, by omega⟩ : Fin H.eventCount).succ)
      (w : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G₂.delta b₂.1.1)),
      |w.1.2| ≤ 1 + ((G₂.static b₂).delta)⁻¹ ∧
      (G₂.backward b₂.1.1).stageChart ⟨e₁.val + 1, by omega⟩
          (by change e₁.val + 1 ≤ e₂.val; omega) hn w = (G₁.static b).window x ∧
      ∀ w' : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (G₂.delta b₂.1.1),
        (G₂.backward b₂.1.1).stageChart ⟨e₁.val + 1, by omega⟩
            (by change e₁.val + 1 ≤ e₂.val; omega) hn w' ≠
          (G₁.static b).window ⟨0, hx0⟩ := by
  have hji : e₁.val < e₂.val := by
    have h := Fin.le_def.mp hl
    simp only [Fin.val_succ, Fin.val_castSucc] at h
    omega
  rw [← heq] at hcross
  obtain ⟨w, hwy, hw⟩ := G₂.exists_neckChart_of_regularCrossing_window b₂ z₂ hcross
  let nx : Fin H.eventCount := ⟨e₁.val + 1, by omega⟩
  have hn : H.time e₂.succ - (G₂.nominalRadius ⟨b₂.1.1⟩) ^ 2 < H.time nx.succ :=
    hT.trans (H.time_strictMono (Fin.succ_lt_succ_iff.mpr (Fin.lt_def.mpr
      (Nat.lt_succ_self e₁.val))))
  have hnx : nx.val ≤ e₂.val := by
    change e₁.val + 1 ≤ e₂.val
    omega
  have hM1 := (G₂.backward b₂.1.1).backwardTrace_point_eq_stageChart w A hwy
    (e₂.val - nx.val) nx rfl le_rfl hnx hn
  refine ⟨hji, hn, w, hw, ?_, fun w' => ?_⟩
  · exact hM1.symm.trans hanchor
  · exact G₁.stageChart_ne_window_tip hji b hx0 (G₂.backward b₂.1.1) hT hn w'

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
