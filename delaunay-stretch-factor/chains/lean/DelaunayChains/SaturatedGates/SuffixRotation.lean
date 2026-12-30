module

public import DelaunayChains.SaturatedGates.RotationDistance

@[expose] public noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder Side

variable {n : ℕ}

theorem GateIncidence.of_endpoints {G : GateData n}
    (hin : ∀ k s, G.pos (tag k.castSucc s) ∈ (G.disk k).circle)
    (hout : ∀ k s, G.pos (tag k.succ s) ∈ (G.disk k).circle) :
    GateIncidence G := by
  refine ⟨hin 0 upper, ?_, fun j s => ?_⟩
  · simpa only [Fin.succ_last, tag_last] using hout (Fin.last n) upper
  · simpa only [Fin.castSucc_succ, tag_gate, Set.mem_inter_iff] using
      And.intro (hout j.castSucc s) (hin j.succ s)

theorem GateData.eq_chain_of_initial {G : GateData n} {C A : DiskChain n}
    (h : G = ofChain C) (hd : A.disk = (G.aligned (C.pos .source)).disk)
    (hp : A.pos = (G.aligned (C.pos .source)).pos) : A = C := by
  subst G
  simp only [aligned, ofChain, realign_initial, Disk.map, AffineIsometryEquiv.coe_refl,
    id_eq] at hd hp
  have hc : A.contact = C.contact := by
    funext k
    rw [contact_eq_axisCrossing, contact_eq_axisCrossing, hp]
  cases A
  cases C
  congr

theorem GateData.Transports.coincident {G : GateData n} {C : DiskChain n} {f : Pt → Pt}
    {k : Fin (n + 1)} {s : Side} (h : G.Transports C f (.rail k s)) (hz : C.rail k s = 0) :
    G.pos (tag k.castSucc s) = G.pos (tag k.succ s) :=
  h.1.trans ((congrArg f ((rail_eq_zero_iff C k s).mp hz)).trans h.2.1.symm)

variable (C : DiskChain n) (i : Fin (n + 1)) (t : ℝ)

def suffixRotation : GateData n where
  disk k := { C.disk k with
    center := rotateAt (C.disk i).center (if i < k then t else 0) (C.disk k).center }
  pos
    | .source => C.pos .source
    | .sink => rotateAt (C.disk i).center t (C.pos .sink)
    | .gate j s =>
      rotateAt (C.disk i).center (if i ≤ j.castSucc then t else 0) (C.pos (.gate j s))

namespace suffixRotation

@[simp] theorem zero : suffixRotation C i 0 = GateData.ofChain C := by
  unfold suffixRotation GateData.ofChain
  congr 1
  · funext k
    simp
  · funext w
    cases w <;> simp

@[simp] theorem source : (suffixRotation C i t).pos .source = C.pos .source := rfl

@[simp] theorem sink : (suffixRotation C i t).pos .sink =
    rotateAt (C.disk i).center t (C.pos .sink) := rfl

@[simp] theorem radius (k : Fin (n + 1)) :
    ((suffixRotation C i t).disk k).radius = (C.disk k).radius := rfl

theorem center (k : Fin (n + 1)) :
    ((suffixRotation C i t).disk k).center =
      rotateAt (C.disk i).center (if i < k then t else 0) (C.disk k).center := rfl

theorem entrance (k : Fin (n + 1)) (s : Side) :
    (suffixRotation C i t).pos (tag k.castSucc s) =
      rotateAt (C.disk i).center (if i < k then t else 0) (C.pos (tag k.castSucc s)) := by
  cases k using Fin.cases with
  | zero => simp
  | succ j => simp only [Fin.castSucc_succ, tag_gate, ← Fin.le_castSucc_iff, suffixRotation]

theorem exit (k : Fin (n + 1)) (s : Side) :
    (suffixRotation C i t).pos (tag k.succ s) =
      rotateAt (C.disk i).center (if i ≤ k then t else 0) (C.pos (tag k.succ s)) := by
  cases k using Fin.lastCases with
  | last => rw [Fin.succ_last, tag_last, sink, ite_eq_left (Fin.le_last i)]
  | cast j => rw [tag_gate]; rfl

@[simp] theorem pivot : (suffixRotation C i t).disk i = C.disk i := by
  simp [suffixRotation]

@[simp] theorem pivot_entrance (s : Side) :
    (suffixRotation C i t).pos (tag i.castSucc s) = C.pos (tag i.castSucc s) := by
  simp [entrance]

@[simp] theorem pivot_exit (s : Side) :
    (suffixRotation C i t).pos (tag i.succ s) =
      rotateAt (C.disk i).center t (C.pos (tag i.succ s)) := by
  simp [exit]

theorem center_exit (k : Fin (n + 1)) :
    ((suffixRotation C i t).disk k).center =
      rotateAt (C.disk i).center (if i ≤ k then t else 0) (C.disk k).center := by
  rcases eq_or_ne i k with rfl | h
  · simp
  · simp only [center, h.le_iff_lt]

theorem incidence : GateIncidence (suffixRotation C i t) := by
  apply GateIncidence.of_endpoints
  · intro k s
    rw [Disk.mem_circle, entrance, center, dist_rotateAt, radius, ← Disk.mem_circle]
    exact C.entrance_on k s
  · intro k s
    rw [Disk.mem_circle, exit, center_exit, dist_rotateAt, radius, ← Disk.mem_circle]
    exact C.exit_on k s

theorem transports_rung (j : Fin n) :
    (suffixRotation C i t).Transports C
      (rotateAt (C.disk i).center (if i ≤ j.castSucc then t else 0)) (.rung j) :=
  ⟨rfl, rfl, trivial⟩

theorem transports_rail (k : Fin (n + 1)) (hk : k ≠ i) (s : Side) :
    (suffixRotation C i t).Transports C
      (rotateAt (C.disk i).center (if i < k then t else 0)) (.rail k s) := by
  refine ⟨entrance C i t k s, ?_, center C i t k⟩
  simp only [Edge.right, exit, hk.symm.le_iff_lt]

theorem keepsZeros (h : PositivePair C i) : (suffixRotation C i t).KeepsZeros C := by
  intro k s hz
  have hk : k ≠ i := by
    rintro rfl
    exact (h s).ne' hz
  exact (transports_rail C i t k hk s).coincident hz

theorem tendsto : GateTendsto (suffixRotation C i) (𝓝 0) C := by
  have hr (p : Pt) : Tendsto (fun t => rotateAt (C.disk i).center t p) (𝓝 0) (𝓝 p) := by
    simpa only [rotateAt_zero] using (hasDerivAt_rotateAt (C.disk i).center p 0).continuousAt.tendsto
  have hm (p : Pt) (q : Prop) [Decidable q] :
      Tendsto (fun t => rotateAt (C.disk i).center (if q then t else 0) p) (𝓝 0) (𝓝 p) := by
    by_cases hq : q
    · simpa only [ite_eq_left hq] using hr p
    · simp only [ite_eq_right hq, rotateAt_zero]
      exact tendsto_const_nhds
  refine ⟨fun k => ⟨hm _ (i < k), tendsto_const_nhds⟩, fun w => ?_⟩
  cases w with
  | source => exact tendsto_const_nhds
  | sink => exact hr _
  | gate j s => exact hm _ (i ≤ j.castSucc)

end suffixRotation

structure SuffixCompetitor (A : DiskChain n) : Prop where
  disk : A.disk = ((suffixRotation C i t).aligned (C.pos .source)).disk
  pos : A.pos = ((suffixRotation C i t).aligned (C.pos .source)).pos
  separation : A.L = suffixDistance C i t
  zeros : ∀ k s, A.rail k s = 0 ↔ C.rail k s = 0
  gate : ∀ k, A.g k = C.g k
  rail : ∀ k, k ≠ i → ∀ s, A.rail k s = C.rail k s

theorem exists_suffix_competitors (h : PositivePair C i) :
    ∃ A : ℝ → DiskChain n,
      (∀ e, Tendsto (fun t => (A t).weight e) (𝓝 0) (𝓝 (C.weight e))) ∧
      ∀ᶠ t in 𝓝 0, SuffixCompetitor C i t (A t) := by
  obtain ⟨A, hw, ha⟩ := (suffixRotation.tendsto C i).exists_aligned_chains_scaling
    (Eventually.of_forall (suffixRotation.incidence C i))
    (Eventually.of_forall fun t => suffixRotation.keepsZeros C i t h)
  refine ⟨A, hw, ?_⟩
  filter_upwards [ha] with t ht
  obtain ⟨hd, hp, _, hL, hz, hs⟩ := ht
  have fixed (e : Edge n) (u : ℝ)
      (he : (suffixRotation C i t).Transports C (rotateAt (C.disk i).center u) e) :
      (A t).weight e = C.weight e := by
    simpa only [Circle.norm_coe, one_mul] using hs _ _ (rotateAt_direct _ u) e he
  refine ⟨hd, hp, hL, hz, fun k => ?_, fun k hk s => ?_⟩
  · cases k using Fin.cases with
    | zero => rw [DiskChain.g_zero, DiskChain.g_zero]
    | succ k =>
      cases k using Fin.lastCases with
      | last => rw [Fin.succ_last, DiskChain.g_last, DiskChain.g_last]
      | cast j => exact fixed (.rung j) _ (suffixRotation.transports_rung C i t j)
  · exact fixed (.rail k s) _ (suffixRotation.transports_rail C i t k hk s)

namespace SuffixCompetitor

variable {C i t} {A : DiskChain n}

theorem initial (h : SuffixCompetitor C i 0 A) : A = C :=
  GateData.eq_chain_of_initial (suffixRotation.zero C i) h.disk h.pos

variable (h : SuffixCompetitor C i t A)
include h

theorem radius (k : Fin (n + 1)) : (A.disk k).radius = (C.disk k).radius := by
  rw [h.disk]
  rfl

theorem pivot_vectors (s : Side) :
    let o := (C.disk i).center
    let z : ℂ := terminalRotation (C.pos .source) (rotateAt o t (C.pos .sink))
    complexCoord (A.pos (tag i.castSucc s) - (A.disk i).center) =
        z * complexCoord (C.pos (tag i.castSucc s) - o) ∧
      complexCoord (A.pos (tag i.succ s) - (A.disk i).center) =
        z * (Circle.exp t : ℂ) * complexCoord (C.pos (tag i.succ s) - o) := by
  have he := (rotateAt_direct (C.disk i).center t).sub (C.pos (tag i.succ s)) (C.disk i).center
  rw [rotateAt_self] at he
  simp only [h.disk, h.pos, GateData.aligned, Disk.map, suffixRotation.source,
    suffixRotation.sink, suffixRotation.pivot, suffixRotation.pivot_entrance,
    suffixRotation.pivot_exit, realign_sub, he, mul_assoc, and_self]

theorem weight_eq (e : Edge n) (he : ∀ s, e ≠ .rail i s) : A.weight e = C.weight e := by
  cases e with
  | rung j => exact h.gate j.castSucc.succ
  | rail k s => exact h.rail k (fun hk => he s (congrArg (fun j => Edge.rail j s) hk)) s

end SuffixCompetitor

end DelaunayChains.SaturatedGates
