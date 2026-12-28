module

public import DelaunayStretch.Criticality.PurePrefixes

@[expose] public noncomputable section

namespace DelaunayStretch
open Filter Ladder Side
open scoped Topology

variable {n : ℕ}

namespace Ladder

theorem gate_eq_tag_iff (j : Fin n) (s : Side) (l : Fin (n + 2)) (t : Side) :
    Tag.gate j s = tag l t ↔ l = j.castSucc.succ ∧ t = s := by
  rw [eq_comm]
  constructor
  · intro h
    have hl : l = j.castSucc.succ := (level_tag l t).symm.trans (congrArg Tag.level h)
    subst l
    exact ⟨rfl, (Tag.gate.inj ((tag_gate j t).symm.trans h)).2⟩
  · rintro ⟨rfl, rfl⟩
    exact tag_gate _ _

theorem gate_adj_iff (j : Fin n) (s : Side) (x : Node n) :
    (graph n).Adj (.inl (.gate j s)) x ↔
      x = .inr (.rail j.castSucc s) ∨ x = .inr (.rail j.succ s) ∨ x = .inr (.rung j) := by
  rcases x with a | (⟨i, t⟩ | k)
  · simp [graph]
  · have h : i.castSucc = j.castSucc.succ ↔ i = j.succ := by
      rw [← Fin.castSucc_succ, Fin.castSucc_inj]
    change (Tag.gate j s = tag i.castSucc t ∨ Tag.gate j s = tag i.succ t) ↔ _
    simp [gate_eq_tag_iff, h, or_comm]
  · cases s <;> simp [graph, Edge.left, Edge.right, eq_comm]

variable {q : TerminalPath n} {j : Fin n} {s : Side}

theorem rail_succ_mem_of_rung_notMem (hn : Edge.rung j ∉ usedEdges q.val)
    (hs : Edge.rail j.castSucc s ∈ usedEdges q.val) :
    Edge.rail j.succ s ∈ usedEdges q.val := by
  obtain ⟨p, r, he⟩ := rail_decomposition hs
  have hr : ¬ r.Nil := SimpleGraph.Walk.not_nil_of_ne (by simp)
  have hx := (gate_adj_iff j s r.snd).mp (by rw [← tag_gate]; exact r.adj_snd hr)
  have ht := r.snd_mem_tail_support hr
  have hm : r.snd ∈ q.val.support := by
    erw [he, SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr (List.mem_of_mem_tail ht)
  rcases hx with h | h | h
  · have hp := q.property
    rw [he] at hp
    rw [h] at ht
    exact (((SimpleGraph.Walk.isPath_append _ _).mp hp).2.2
      ((SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr (mem_support_step _))) ht).elim
  · exact mem_usedEdges.mpr (h ▸ hm)
  · exact (hn (mem_usedEdges.mpr (h ▸ hm))).elim

def throughLength (w : Edge n → ℝ) (j : Fin n) (s : Side) : ℝ :=
  w (.rail j.castSucc s) + w (.rail j.succ s)

structure AgreeOffGate (w v : Edge n → ℝ) (j : Fin n) : Prop where
  rail : ∀ i, i ≠ j.castSucc → i ≠ j.succ → ∀ s, v (.rail i s) = w (.rail i s)
  rung : ∀ k, k ≠ j → v (.rung k) = w (.rung k)

variable {w v : Edge n → ℝ}

theorem throughLength_sub (w v : Edge n → ℝ) (j : Fin n) (s : Side) :
    throughLength v j s - throughLength w j s =
      (v (.rail j.castSucc s) - w (.rail j.castSucc s)) +
      (v (.rail j.succ s) - w (.rail j.succ s)) :=
  add_sub_add_comm _ _ _ _

theorem pathIncrement_eq_throughLength (hn : Edge.rung j ∉ usedEdges q.val)
    (hs : Edge.rail j.castSucc s ∈ usedEdges q.val) (h : AgreeOffGate w v j) :
    pathIncrement w v q = throughLength v j s - throughLength w j s := by
  have ht := rail_succ_mem_of_rung_notMem hn hs
  rw [pathIncrement_eq_sum, throughLength_sub]
  refine Finset.sum_eq_add_of_mem _ _ hs ht (fun he => j.castSucc_lt_succ.ne
    (Edge.rail.inj he).1) ?_
  rintro (⟨i, t⟩ | k) he ⟨h₁, h₂⟩
  · refine sub_eq_zero.mpr (h.rail i ?_ ?_ t)
    · rintro rfl
      exact h₁ (congrArg (Edge.rail _) (rail_side_eq he hs))
    · rintro rfl
      exact h₂ (congrArg (Edge.rail _) (rail_side_eq he ht))
  · exact sub_eq_zero.mpr (h.rung k (by rintro rfl; exact hn he))

theorem pathIncrement_purePath (h : AgreeOffGate w v j) (s : Side) :
    pathIncrement w v (purePath s) = throughLength v j s - throughLength w j s :=
  pathIncrement_eq_throughLength (by simp) (by simp) h

theorem Active.pathIncrement_eq_throughLength (hq : Active w q)
    (hn : ¬ Critical w (.rung j)) (hs : Edge.rail j.castSucc s ∈ usedEdges q.val)
    (h : AgreeOffGate w v j) :
    pathIncrement w v q = throughLength v j s - throughLength w j s :=
  Ladder.pathIncrement_eq_throughLength (not_critical_iff.mp hn q hq) hs h

theorem isLeast_pathIncrement_of_unused_gate (hn : ¬ Critical w (.rung j))
    (hc : ∀ s, Critical w (.rail j.castSucc s)) (h : AgreeOffGate w v j) :
    IsLeast (pathIncrement w v '' {q | Active w q})
      (min (throughLength v j upper - throughLength w j upper)
        (throughLength v j lower - throughLength w j lower)) :=
  isLeast_pathIncrement_of_critical_rails
    (Δ := fun s => throughLength v j s - throughLength w j s) hc
    fun _ hq _ hs => hq.pathIncrement_eq_throughLength hn hs h

variable {ι : Type*} {l : Filter ι} {W : ι → Edge n → ℝ}
  (ht : Tendsto W l (𝓝 w)) (hw : ∀ e, 0 ≤ w e) (hW : ∀ᶠ t in l, ∀ e, 0 ≤ W t e)
  (hn : ¬ Critical w (.rung j)) (hc : ∀ s, Critical w (.rail j.castSucc s))
  (h : ∀ᶠ t in l, AgreeOffGate w (W t) j)
include ht hw hW hn hc h

theorem eventuallyEq_P_sub_of_unused_gate :
    (fun t => P (W t) - P w) =ᶠ[l] fun t =>
      min (throughLength (W t) j upper - throughLength w j upper)
        (throughLength (W t) j lower - throughLength w j lower) := by
  filter_upwards [eventually_isLeast_pathIncrement ht hw hW, h] with t hl he
  exact hl.unique (isLeast_pathIncrement_of_unused_gate hn hc he)

end Ladder

namespace DiskChain

variable (C : DiskChain n) (j : Fin n)

theorem throughLength_eq (s : Side) :
    throughLength C.weight j s = C.rail j.castSucc s + C.rail j.succ s := rfl

namespace Motion

variable {T : Type*} [TopologicalSpace T] [Zero T] {C : DiskChain n}
  (M : C.Motion T) {j : Fin n} {t : T} {l : Filter T}

def throughIncrement (t : T) (j : Fin n) (s : Side) : ℝ :=
  throughLength (M.weight t) j s - throughLength C.weight j s

theorem throughIncrement_eq (t : T) (j : Fin n) (s : Side) :
    M.throughIncrement t j s =
      (M.weight t (.rail j.castSucc s) - C.rail j.castSucc s) +
      (M.weight t (.rail j.succ s) - C.rail j.succ s) :=
  throughLength_sub C.weight (M.weight t) j s

theorem agreeOffGate_of_rigid (ha : M.Admissible t)
    (h : ∀ i, i ≠ j.castSucc → i ≠ j.succ → ∃ e, M.RigidAt t i e) :
    AgreeOffGate C.weight (M.weight t) j where
  rail i h₁ h₂ := by
    obtain ⟨_, hi⟩ := h i h₁ h₂
    exact hi.weight_rail ha
  rung k hk := by
    rcases hk.lt_or_gt with hlt | hgt
    · have hkj := Fin.castSucc_lt_castSucc_iff.mpr hlt
      obtain ⟨_, hi⟩ := h k.castSucc hkj.ne (hkj.trans j.castSucc_lt_succ).ne
      exact hi.exit.weight_rung
    · have hjk := Fin.succ_lt_succ_iff.mpr hgt
      obtain ⟨_, hi⟩ := h k.succ (j.castSucc_lt_succ.trans hjk).ne' hjk.ne'
      exact hi.entrance.weight_rung

end Motion
end DiskChain
end DelaunayStretch
