import DelaunayChains.DiskChain
import DelaunayChains.SaturatedGates.CrossingPath

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side SimpleGraph Filter Topology

variable {n : ℕ} {C : DiskChain n}

structure Balanced (C : DiskChain n) : Prop where
  end_eq : C.d (Fin.last (n + 1)) = 0
  gate_le : ∀ j : Fin n, |C.d j.castSucc.succ| ≤ C.g j.castSucc.succ

theorem Balanced.of_half_lengths (hend : C.d (Fin.last (n + 1)) = 0)
    (hg : ∀ i : Fin (n + 1), |C.d i.castSucc| ≤ 2 * C.h i.castSucc) : Balanced C := by
  refine ⟨hend, fun j => ?_⟩
  have h := hg j.succ
  rw [Fin.castSucc_succ, DiskChain.h] at h
  linarith only [h]

theorem Balanced.P_eq (h : Balanced C) (s : Side) :
    C.P = railSum C.weight s (Fin.last (n + 1)) := by
  have he := sub_eq_zero.mp h.end_eq
  have hu := P_eq_railSum C.weight C.weight_nonneg he h.gate_le
  cases s
  · exact hu
  · exact hu.trans he

def prefixLabel (C : DiskChain n) : Tag n → ℝ
  | .source => 0
  | .gate j s => railSum C.weight s j.castSucc.succ
  | .sink => C.P

theorem Balanced.prefixLabel_tag (h : Balanced C) (i : Fin (n + 2)) (s : Side) :
    prefixLabel C (tag i s) = railSum C.weight s i := by
  cases i using Fin.cases with
  | zero => simp [prefixLabel, railSum]
  | succ i =>
    cases i using Fin.lastCases with
    | last => rw [Fin.succ_last, tag_last]; exact h.P_eq s
    | cast j => rw [tag_gate]; rfl

theorem Balanced.prefixLabel_rail (h : Balanced C) (i : Fin (n + 1)) (s : Side) :
    prefixLabel C (tag i.succ s) - prefixLabel C (tag i.castSucc s) = C.rail i s := by
  simp [h.prefixLabel_tag, railSum, Fin.partialSum_succ, DiskChain.weight]

theorem Balanced.prefixLabel_edge (h : Balanced C) (e : Edge n) :
    |prefixLabel C e.left - prefixLabel C e.right| ≤ C.weight e := by
  cases e with
  | rail i s =>
    rw [Edge.left, Edge.right, abs_sub_comm, h.prefixLabel_rail]
    exact (abs_of_nonneg (C.weight_nonneg (.rail i s))).le
  | rung j => exact h.gate_le j

private theorem subdivision_interval {a b w : ℝ} (h : |a - b| ≤ w) :
    max a b - w / 2 ≤ min a b + w / 2 := by
  rw [abs_sub_comm, ← max_sub_min_eq_abs] at h
  linarith only [h]

private theorem incidence_bound (w : Edge n → ℝ) (f : Tag n → ℝ) (F : Edge n → ℝ)
    (h : ∀ e, max (f e.left) (f e.right) - w e / 2 ≤ F e ∧
      F e ≤ min (f e.left) (f e.right) + w e / 2) :
    ∀ a b, (graph n).Adj a b → Sum.elim f F b - Sum.elim f F a ≤ cost w a b := by
  rintro (v | e) (v' | e') ha
  · cases ha
  · change F e' - f v ≤ w e' / 2
    have hv : min (f e'.left) (f e'.right) ≤ f v := by
      rcases ha with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    linarith only [hv, (h e').2]
  · change f v' - F e ≤ w e / 2
    have hv : f v' ≤ max (f e.left) (f e.right) := by
      rcases ha with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith only [hv, (h e).1]
  · cases ha

theorem Balanced.prefixLabel_le_walkCost (h : Balanced C) {u v : Tag n}
    (p : (graph n).Walk (.inl u) (.inl v)) :
    prefixLabel C v - prefixLabel C u ≤ walkCost (cost C.weight) p := by
  let f := prefixLabel C
  let F (e : Edge n) := min (f e.left) (f e.right) + C.weight e / 2
  exact label_le_walkCost (cost C.weight) (Sum.elim f F)
    (incidence_bound C.weight f F (fun e => ⟨subdivision_interval (h.prefixLabel_edge e), le_rfl⟩)) p

theorem Balanced.prefix_dist (h : Balanced C) (i : Fin (n + 2)) (s : Side) :
    pathDist (graph n) (cost C.weight) (.inl .source) (.inl (tag i s)) = railSum C.weight s i := by
  obtain ⟨p, hp⟩ := exists_pure_walk C.weight s i
  refine le_antisymm ((pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p).trans_eq hp) ?_
  refine le_csInf ⟨_, Set.mem_range_self p⟩ ?_
  rintro _ ⟨q, rfl⟩
  have hq := h.prefixLabel_le_walkCost q
  rw [h.prefixLabel_tag, show prefixLabel C .source = 0 from rfl, sub_zero] at hq
  exact hq

private theorem walk_gap (w : Edge n → ℝ) (f : Tag n → ℝ)
    (hf : ∀ e, |f e.left - f e.right| ≤ w e) {u v : Tag n}
    {p : (graph n).Walk (.inl u) (.inl v)} {e : Edge n} (he : Sum.inr e ∈ p.support) :
    f v - f u + (w e - |f e.left - f e.right|) ≤ walkCost (cost w) p := by
  let lo (a : Edge n) := max (f a.left) (f a.right) - w a / 2
  let hi (a : Edge n) := min (f a.left) (f a.right) + w a / 2
  have bounds (a : Edge n) : lo a ≤ hi a := subdivision_interval (hf a)
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp he
  have hq := label_le_walkCost (cost w) (Sum.elim f hi)
    (incidence_bound w f hi (fun a => ⟨bounds a, le_rfl⟩)) q
  have hr := label_le_walkCost (cost w) (Sum.elim f lo)
    (incidence_bound w f lo (fun a => ⟨le_rfl, bounds a⟩)) r
  simp only [Sum.elim_inl, Sum.elim_inr, lo, hi] at hq hr
  rw [walkCost_append, abs_sub_comm, ← max_sub_min_eq_abs]
  linarith only [hq, hr]

theorem Balanced.gate_gap (h : Balanced C) (j : Fin n)
    {p : (graph n).Walk (.inl .source) (.inl .sink)} (hp : Sum.inr (.rung j) ∈ p.support) :
    C.P + (C.g j.castSucc.succ - |C.d j.castSucc.succ|) ≤ walkCost (cost C.weight) p := by
  simpa only [prefixLabel, sub_zero, Edge.left, Edge.right, DiskChain.weight, DiskChain.d]
    using walk_gap C.weight (prefixLabel C) h.prefixLabel_edge hp

theorem Balanced.exists_gate_path (h : Balanced C) (j : Fin n) :
    ∃ p : (graph n).Path (.inl .source) (.inl .sink),
      Sum.inr (.rung j) ∈ p.val.support ∧
      walkCost (cost C.weight) p.val = C.P + (C.g j.castSucc.succ - |C.d j.castSucc.succ|) := by
  rcases le_total (railSum C.weight upper j.castSucc.succ)
      (railSum C.weight lower j.castSucc.succ) with hle | hle
  · obtain ⟨p, hp, hc⟩ := exists_crossing_path j upper lower (by decide)
    refine ⟨p, hp, ?_⟩
    rw [hc, h.P_eq lower, DiskChain.d, abs_of_nonpos (sub_nonpos.mpr hle), DiskChain.weight]
    abel
  · obtain ⟨p, hp, hc⟩ := exists_crossing_path j lower upper (by decide)
    refine ⟨p, hp, ?_⟩
    rw [hc, h.P_eq upper, DiskChain.d, abs_of_nonneg (sub_nonneg.mpr hle), DiskChain.weight]
    abel

theorem Balanced.critical_iff (h : Balanced C) (j : Fin n) :
    Critical C.weight (.rung j) ↔ |C.d j.castSucc.succ| = C.g j.castSucc.succ := by
  constructor
  · rintro ⟨p, hp, hm⟩
    have hgap := h.gate_gap j hm
    rw [hp] at hgap
    change C.P + _ ≤ C.P at hgap
    exact le_antisymm (h.gate_le j) (by linarith only [hgap])
  · intro he
    obtain ⟨p, hp, hc⟩ := h.exists_gate_path j
    rw [he, sub_self, add_zero] at hc
    exact ⟨p, hc, hp⟩

theorem Balanced.isSigned_iff (h : Balanced C) :
    C.IsSigned ↔ ∀ j : Fin n, Critical C.weight (.rung j) :=
  ⟨fun hs j => (h.critical_iff j).mpr (hs.2 j),
    fun hc => ⟨h.end_eq, fun j => (h.critical_iff j).mp (hc j)⟩⟩

section Variation

variable {α : Type*} {l : Filter α} {w : α → Edge n → ℝ}

theorem tendsto_walkCost {w₀ : Edge n → ℝ}
    (hw : ∀ e, Tendsto (fun x => w x e) l (𝓝 (w₀ e)))
    {u v : Node n} (p : (graph n).Walk u v) :
    Tendsto (fun x => walkCost (cost (w x)) p) l (𝓝 (walkCost (cost w₀) p)) := by
  have hc (a b : Node n) :
      Tendsto (fun x => cost (w x) a b) l (𝓝 (cost w₀ a b)) := by
    cases a <;> cases b <;> simp only [cost]
    · exact tendsto_const_nhds
    · exact (hw _).div_const 2
    · exact (hw _).div_const 2
    · exact tendsto_const_nhds
  induction p with
  | nil => exact tendsto_const_nhds
  | @cons a b c hab p ih =>
    simp only [walkCost_cons]
    exact (hc a b).add ih

theorem Balanced.eventually_gate_gap (h : Balanced C) (j : Fin n)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ)
    (hw : ∀ e, Tendsto (fun x => w x e) l (𝓝 (C.weight e))) :
    ∀ᶠ x in l, ∀ p : (graph n).Path (.inl .source) (.inl .sink),
      Sum.inr (.rung j) ∈ p.val.support →
      railSum (w x) upper (Fin.last (n + 1)) < walkCost (cost (w x)) p.val := by
  classical
  have hu : Tendsto (fun x => railSum (w x) upper (Fin.last (n + 1))) l (𝓝 C.P) := by
    simp only [h.P_eq upper, railSum_last]
    exact tendsto_finsetSum _ fun i _ => hw (.rail i upper)
  refine eventually_all.mpr fun p => eventually_all.mpr fun hp => ?_
  exact hu.eventually_lt (tendsto_walkCost hw p.val)
    ((lt_add_of_pos_right _ (sub_pos.mpr hs)).trans_le (h.gate_gap j hp))

theorem Balanced.eventually_not_critical (h : Balanced C) (j : Fin n)
    (hs : |C.d j.castSucc.succ| < C.g j.castSucc.succ) {A : α → DiskChain n}
    (hA : ∀ e, Tendsto (fun x => (A x).weight e) l (𝓝 (C.weight e))) :
    ∀ᶠ x in l, ¬Critical (A x).weight (.rung j) := by
  filter_upwards [h.eventually_gate_gap j hs (w := fun x => (A x).weight) hA] with x hx
  rintro ⟨p, hp, hm⟩
  have hlt := hx p hm
  rw [hp] at hlt
  exact (P_le_railSum _ (A x).weight_nonneg upper).not_gt hlt

end Variation

end DelaunayChains.SaturatedGates
