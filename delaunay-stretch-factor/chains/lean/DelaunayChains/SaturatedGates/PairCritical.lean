import DelaunayChains.Interfaces
import DelaunayChains.SaturatedGates.ForwardPath
import DelaunayChains.SaturatedGates.PivotRails

noncomputable section
namespace DelaunayChains.SaturatedGates
open Filter Topology Ladder SimpleGraph Interfaces

variable {n : ℕ} {C A : DiskChain n} {i : Fin (n + 1)} {s : Side}

section Gap

variable {α : Type*} {l : Filter α} {F : α → DiskChain n} {e : Edge n}

theorem eventually_unused_gap (he : ¬Critical C.weight e)
    (hw : ∀ a, Tendsto (fun t => (F t).weight a) l (𝓝 (C.weight a)))
    {b : α → ℝ} (hb : Tendsto b l (𝓝 C.P)) :
    ∀ᶠ t in l, ∀ p : (graph n).Path (.inl .source) (.inl .sink),
      Sum.inr e ∈ p.val.support → b t < walkCost (cost (F t).weight) p.val := by
  classical
  refine eventually_all.mpr fun p => eventually_all.mpr fun hp => ?_
  have hle : C.P ≤ walkCost (cost C.weight) p.val :=
    pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) p.val
  exact hb.eventually_lt (tendsto_walkCost (w := fun t => (F t).weight) hw p.val)
    (lt_of_le_of_ne hle fun h => he ⟨p, h.symm, hp⟩)

theorem eventually_unused (he : ¬Critical C.weight e)
    (hw : ∀ a, Tendsto (fun t => (F t).weight a) l (𝓝 (C.weight a))) :
    ∀ᶠ t in l, ¬Critical (F t).weight e := by
  obtain ⟨q, hq⟩ := exists_shortest _ C.weight_nonneg
  have hb : Tendsto (fun t => walkCost (cost (F t).weight) q.val) l (𝓝 C.P) := by
    rw [DiskChain.P, ← hq]
    exact tendsto_walkCost (w := fun t => (F t).weight) hw q.val
  filter_upwards [eventually_unused_gap he hw hb] with t ht
  rintro ⟨p, hp, hm⟩
  have hlt := ht p hm
  rw [hp] at hlt
  exact (pathDist_le_walkCost _ (cost_nonneg _ (F t).weight_nonneg) q.val).not_gt hlt

end Gap

theorem eq_opposite_of_ne {r : Side} (h : s ≠ r) : r = opposite s := by
  cases s <;> cases r <;> first | rfl | exact (h rfl).elim

theorem walkCost_of_avoids_rail {w w' : Edge n → ℝ}
    (hw : ∀ e, (∀ r, e ≠ .rail i r) → w' e = w e)
    (p : (graph n).Path (.inl .source) (.inl .sink))
    (hs : Sum.inr (.rail i s) ∉ p.val.support) :
    walkCost (cost w') p.val = walkCost (cost w) p.val +
      (w' (.rail i (opposite s)) - w (.rail i (opposite s))) := by
  obtain ⟨r, ⟨q, u, hp⟩, hr⟩ := terminal_forward p i
  have hside := eq_opposite_of_ne (mt (hr s).mpr hs)
  subst r
  have outside {a b : Tag n} {v : (graph n).Walk (.inl a) (.inl b)}
      (hv : v.IsSubwalk p.val) (ho : column b ≤ i.val ∨ i.val < column a) :
      walkCost (cost w') v = walkCost (cost w) v := by
    rw [← one_mul (walkCost (cost w) v)]
    refine walkCost_eq_mul_of_support v fun e he => ?_
    rw [one_mul]
    apply hw e
    rintro t rfl
    have hb := subwalk_edge_bounds p hv he
    simp only [Edge.left, Edge.right, column_tag, Fin.val_castSucc, Fin.val_succ] at hb
    omega
  have hq : q.IsSubwalk p.val := by
    rw [← Walk.append_assoc] at hp
    exact Walk.isSubwalk_of_append_left hp
  have left := outside hq (.inl (by simp [Edge.left]))
  have right := outside (Walk.isSubwalk_of_append_right hp) (.inr (by simp [Edge.right]))
  simp only [hp, walkCost_append, walkCost_step, left, right]
  abel

theorem P_change_of_unused_rail (hw : ∀ e, (∀ r, e ≠ .rail i r) → A.weight e = C.weight e)
    (hc : ¬Critical C.weight (.rail i s)) (ha : ¬Critical A.weight (.rail i s)) :
    A.P = C.P + (A.rail i (opposite s) - C.rail i (opposite s)) := by
  obtain ⟨p, hp⟩ := exists_shortest _ C.weight_nonneg
  obtain ⟨q, hq⟩ := exists_shortest _ A.weight_nonneg
  have hp' : Sum.inr (.rail i s) ∉ p.val.support := fun h => hc ⟨p, hp, h⟩
  have hq' : Sum.inr (.rail i s) ∉ q.val.support := fun h => ha ⟨q, hq, h⟩
  have h₁ := pathDist_le_walkCost _ (cost_nonneg _ A.weight_nonneg) p.val
  have h₂ := pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) q.val
  rw [walkCost_of_avoids_rail hw p hp', hp] at h₁
  rw [walkCost_of_avoids_rail hw q hq'] at hq
  exact le_antisymm h₁ ((add_le_add h₂ le_rfl).trans_eq hq)

theorem eventually_affine_of_unused {F : ℝ → DiskChain n} (h : PositivePair C i)
    (hu : ¬Critical C.weight (.rail i s))
    (hw : ∀ e, Tendsto (fun t => (F t).weight e) (𝓝 0) (𝓝 (C.weight e)))
    (hF : ∀ᶠ t in 𝓝 0, SuffixCompetitor C i t (F t)) :
    ∀ᶠ t in 𝓝 0, (F t).P = C.P + arcDirection (opposite s) * (C.disk i).radius * t := by
  filter_upwards [hF, eventually_unused hu hw,
    eventually_pivot_rail (opposite s) (h _) hF] with t ht htu htinc
  rw [P_change_of_unused_rail ht.weight_eq hu htu, htinc, add_sub_cancel_left]

theorem PositivePair.critical (h : PositivePair C i) (B : MaximalChainContract)
    {N : ℕ} (hn : n ≤ N) (hmax : C.P = B.K_cap N * C.L) (s : Side) :
    Critical C.weight (.rail i s) := by
  by_contra hu
  have hK : 0 < B.K_cap N := (mul_pos_iff_of_pos_right C.L_pos).mp
    ((C.L_pos.trans_le C.L_le_P).trans_eq hmax)
  obtain ⟨F, hw, hF⟩ := exists_suffix_competitors C i h
  apply suffixDistance_no_affine_bound C i hK hmax (arcDirection (opposite s) * (C.disk i).radius)
  filter_upwards [hF, eventually_affine_of_unused h hu hw hF] with t ht hP
  rw [← hP, ← ht.separation]
  exact B.le_K_cap N n hn (F t)

theorem wedge_of_unused_positive (B : MaximalChainContract) {N : ℕ}
    (hn : n ≤ N) (hmax : C.P = B.K_cap N * C.L)
    (hp : 0 < C.rail i s) (hu : ¬Critical C.weight (.rail i s)) :
    Wedge C i (opposite s) := by
  rcases positive_pair_or_wedge C i with h | ⟨r, hr⟩
  · exact (hu (h.critical B hn hmax s)).elim
  · have hne : s ≠ r := by
      rintro rfl
      exact hp.ne' hr.zero
    exact eq_opposite_of_ne hne ▸ hr

end DelaunayChains.SaturatedGates
