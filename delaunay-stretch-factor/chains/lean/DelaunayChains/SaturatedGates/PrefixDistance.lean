import DelaunayChains.SaturatedGates.PrefixPath
import DelaunayChains.SaturatedGates.Wedge

noncomputable section
namespace DelaunayChains.SaturatedGates
open Ladder Side SimpleGraph

variable {n : ℕ} (C : DiskChain n)

def prefixDist (k : Fin (n + 2)) (s : Side) : ℝ :=
  sInf {x | ∃ p : (graph n).Walk (.inl .source) (.inl (tag k s)),
    InPrefix k p ∧ walkCost (cost C.weight) p = x}

theorem prefixDist_le_walkCost {k : Fin (n + 2)} {s : Side}
    {p : (graph n).Walk (.inl .source) (.inl (tag k s))} (hp : InPrefix k p) :
    prefixDist C k s ≤ walkCost (cost C.weight) p := by
  refine csInf_le ?_ ⟨p, hp, rfl⟩
  refine ⟨pathDist (graph n) (cost C.weight) (.inl .source) (.inl (tag k s)), ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact pathDist_le_walkCost _ (cost_nonneg _ C.weight_nonneg) q

theorem exists_shortest_prefix (k : Fin (n + 2)) (s : Side) :
    ∃ p : (graph n).Path (.inl .source) (.inl (tag k s)),
      InPrefix k p.val ∧ walkCost (cost C.weight) p.val = prefixDist C k s := by
  classical
  let S := {p : (graph n).Path (.inl .source) (.inl (tag k s)) | InPrefix k p.val}
  obtain ⟨q, hq⟩ := exists_prefix_walk k s
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image S (fun p => walkCost (cost C.weight) p.val)
    S.toFinite ⟨q.toPath, hq.bypass⟩
  refine ⟨p, hp, le_antisymm ?_ (prefixDist_le_walkCost C hp)⟩
  refine le_csInf ⟨_, q, hq, rfl⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact (hmin r.toPath hr.bypass).trans (walkCost_bypass_le _ (cost_nonneg _ C.weight_nonneg) r)

@[simp] theorem prefixDist_zero (s : Side) : prefixDist C 0 s = 0 := by
  obtain ⟨p, _, hp⟩ := exists_shortest_prefix C 0 s
  rw [← hp, (Walk.isPath_iff_nil.mp p.property).eq_nil]
  rfl

@[simp] theorem prefixDist_last (s : Side) : prefixDist C (Fin.last (n + 1)) s = C.P := by
  rw [prefixDist, tag_last]
  simp only [InPrefix.last, true_and, DiskChain.P, P, pathDist, Set.range]

theorem exists_prefix_extension (i : Fin (n + 1)) (t s : Side) :
    ∃ p : (graph n).Walk (.inl .source) (.inl (tag i.succ s)), InPrefix i.succ p ∧
      walkCost (cost C.weight) p =
        prefixDist C i.castSucc t + C.rail i t + (if t = s then 0 else C.g i.succ) := by
  obtain ⟨p, hp, hc⟩ := exists_shortest_prefix C i.castSucc t
  let q : (graph n).Walk (.inl .source) (.inl (tag i.succ t)) :=
    p.val.append (step (.rail i t))
  have hq : InPrefix i.succ q := InPrefix.append_rail (s := t) hp
  have hd : walkCost (cost C.weight) q = prefixDist C i.castSucc t + C.rail i t := by
    unfold q
    erw [walkCost_append, hc, walkCost_step]
    rfl
  by_cases h : t = s
  · subst s
    exact ⟨q, hq, by simp [hd]⟩
  obtain ⟨r, hr, he⟩ := exists_gate_walk C i.succ t s h
  exact ⟨q.append r.val, hq.append hr, by rw [walkCost_append, hd, he, ite_eq_right h]⟩

theorem prefixDist_le_rail (i : Fin (n + 1)) (s : Side) :
    prefixDist C i.succ s ≤ prefixDist C i.castSucc s + C.rail i s := by
  obtain ⟨p, hp, hc⟩ := exists_prefix_extension C i s s
  simpa using (prefixDist_le_walkCost C hp).trans_eq hc

theorem prefixDist_le_gate (k : Fin (n + 2)) (s : Side) :
    prefixDist C k s ≤ prefixDist C k (opposite s) + C.g k := by
  obtain ⟨p, hp, hc⟩ := exists_shortest_prefix C k (opposite s)
  obtain ⟨q, hq, hd⟩ := exists_gate_walk C k (opposite s) s (by cases s <;> decide)
  exact (prefixDist_le_walkCost C (hp.append hq)).trans_eq (by rw [walkCost_append, hc, hd])

theorem abs_prefixDist_sub_le (k : Fin (n + 2)) :
    |prefixDist C k upper - prefixDist C k lower| ≤ C.g k := by
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  exact ⟨prefixDist_le_gate C k upper, prefixDist_le_gate C k lower⟩

theorem prefixDist_succ (i : Fin (n + 1)) (s : Side) :
    prefixDist C i.succ s = min (prefixDist C i.castSucc s + C.rail i s)
      (prefixDist C i.castSucc (opposite s) + C.rail i (opposite s) + C.g i.succ) := by
  refine le_antisymm (le_min (prefixDist_le_rail C i s) ?_) ?_
  · obtain ⟨p, hp, hc⟩ := exists_prefix_extension C i (opposite s) s
    rw [ite_eq_right (show opposite s ≠ s by cases s <;> decide)] at hc
    exact (prefixDist_le_walkCost C hp).trans_eq hc
  obtain ⟨p, hp, hc⟩ := exists_shortest_prefix C i.succ s
  obtain ⟨t, q, hq, he⟩ := prefix_path_split C p.property hp
  rw [← hc, he]
  have hle := add_le_add (prefixDist_le_walkCost C hq) (le_refl (C.rail i t))
  by_cases h : t = s
  · subst t
    rw [ite_eq_left rfl, add_zero]
    exact (min_le_left _ _).trans hle
  · rw [ite_eq_right h]
    have ht : t = opposite s := by cases s <;> cases t <;> first | rfl | exact (h rfl).elim
    subst t
    exact (min_le_right _ _).trans (add_le_add hle le_rfl)

theorem prefixDist_recurrences (i : Fin (n + 1)) :
    prefixDist C i.succ upper = min (prefixDist C i.castSucc upper + C.rail i upper)
      (prefixDist C i.castSucc lower + C.rail i lower + 2 * C.h i.succ) ∧
    prefixDist C i.succ lower = min (prefixDist C i.castSucc lower + C.rail i lower)
      (prefixDist C i.castSucc upper + C.rail i upper + 2 * C.h i.succ) := by
  rw [DiskChain.h, mul_div_cancel₀ _ two_ne_zero]
  exact ⟨prefixDist_succ C i upper, prefixDist_succ C i lower⟩

end DelaunayChains.SaturatedGates
