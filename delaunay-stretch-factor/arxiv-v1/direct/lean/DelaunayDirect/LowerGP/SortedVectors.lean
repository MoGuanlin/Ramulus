module

public import DelaunayDirect.LowerGP.RhombusSort
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace DelaunayDirect.LowerGP

open Real Set

variable {h φ θ : ℝ} {w v : List ℝ}

theorem Face.Walk.sum_displacement {ι : Type*} {s : ι → Site} {i j : ι} {fs : List (Face ι)}
    (p : Walk i fs j) (hb : List.Forall₂ (fun G α => (G.map s).HasBearing h α) fs v) :
    (v.map (displacement h)).sum = (s j).point - (s i).point := by
  induction p generalizing v with
  | nil => rw [List.forall₂_nil_left_iff.mp hb, List.map_nil, List.sum_nil, sub_self]
  | cons G _ ih =>
    obtain ⟨α, t, ha, ht, rfl⟩ := List.forall₂_cons_left_iff.mp hb
    rw [List.map_cons, List.sum_cons, ih ht, ← ha.vector]
    exact sub_add_sub_cancel' (s G.dst).point (s G.src).point _

structure SortedVectors (h : ℝ) (v : List ℝ) : Prop where
  pos : 0 < h
  order : v.Pairwise (· ≥ ·)
  range : ∀ α ∈ v, α ∈ Ioo (-(2 * π)) 0
  closed : (v.map (displacement h)).sum = 0
  noncollinear : ∃ α ∈ v, ∃ β ∈ v, det₂ (displacement h α) (displacement h β) ≠ 0

namespace RhombusSort.Sorted

variable {n : ℕ} {S : CoreStrip n} {D : RhombusSort S}

theorem sum_displacement (H : D.Sorted h w v) : (v.map (displacement h)).sum = 0 := by
  rw [H.built.closed.sum_displacement H.bearings, sub_self]

variable {R : ODERootData} {K : ℕ} {F : FixedBlocks R h K} {he : Even K}
    {V : ClosingFan.Valid h (dist F.last.path.P₀.A F.last.path.P₀.B)}
    (H : D.Sorted h (F.boundaryWord he V) v)

include H

theorem join_det_neg :
    -(2 * π) + InitialFan.d h ∈ v ∧ -InitialFan.d h ∈ v ∧
    det₂ (displacement h (-(2 * π) + InitialFan.d h))
      (displacement h (-InitialFan.d h)) < 0 := by
  have ha := F.boundaryWord_last he V
  have hb := F.boundaryWord_head he V
  refine ⟨H.steps.perm.mem_iff.mp (List.mem_of_mem_getLast? ha),
    H.steps.perm.mem_iff.mp (List.mem_of_mem_head? hb), ?_⟩
  have ht := (F.top_turn he V ha hb).2
  rw [det₂_displacement, ← sin_sub_two_pi, sub_right_comm]
  exact mul_neg_of_pos_of_neg (mul_pos H.built.mesh.1 H.built.mesh.1)
    (sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1)

theorem vectors : SortedVectors h v := by
  obtain ⟨ha, hb, hd⟩ := H.join_det_neg
  exact ⟨H.built.mesh.1, H.order, H.range, H.sum_displacement, _, ha, _, hb, hd.ne⟩

end RhombusSort.Sorted

def leftProjection (h φ θ : ℝ) : ℝ := det₂ (displacement 1 φ) (displacement h θ)

theorem leftProjection_eq_sin (h φ θ : ℝ) : leftProjection h φ θ = h * sin (θ - φ) := by
  rw [leftProjection, det₂_displacement, one_mul]

@[simp] theorem leftProjection_self (h φ : ℝ) : leftProjection h φ φ = 0 := by
  simp [leftProjection_eq_sin]

theorem leftProjection_antipode (h φ : ℝ) : leftProjection h φ (φ - π) = 0 := by
  rw [leftProjection_eq_sin, sub_right_comm, sub_self, zero_sub, sin_neg, sin_pi,
    neg_zero, mul_zero]

theorem leftProjection_sign (hh : 0 < h) (ht : θ ∈ Ioo (φ - 2 * π) φ) :
    (leftProjection h φ θ < 0 ↔ φ - π < θ) ∧
    (leftProjection h φ θ = 0 ↔ θ = φ - π) ∧
    (0 < leftProjection h φ θ ↔ θ < φ - π) := by
  rcases lt_trichotomy θ (φ - π) with hlt | rfl | hgt
  · have hp : 0 < leftProjection h φ θ := by
      rw [leftProjection_eq_sin, ← sin_add_two_pi]
      exact mul_pos hh (sin_pos_of_pos_of_lt_pi (by linarith only [ht.1]) (by linarith only [hlt]))
    exact ⟨iff_of_false hp.not_gt hlt.not_gt, iff_of_false hp.ne' hlt.ne, iff_of_true hp hlt⟩
  · simp [leftProjection_antipode]
  · have hn : leftProjection h φ θ < 0 := by
      rw [leftProjection_eq_sin]
      exact mul_neg_of_pos_of_neg hh
        (sin_neg_of_neg_of_neg_pi_lt (sub_neg.mpr ht.2) (by linarith only [hgt]))
    exact ⟨iff_of_true hn hgt, iff_of_false hn.ne hgt.ne', iff_of_false hn.not_gt hgt.not_gt⟩

theorem det₂_add_right (u a b : Point) : det₂ u (a + b) = det₂ u a + det₂ u b := by
  simp only [det₂, PiLp.add_apply]
  ring

theorem sum_leftProjection_eq (h φ : ℝ) (v : List ℝ) :
    (v.map (leftProjection h φ)).sum = det₂ (displacement 1 φ) (v.map (displacement h)).sum := by
  induction v with
  | nil => simp [det₂]
  | cons θ t ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      det₂_add_right, ih, leftProjection]

namespace SortedVectors

variable (H : SortedVectors h v)
include H

theorem sum_leftProjection (φ : ℝ) : (v.map (leftProjection h φ)).sum = 0 := by
  rw [sum_leftProjection_eq, H.closed]
  simp [det₂]

theorem exists_nonzero_projection (φ : ℝ) : ∃ θ ∈ v, leftProjection h φ θ ≠ 0 := by
  by_contra! hz
  obtain ⟨α, ha, β, hb, hd⟩ := H.noncollinear
  have hs (θ : ℝ) (ht : θ ∈ v) : sin (θ - φ) = 0 := by
    have he := hz θ ht
    rwa [leftProjection_eq_sin, mul_eq_zero, or_iff_right H.pos.ne'] at he
  apply hd
  rw [det₂_displacement, ← sub_sub_sub_cancel_right β α φ, sin_sub, hs β hb, hs α ha]
  simp

theorem projection_signs (φ : ℝ) :
    (∃ θ ∈ v, leftProjection h φ θ < 0) ∧ (∃ θ ∈ v, 0 < leftProjection h φ θ) := by
  obtain ⟨θ, ht, hn⟩ := H.exists_nonzero_projection φ
  constructor
  · by_contra! hp
    have hlt := List.sum_lt_sum (fun _ => 0) (leftProjection h φ) hp
      ⟨θ, ht, (hp θ ht).lt_of_ne hn.symm⟩
    rw [List.sum_map_zero, H.sum_leftProjection] at hlt
    exact lt_irrefl _ hlt
  · by_contra! hm
    have hlt := List.sum_lt_sum (leftProjection h φ) (fun _ => 0) hm
      ⟨θ, ht, (hm θ ht).lt_of_ne hn⟩
    rw [List.sum_map_zero, H.sum_leftProjection] at hlt
    exact lt_irrefl _ hlt

end SortedVectors

private theorem split_decreasing (hv : v.Pairwise (· ≥ ·)) (φ : ℝ) :
    ∃ (l : List ℝ) (m : ℕ) (r : List ℝ), v = l ++ (List.replicate m φ ++ r) ∧
      (∀ θ ∈ l, φ < θ) ∧ (∀ θ ∈ r, θ < φ) := by
  induction v with
  | nil => exact ⟨[], 0, [], rfl, by simp, by simp⟩
  | cons θ v ih =>
    obtain ⟨ht, hv⟩ := List.pairwise_cons.mp hv
    rcases lt_or_ge θ φ with h | h
    · exact ⟨[], 0, θ :: v, rfl, by simp,
        List.forall_mem_cons.mpr ⟨h, fun α ha => lt_of_le_of_lt (ht α ha) h⟩⟩
    obtain ⟨l, m, r, rfl, hl, hr⟩ := ih hv
    rcases h.eq_or_lt with rfl | h
    · have he : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun α ha =>
        (hl α ha).not_ge (ht α (List.mem_append_left _ ha))
      subst l
      exact ⟨[], m + 1, r, by simp [List.replicate_succ], hl, hr⟩
    · exact ⟨θ :: l, m, r, rfl, List.forall_mem_cons.mpr ⟨h, hl⟩, hr⟩

structure DirectionRun (v : List ℝ) (φ : ℝ) where
  before : List ℝ
  count : ℕ
  after : List ℝ
  split : v = before ++ (List.replicate count φ ++ after)
  pos : 0 < count
  higher : ∀ θ ∈ before, φ < θ
  lower : ∀ θ ∈ after, θ < φ

theorem SortedVectors.exists_run (H : SortedVectors h v) (hp : φ ∈ v) :
    Nonempty (DirectionRun v φ) := by
  obtain ⟨l, m, r, he, hl, hr⟩ := split_decreasing H.order φ
  refine ⟨⟨l, m, r, he, ?_, hl, hr⟩⟩
  rw [he, List.mem_append, List.mem_append] at hp
  rcases hp with ha | hm | hb
  · exact (lt_irrefl _ (hl φ ha)).elim
  · exact Nat.pos_of_ne_zero (List.mem_replicate.mp hm).1
  · exact (lt_irrefl _ (hr φ hb)).elim

namespace DirectionRun

variable (T : DirectionRun v φ)

def lifted : List ℝ := T.after ++ T.before.map (· - 2 * π)

include T in
theorem mem : φ ∈ v := by
  rw [T.split]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_replicate.mpr ⟨T.pos.ne', rfl⟩))

theorem lifted_spec (H : SortedVectors h v) :
    T.lifted.Pairwise (· ≥ ·) ∧ ∀ θ ∈ T.lifted, θ ∈ Ioo (φ - 2 * π) φ := by
  have hp := H.range φ T.mem
  have ho := H.order
  have hb := H.range
  rw [T.split, List.pairwise_append, List.pairwise_append] at ho
  rw [T.split, List.forall_mem_append, List.forall_mem_append] at hb
  obtain ⟨hl, ⟨_, hr, _⟩, _⟩ := ho
  obtain ⟨a, _, b⟩ := hb
  simp only [lifted, List.pairwise_append, List.pairwise_map, List.forall_mem_append,
    List.forall_mem_map]
  refine ⟨⟨hr, hl.imp (fun hle => sub_le_sub_right hle _), ?_⟩, ?_, ?_⟩
  · intro α ha β hb
    linarith only [(b α ha).1, (a β hb).2]
  · exact fun θ ht => ⟨by linarith only [hp.2, (b θ ht).1], T.lower θ ht⟩
  · exact fun θ ht => ⟨sub_lt_sub_right (T.higher θ ht) _,
      by linarith only [hp.1, (a θ ht).2]⟩

theorem lifted_projections (h : ℝ) :
    T.lifted.map (leftProjection h φ) = (T.after ++ T.before).map (leftProjection h φ) := by
  rw [lifted, List.map_append, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro θ _
  rw [Function.comp_apply, leftProjection_eq_sin, sub_right_comm, sin_sub_two_pi,
    leftProjection_eq_sin]

theorem sum_leftProjection (H : SortedVectors h v) :
    ((T.after ++ T.before).map (leftProjection h φ)).sum = 0 := by
  have hs := H.sum_leftProjection φ
  rw [T.split] at hs
  simpa [List.sum_append, add_comm] using hs

theorem projection_signs (H : SortedVectors h v) :
    let xs := (T.after ++ T.before).map (leftProjection h φ)
    (∃ x ∈ xs, x < 0) ∧ (∃ x ∈ xs, 0 < x) := by
  have hm {θ : ℝ} (ht : θ ∈ v) (hn : leftProjection h φ θ ≠ 0) :
      leftProjection h φ θ ∈ (T.after ++ T.before).map (leftProjection h φ) := by
    apply List.mem_map_of_mem
    rw [T.split, List.mem_append, List.mem_append] at ht
    rcases ht with ha | he | hb
    · exact List.mem_append_right _ ha
    · exact (hn ((List.eq_of_mem_replicate he).symm ▸ leftProjection_self h φ)).elim
    · exact List.mem_append_left _ hb
  obtain ⟨⟨α, ha, hn⟩, ⟨β, hb, hp⟩⟩ := H.projection_signs φ
  exact ⟨⟨_, hm ha hn.ne, hn⟩, ⟨_, hm hb hp.ne', hp⟩⟩

theorem projection_blocks (H : SortedVectors h v) :
    ∃ (a : List ℝ) (m : ℕ) (b : List ℝ),
      (T.after ++ T.before).map (leftProjection h φ) = a ++ (List.replicate m 0 ++ b) ∧
      a ≠ [] ∧ b ≠ [] ∧ (∀ x ∈ a, x < 0) ∧ (∀ x ∈ b, 0 < x) := by
  obtain ⟨ho, hrange⟩ := T.lifted_spec H
  obtain ⟨l, m, r, he, hl, hr⟩ := split_decreasing ho (φ - π)
  rw [he, List.forall_mem_append, List.forall_mem_append] at hrange
  have ha : ∀ x ∈ l.map (leftProjection h φ), x < 0 := by
    rw [List.forall_mem_map]
    exact fun θ ht => (leftProjection_sign H.pos (hrange.1 θ ht)).1.mpr (hl θ ht)
  have hb : ∀ x ∈ r.map (leftProjection h φ), 0 < x := by
    rw [List.forall_mem_map]
    exact fun θ ht => (leftProjection_sign H.pos (hrange.2.2 θ ht)).2.2.mpr (hr θ ht)
  have hs : (T.after ++ T.before).map (leftProjection h φ) =
      l.map (leftProjection h φ) ++ (List.replicate m 0 ++ r.map (leftProjection h φ)) := by
    rw [← T.lifted_projections, he, List.map_append, List.map_append, List.map_replicate,
      leftProjection_antipode]
  refine ⟨_, m, _, hs, ?_, ?_, ha, hb⟩
  · obtain ⟨x, hx, hn⟩ := (T.projection_signs H).1
    rw [hs, List.mem_append, List.mem_append] at hx
    rcases hx with h | h | h
    · exact List.ne_nil_of_mem h
    · exact (hn.ne (List.eq_of_mem_replicate h)).elim
    · exact (hn.not_gt (hb x h)).elim
  · obtain ⟨x, hx, hp⟩ := (T.projection_signs H).2
    rw [hs, List.mem_append, List.mem_append] at hx
    rcases hx with h | h | h
    · exact (hp.not_gt (ha x h)).elim
    · exact (hp.ne' (List.eq_of_mem_replicate h)).elim
    · exact List.ne_nil_of_mem h

end DirectionRun

end DelaunayDirect.LowerGP
