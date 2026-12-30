import DelaunayDirect.MinimalFailure.Variations
import DelaunayDirect.MinimalFailure.LocalFeasibility
import DelaunayDirect.MinimalFailure.SuffixPrices
import DelaunayDirect.MinimalFailure.AngleVariation
import DelaunayDirect.MinimalFailure.JumpPropagation
import DelaunayDirect.MinimalFailure.JumpReconstruction

namespace DelaunayDirect.MinimalFailure
open Real Scaled Coordinates
noncomputable section

namespace JumpPropagation

variable {p : List Bool}

abbrev Saturated (u : Row p) :=
  {j : Trial p // |(Variations.base p u).ratio j.1.castSucc| = 1}

abbrev FaceGroup (u : Row p) := Option (Saturated u)

theorem group_count (u : Row p) :
    Fintype.card (FaceGroup u) = Fintype.card (Saturated u) + 1 :=
  Fintype.card_option

def groupEnd (u : Row p) : FaceGroup u → Fin (p.length + 1)
  | some j => j.1.1.castSucc
  | none => Fin.last p.length

theorem groupEnd_injective (u : Row p) : Function.Injective (groupEnd u) := by
  rintro (_ | j) (_ | k) he
  · rfl
  · exact (k.1.1.castSucc_ne_last he.symm).elim
  · exact (j.1.1.castSucc_ne_last he).elim
  · exact congrArg some (Subtype.ext (Subtype.ext (Fin.castSucc_inj.mp he)))

private theorem exists_group (u : Row p) (a : Fin (p.length + 1)) :
    ∃ g : FaceGroup u, a ≤ groupEnd u g ∧
      ∀ b, a ≤ groupEnd u b → groupEnd u g ≤ groupEnd u b :=
  Set.exists_min_image {g | a ≤ groupEnd u g} (groupEnd u) (Set.toFinite _) ⟨none, Fin.le_last a⟩

def groupOf (u : Row p) (a : Fin (p.length + 1)) : FaceGroup u :=
  (exists_group u a).choose

theorem groupOf_spec (u : Row p) (a : Fin (p.length + 1)) :
    a ≤ groupEnd u (groupOf u a) ∧
      ∀ b, a ≤ groupEnd u b → groupEnd u (groupOf u a) ≤ groupEnd u b :=
  (exists_group u a).choose_spec

theorem groupOf_end (u : Row p) (g : FaceGroup u) : groupOf u (groupEnd u g) = g := by
  obtain ⟨lo, hi⟩ := groupOf_spec u (groupEnd u g)
  exact groupEnd_injective u (le_antisymm (hi g le_rfl) lo)

theorem groupOf_eq_iff (u : Row p) {a b : Fin (p.length + 1)} (hab : a ≤ b) :
    groupOf u a = groupOf u b ↔
      ∀ j : Saturated u, a ≤ j.1.1.castSucc → b ≤ j.1.1.castSucc := by
  obtain ⟨ha, mina⟩ := groupOf_spec u a
  obtain ⟨hb, minb⟩ := groupOf_spec u b
  constructor
  · intro e j hj
    rw [← e] at hb
    exact hb.trans (mina (some j) hj)
  · intro he
    apply groupEnd_injective u
    refine le_antisymm (mina _ (hab.trans hb)) (minb _ ?_)
    cases hg : groupOf u a with
    | none => exact Fin.le_last b
    | some j => rw [hg] at ha; exact he j ha

theorem groupOf_step (u : Row p) (i : Fin p.length) :
    groupOf u i.castSucc = groupOf u i.succ ↔ ∀ j : Saturated u, j.1.1 ≠ i := by
  rw [groupOf_eq_iff u Fin.castSucc_lt_succ.le]
  simp only [Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff]
  exact forall_congr' fun j => by omega

theorem groupOf_face (u : Row p) {i : Fin p.length} (hi : p[i] = true) :
    groupOf u i.castSucc = groupOf u i.succ := by
  refine (groupOf_step u i).mpr fun j he => ?_
  rw [← he, j.1.2] at hi
  contradiction

theorem groupOf_trial (u : Row p) (j : Trial p) :
    groupOf u j.1.castSucc = groupOf u j.1.succ ↔
      |(Variations.base p u).ratio j.1.castSucc| ≠ 1 := by
  rw [groupOf_step]
  constructor
  · exact fun h e => h ⟨j, e⟩ rfl
  · intro h k he
    exact h ((show k.1 = j from Subtype.ext he) ▸ k.2)

private theorem exists_start (u : Row p) (g : FaceGroup u) :
    ∃ a, groupOf u a = g ∧ ∀ b, groupOf u b = g → a ≤ b :=
  Set.exists_min_image {a | groupOf u a = g} id (Set.toFinite _)
    ⟨groupEnd u g, groupOf_end u g⟩

def groupStart (u : Row p) (g : FaceGroup u) : Fin (p.length + 1) :=
  (exists_start u g).choose

theorem groupStart_spec (u : Row p) (g : FaceGroup u) :
    groupOf u (groupStart u g) = g ∧ ∀ a, groupOf u a = g → groupStart u g ≤ a :=
  (exists_start u g).choose_spec

theorem groupOf_iff (u : Row p) (g : FaceGroup u) (a : Fin (p.length + 1)) :
    groupOf u a = g ↔ groupStart u g ≤ a ∧ a ≤ groupEnd u g := by
  obtain ⟨hs, first⟩ := groupStart_spec u g
  obtain ⟨ha, last⟩ := groupOf_spec u a
  constructor
  · intro e
    exact ⟨first a e, by rwa [e] at ha⟩
  · rintro ⟨lo, hi⟩
    have h := (groupOf_spec u (groupStart u g)).2 (groupOf u a) (lo.trans ha)
    rw [hs] at h
    exact groupEnd_injective u (le_antisymm (last g hi) h)

theorem groupStart_cases (u : Row p) (g : FaceGroup u) :
    groupStart u g = 0 ∨ ∃ j : Saturated u, groupStart u g = j.1.1.succ := by
  refine or_iff_not_imp_left.mpr fun ne => ?_
  obtain ⟨i, ei⟩ := Fin.exists_succ_eq_of_ne_zero ne
  have diff : groupOf u i.castSucc ≠ groupOf u i.succ := by
    intro e
    rw [ei, (groupStart_spec u g).1] at e
    exact Fin.castSucc_lt_succ.not_ge (ei.le.trans ((groupStart_spec u g).2 _ e))
  rw [ne_eq, groupOf_step, not_forall] at diff
  obtain ⟨j, hj⟩ := diff
  exact ⟨j, by rw [not_not.mp hj, ei]⟩

def groupFaces (u : Row p) (g : FaceGroup u) : Finset (Fin p.length) :=
  {i ∈ Finset.univ.filter (fun i : Fin p.length => p[i] = true) | groupOf u i.succ = g}

theorem mem_groupFaces {u : Row p} {g : FaceGroup u} {i : Fin p.length} :
    i ∈ groupFaces u g ↔ p[i] = true ∧ groupOf u i.succ = g := by
  simp [groupFaces]

theorem groupFaces_iff {u : Row p} {g : FaceGroup u} {i : Fin p.length} :
    i ∈ groupFaces u g ↔
      p[i] = true ∧ groupStart u g ≤ i.castSucc ∧ i.succ ≤ groupEnd u g := by
  rw [mem_groupFaces]
  refine and_congr_right fun hi => ⟨fun e => ?_, fun h => ?_⟩
  · exact ⟨((groupOf_iff u g _).mp ((groupOf_face u hi).trans e)).1,
      ((groupOf_iff u g _).mp e).2⟩
  · exact (groupOf_iff u g _).mpr ⟨h.1.trans Fin.castSucc_lt_succ.le, h.2⟩

theorem group_partition (u : Row p) {i : Fin p.length} (hi : p[i] = true) :
    ∃! g, i ∈ groupFaces u g := by
  simp [mem_groupFaces, hi]

theorem sum_groups (u : Row p) (f : Fin p.length → ℝ) :
    (∑ g : FaceGroup u, ∑ i ∈ groupFaces u g, f i) =
      ∑ i : Fin p.length with p[i] = true, f i :=
  Finset.sum_fiberwise _ (fun i : Fin p.length => groupOf u i.succ) f

end JumpPropagation

open JumpPropagation
namespace ProjectedMaximum

variable {V : ℝ} {p : List Bool} {u : Row p}
  (h : ProjectedMaximum V p (start u) (moves p u) (finish u))
include h

theorem group_last (g : FaceGroup u) :
    ∃ i ∈ groupFaces u g, i.succ = groupEnd u g ∧ ∀ j ∈ groupFaces u g, j ≤ i := by
  have ne : groupEnd u g ≠ 0 := by
    cases g with
    | some j => exact (h.trial_cuts j.1).1
    | none =>
      intro e
      have he : finish u = start u := congrArg (fun a => decode (u a)) e
      exact pi_ne_zero (h.entry.symm.trans (he ▸ h.exit : (start u).2.t = 0))
  obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero ne
  have hf : p[i] = true := by
    apply Bool.eq_true_of_not_eq_false
    intro ht
    cases g with
    | none => exact (h.trial_cuts ⟨i, ht⟩).2.1 hi
    | some j =>
      have eq : i.val + 1 = j.1.1.val := congrArg Fin.val hi
      have lt : i.val + 1 < p.length := eq.trans_lt j.1.1.isLt
      have hj : p[i.val + 1] = false := by simp only [eq]; exact j.1.2
      exact List.isChain_iff_getElem.mp h.alternating_pattern i.val lt (ht.trans hj.symm)
  refine ⟨i, mem_groupFaces.mpr ⟨hf, by rw [hi, groupOf_end]⟩, hi, ?_⟩
  intro j hj
  rw [← Fin.succ_le_succ_iff, hi, ← (mem_groupFaces.mp hj).2]
  exact (groupOf_spec u j.succ).1

end ProjectedMaximum
end
end DelaunayDirect.MinimalFailure
