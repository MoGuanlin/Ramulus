module

public import DelaunayStretch.LowerBound.LowerRailSupport
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

namespace DelaunayStretch.LowerBound
open Real Set Side Calibration Ladder

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R)

namespace CappedWing

variable {i j : Fin (wingCount R n)} {k l : Fin (n + 1)} {θ φ t : ℝ}

private theorem long_phase (hk : k.val ≤ 1) (a : Fin (meshes R n k).count)
    (hi : i.val = (meshStartIndex R k).val + a.val) (ht : t ∈ arcInterval C n i lower) :
    let M := meshes R n k
    ∃ θ ∈ Icc (M.node a) (M.node (a.val + 1)), π / 2 - t = railLongAngle θ (M.control a θ) := by
  rw [mesh_arcInterval C k a hi] at ht
  obtain ⟨θ, hθ, rfl⟩ := ht
  refine ⟨θ, hθ, ?_⟩
  have he : meshSign k = 1 := by rw [meshSign, Nat.sub_eq_zero_of_le hk, pow_zero]
  dsimp only
  rw [cellGate_arcPos C k a.isLt hθ, he, sideSign, ite_eq_right (by norm_num), sub_sub_cancel]

include C in
private theorem long_phase_le (hn : 0 < n) (hk : k.val ≤ 1) (hl : l.val ≤ 1)
    (a : Fin (meshes R n k).count) (b : Fin (meshes R n l).count)
    (hi : i.val = (meshStartIndex R k).val + a.val)
    (hj : j.val = (meshStartIndex R l).val + b.val)
    (hθ : θ ∈ Icc ((meshes R n k).node a) ((meshes R n k).node (a.val + 1)))
    (hφ : φ ∈ Icc ((meshes R n l).node b) ((meshes R n l).node (b.val + 1)))
    (hij : i ≤ j) (hA : i = j → railLongAngle φ ((meshes R n l).control b φ) ≤
      railLongAngle θ ((meshes R n k).control a θ)) : θ ≤ φ := by
  rcases lt_trichotomy k l with h | rfl | h
  · have e : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have f : l = (⟨0, hn⟩ : Fin n).succ := Fin.ext (by simp; omega)
    subst k l
    exact ((meshes R n 0).cell_subset a.isLt hθ).2.trans
      ((meshes R n _).cell_subset b.isLt hφ).1
  · rcases hij.eq_or_lt with rfl | h
    · obtain rfl : a = b := Fin.ext (by omega)
      exact le_of_not_gt fun h => (hA rfl).not_gt
        (((meshes R n k).angles_strictAntiOn C a.isLt).2 hφ hθ h)
    exact hθ.2.trans (((meshes R n k).node_strictMono.monotone
      (show a.val + 1 ≤ b.val by omega)).trans hφ.1)
  · have e : l = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    have f : k = (⟨0, hn⟩ : Fin n).succ := Fin.ext (by simp; omega)
    subst l k
    change i.val = (meshes R n 0).count + a.val at hi
    change j.val = 0 + b.val at hj
    omega

end CappedWing

namespace TwoWingChain

variable (hn : 0 < n) {p q : Pt} {s : Side}

theorem lowerSupport_bounds {i : Fin (wingCount R n)} {t : ℝ}
    (hi : i < switchIndex R ⟨0, hn⟩) (ht : t ∈ CappedWing.arcInterval C n i lower) :
    let j := lowerSupportIndex C hn
    let A := π / 2 - t
    (i ≤ j → (i = j → t ≤ π / 2 - 1.08) → 1.06 < A ∧ railK < sin A) ∧
    (j ≤ i → (j = i → π / 2 - 1.08 ≤ t) → A < 1.10 ∧ railK < cos (A - 0.60)) := by
  obtain ⟨k, hk, a, ha⟩ := CappedWing.initial_mesh hn hi
  obtain ⟨l, hl, b, hb⟩ := CappedWing.initial_mesh hn (lowerSupportIndex_lt C hn)
  obtain ⟨θ, hθ, he⟩ := CappedWing.long_phase C hk a ha ht
  obtain ⟨φ, hφ, hf⟩ := CappedWing.long_phase C hl b hb
    (interior_subset (lowerRightSupport_position C hn))
  rw [sub_sub_cancel] at hf
  have h₁ := (meshes R n k).domain ((meshes R n k).cell_subset a.isLt hθ)
  have h₂ := (meshes R n l).domain ((meshes R n l).cell_subset b.isLt hφ)
  have e₁ := ((meshes R n k).angle_error C a.isLt hθ).le
  have e₂ := ((meshes R n l).angle_error C b.isLt hφ).le
  have hA := C.long_angles_at_level h₂ e₂ hf.symm h₁ e₁
  have hP := C.long_projections_at_level h₂ e₂ hf.symm h₁ e₁
  dsimp only
  rw [he]
  constructor
  · intro hij h
    have ho := CappedWing.long_phase_le C hn hk hl a b ha hb hθ hφ hij
      (fun e => by rw [← hf, ← he]; linarith only [h e])
    exact ⟨hA.1 ho, hP.1 ho⟩
  · intro hji h
    have ho := CappedWing.long_phase_le C hn hl hk b a hb ha hφ hθ hji
      (fun e => by rw [← hf, ← he]; linarith only [h e])
    exact ⟨hA.2 ho, hP.2 ho⟩

variable {i : Fin (wingCount R n + wingCount R n + 1)}
include hn

theorem railLabel_le_iff_arcPos_le (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s) :
    railLabel C n p ≤ railLabel C n q ↔
      ((twoWingChain C n).disk i).arcPos s p ≤ ((twoWingChain C n).disk i).arcPos s q := by
  rw [← sub_nonneg, railLabel_sub C hn hp hq, mul_nonneg_iff_of_pos_left
    ((twoWingChain C n).disk i).radius_pos, sub_nonneg]

theorem railLabel_projection (B d : ℝ) (hp : p ∈ arc C n i s) (hq : q ∈ arc C n i s)
    (hpq : railLabel C n p ≤ railLabel C n q)
    (h : let O := (twoWingChain C n).disk i
         ∀ t ∈ Icc (O.arcPos s p) (O.arcPos s q), d ≤ sin (π / 2 - t - B)) :
    d * (railLabel C n q - railLabel C n p) ≤ normalValue R s B q - normalValue R s B p := by
  let O := (twoWingChain C n).disk i
  have ho := (railLabel_le_iff_arcPos_le C hn hp hq).mp hpq
  have hd := hasDerivAt_normalValue_arcPoint O s R B
  have he := (convex_Icc (O.arcPos s p) (O.arcPos s q)).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    (C := O.radius * d) (fun t ht => by
      rw [(hd t).deriv]
      exact mul_le_mul_of_nonneg_left (h t (interior_subset ht)) O.radius_pos.le)
    _ (left_mem_Icc.mpr ho) _ (right_mem_Icc.mpr ho) ho
  rw [railLabel_sub C hn hp hq, mul_left_comm, ← mul_assoc]
  rwa [O.arcPoint_arcPos s ((mem_arc_iff C).mp hq).1,
    O.arcPoint_arcPos s ((mem_arc_iff C).mp hp).1] at he

theorem railLabel_reflection (hp : p ∈ rightRail C n s) :
    railLabel C n (mirrorPoint p) + railLabel C n p = (twoWingChain C n).P := by
  obtain ⟨i, a, hi, ha, hm, hc⟩ :
      ∃ i a, p ∈ arc C n i s ∧ CappedWing.pos C n a s ∈ arc C n i s ∧
        mirrorPoint '' arc C n i s = arc C n i.rev s ∧
        |y ((twoWingChain C n).disk i).center| < ((twoWingChain C n).disk i).radius := by
    rcases hp with hr | hw
    · refine ⟨rootIndex _, 0, ?_⟩
      rw [rev_rootIndex, arc_root, rootDisk_halves, CappedWing.pos_zero, disk_root,
        image_union, mirrorPoint_involutive.leftInverse.image_image]
      exact ⟨Or.inr hr, Or.inr (root_endpoint_mem_rootHalf R s), union_comm _ _,
        (rootDisk_chords R).2.center_height⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hw
    refine ⟨rightDisk k, k.castSucc, ?_⟩
    rw [rev_rightDisk, arc_left, Fin.rev_rev, arc_right, disk_right]
    exact ⟨hk, CappedWing.entrance_mem_arc C _ _, rfl, (CappedWing.pencil C n k).chords.2.center_height⟩
  have h := railLabel_sub C hn ha hi
  have h' := railLabel_sub C hn (hm ▸ mem_image_of_mem mirrorPoint ha : _ ∈ arc C n i.rev s)
    (hm ▸ mem_image_of_mem mirrorPoint hi : _ ∈ arc C n i.rev s)
  dsimp only at h h'
  rw [disk_rev, mirrorDisk_arcPos s hc ((mem_arc_iff C).mp hi).1 (rightRail_height_nonneg C hn hp),
    mirrorDisk_arcPos s hc ((mem_arc_iff C).mp ha).1 (CappedWing.pos_height C n a s),
    neg_sub_neg] at h'
  have hg := label_reflection C n a s
  rw [← railLabel_tag C hn, ← railLabel_tag C hn, pos_left, pos_right, Fin.rev_rev] at hg
  dsimp only [mirrorDisk] at h'
  linarith only [h, h', hg]

theorem railLabel_mirror (hp : p ∈ railCurve C n) :
    railLabel C n (mirrorPoint p) = (twoWingChain C n).P - railLabel C n p := by
  obtain ⟨s, hs⟩ : ∃ s, p ∈ fullRail C n s :=
    hp.elim (fun h => ⟨upper, h⟩) (fun h => ⟨lower, h⟩)
  rcases hs with ⟨q, hq, rfl⟩ | h
  · rw [mirrorPoint_mirrorPoint, ← railLabel_reflection C hn hq, add_sub_cancel_left]
  exact eq_sub_of_add_eq (railLabel_reflection C hn h)

def rightPrefix (n : ℕ) (s : Side) (b : Pt) : Set Pt :=
  {p ∈ rightRail C n s | railLabel C n p ≤ railLabel C n b}

def ChordBound (n : ℕ) (S : Set Pt) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S →
    railK * |railLabel C n p - railLabel C n q| ≤ dist p q

theorem ChordBound.mirror {S : Set Pt} (h : ChordBound C n S) (hs : S ⊆ railCurve C n) :
    ChordBound C n (mirrorPoint '' S) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  rw [mirrorPoint_isometry.dist_eq, railLabel_mirror C hn (hs hp),
    railLabel_mirror C hn (hs hq), sub_sub_sub_cancel_left, abs_sub_comm]
  exact h hp hq

omit hn in
private theorem abs_projection {S : Set Pt} (F : Pt → ℝ)
    (h : ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → railLabel C n a ≤ railLabel C n b →
      railK * (railLabel C n b - railLabel C n a) ≤ F b - F a)
    (hp : p ∈ S) (hq : q ∈ S) :
    railK * |railLabel C n p - railLabel C n q| ≤ |F p - F q| := by
  rcases le_total (railLabel C n q) (railLabel C n p) with ho | ho
  · rw [abs_of_nonneg (sub_nonneg.mpr ho)]
    exact (h hq hp ho).trans (le_abs_self _)
  rw [abs_sub_comm, abs_sub_comm (F p), abs_of_nonneg (sub_nonneg.mpr ho)]
  exact (h hp hq ho).trans (le_abs_self _)

omit hn in
private theorem root_lt_rightDisk {m : ℕ} (k : Fin m) : rootIndex m < rightDisk k :=
  (Fin.natAdd_lt_natAdd_iff m).mpr k.succ_pos

omit hn in
theorem rootHalf_subset_arc (n : ℕ) (s : Side) :
    rootHalf R s ⊆ arc C n (rootIndex _) s := by
  rw [arc_root, rootDisk_halves]
  exact subset_union_right

theorem rootStart_mem_rightPrefix (hp : p ∈ rightRail C n s) :
    rootStart R s ∈ rightPrefix C n s p := by
  refine ⟨rootStart_mem_rightRail C n s, ?_⟩
  have hr := rootHalf_subset_arc C n s (rootStart_mem_rootHalf R s)
  rcases hp with h | h
  · apply (railLabel_le_iff_arcPos_le C hn hr (rootHalf_subset_arc C n s h)).mpr
    rw [disk_root, rootStart, Disk.arcPos_arcPoint _ _ ⟨neg_lt_zero.mpr pi_pos, pi_pos.le⟩]
    exact (mem_rootHalf_iff.mp h).2.1
  obtain ⟨k, hk⟩ := mem_iUnion.mp h
  rw [← arc_right C] at hk
  exact sub_nonneg.mp (dist_nonneg.trans (dist_le_railLabel_sub_of_lt C hn
    (root_lt_rightDisk k) hr hk))

def centralUpperRight (n : ℕ) : Set Pt := rightPrefix C n upper (upperRightSupport R)

def centralUpperLeft (n : ℕ) : Set Pt := mirrorPoint '' centralUpperRight C n

theorem mem_centralUpperRight_iff :
    p ∈ centralUpperRight C n ↔
      p ∈ rootHalf R upper ∧ (rootDisk R).arcPos upper p ≤ π / 2 - 0.60 := by
  have hr := rootHalf_subset_arc C n upper (upperRightSupport_mem_rootHalf R)
  have he (hp : p ∈ rootHalf R upper) :
      railLabel C n p ≤ railLabel C n (upperRightSupport R) ↔
        (rootDisk R).arcPos upper p ≤ π / 2 - 0.60 := by
    rw [railLabel_le_iff_arcPos_le C hn (rootHalf_subset_arc C n upper hp) hr,
      disk_root, upperRightSupport_arcPos]
  refine ⟨fun ⟨hp, hle⟩ => ?_, fun ⟨hp, ht⟩ => ⟨Or.inl hp, (he hp).mpr ht⟩⟩
  suffices h : p ∈ rootHalf R upper from ⟨h, (he h).mp hle⟩
  rcases hp with h | h
  · exact h
  obtain ⟨k, hk⟩ := mem_iUnion.mp h
  rw [← arc_right C] at hk
  have hd := dist_le_railLabel_sub_of_lt C hn (root_lt_rightDisk k) hr hk
  exact dist_le_zero.mp (hd.trans (sub_nonpos.mpr hle)) ▸ upperRightSupport_mem_rootHalf R

theorem centralUpperRight_chord : ChordBound C n (centralUpperRight C n) := by
  let B := (0.60 + π / 2) / 2 - π / 2
  intro p hp q hq
  refine le_trans (abs_projection C (normalValue R upper B) ?_ hp hq)
    (abs_normalValue_sub_le_dist _ _ _ _ _)
  intro a ha b hb hab
  obtain ⟨ha, _⟩ := (mem_centralUpperRight_iff C hn).mp ha
  obtain ⟨hb, hu⟩ := (mem_centralUpperRight_iff C hn).mp hb
  have hs := rootHalf_subset_arc C n upper
  apply railLabel_projection C hn B railK (hs ha) (hs hb) hab
  dsimp only
  rw [disk_root]
  rintro t ⟨hl, ht⟩
  rw [show π / 2 - t - B = π / 2 - t - (0.60 + π / 2) / 2 + π / 2 by unfold B; ring,
    sin_add_pi_div_two]
  exact (central_top_projection ⟨by linarith only [ht, hu],
    sub_le_self _ ((mem_rootHalf_iff.mp ha).2.1.trans hl)⟩).le

theorem centralUpperLeft_chord : ChordBound C n (centralUpperLeft C n) :=
  ChordBound.mirror C hn (centralUpperRight_chord C hn) fun _ hp => Or.inl (Or.inr hp.1)

def centralLowerRight : Set Pt := rightPrefix C n lower (lowerRightSupport C hn)

def centralBottom : Set Pt := mirrorPoint '' centralLowerRight C hn ∪ centralLowerRight C hn

omit hn in
theorem rightDisk_strictMono {m : ℕ} : StrictMono (rightDisk (m := m)) :=
  fun _ _ h => (Fin.natAdd_lt_natAdd_iff m).mpr (Fin.succ_lt_succ_iff.mpr h)

theorem lowerSupport_order {k : Fin (wingCount R n)}
    (hq : q ∈ arc C n (rightDisk k) lower)
    (hb : railLabel C n q ≤ railLabel C n (lowerRightSupport C hn)) :
    k ≤ lowerSupportIndex C hn ∧
      (k = lowerSupportIndex C hn → (CappedWing.disk C n k).arcPos lower q ≤ π / 2 - 1.08) := by
  have hs := lowerRightSupport_mem_arc C hn
  rw [← arc_right C] at hs
  constructor
  · by_contra! h
    have hd := dist_le_railLabel_sub_of_lt C hn (rightDisk_strictMono h) hs hq
    have he := dist_le_zero.mp (hd.trans (sub_nonpos.mpr hb))
    have hx := ((arc_eq_iff C (rightDisk_strictMono h) hs hq).mp he).1
    rw [rightDisk_succ, pos_right] at hx
    have ha := lowerRightSupport_arcPos C hn
    rw [hx] at ha
    have ht := lowerRightSupport_position C hn
    rw [CappedWing.arcInterval, interior_Icc] at ht
    exact ht.2.ne ha.symm
  · intro h
    subst k
    rw [railLabel_le_iff_arcPos_le C hn hq hs, disk_right, lowerRightSupport_arcPos] at hb
    exact hb

private theorem lower_arc_progress {k : Fin (wingCount R n)}
    (hp : p ∈ arc C n (rightDisk k) lower) (hq : q ∈ arc C n (rightDisk k) lower)
    (hpq : railLabel C n p ≤ railLabel C n q)
    (hb : railLabel C n q ≤ railLabel C n (lowerRightSupport C hn)) :
    railK * (railLabel C n q - railLabel C n p) ≤ x q - x p := by
  obtain ⟨hk, he⟩ := lowerSupport_order C hn hq hb
  have hx (r : Pt) : normalValue R lower 0 r = x r := by simp [normalValue_lower]
  rw [← hx q, ← hx p]
  apply railLabel_projection C hn 0 railK hp hq hpq
  dsimp only
  rw [disk_right]
  rw [arc_right] at hp hq
  intro t ht
  have hm : t ∈ CappedWing.arcInterval C n k lower :=
    ⟨((CappedWing.mem_arc_iff C).mp hp).2.1.trans ht.1,
      ht.2.trans ((CappedWing.mem_arc_iff C).mp hq).2.2⟩
  rw [sub_zero]
  exact ((lowerSupport_bounds C hn (hk.trans_lt (lowerSupportIndex_lt C hn)) hm).1
    hk (fun e => ht.2.trans (he e))).2.le

theorem centralLowerRight_progress (hp : p ∈ centralLowerRight C hn)
    (hq : q ∈ centralLowerRight C hn) (hpq : railLabel C n p ≤ railLabel C n q) :
    railK * (railLabel C n q - railLabel C n p) ≤ x q - x p := by
  obtain ⟨hp, _⟩ := hp
  obtain ⟨hq, hb⟩ := hq
  rw [rightRail_lower_eq_iUnion] at hp hq
  obtain ⟨k, hk⟩ := mem_iUnion.mp hp
  obtain ⟨l, hl⟩ := mem_iUnion.mp hq
  clear hp hq
  rw [← arc_right C] at hk hl
  rcases lt_or_ge l k with h | h
  · have hd := dist_le_railLabel_sub_of_lt C hn (rightDisk_strictMono h) hl hk
    rw [dist_le_zero.mp (hd.trans (sub_nonpos.mpr hpq)), sub_self, mul_zero, sub_self]
  induction l using Fin.induction generalizing q with
  | zero =>
    obtain rfl := le_antisymm h (Fin.zero_le k)
    exact lower_arc_progress C hn hk hl hpq hb
  | succ l ih =>
    rcases h.eq_or_lt with rfl | h
    · exact lower_arc_progress C hn hk hl hpq hb
    let r := (twoWingChain C n).pos (tag (rightDisk l.succ).castSucc lower)
    have hr := entrance_mem_arc C (rightDisk l.succ) lower
    have hpr : railLabel C n p ≤ railLabel C n r := sub_nonneg.mp
      (dist_nonneg.trans (dist_le_railLabel_sub_of_lt C hn (rightDisk_strictMono h) hk hr))
    have hrq : railLabel C n r ≤ railLabel C n q :=
      (railLabel_le_iff_arcPos_le C hn hr hl).mpr ((mem_arc_iff C).mp hl).2.1
    have h₁ := ih (q := r) hpr (hrq.trans hb) (exit_mem_arc C (rightDisk l.castSucc) lower)
      (Fin.le_castSucc_iff.mpr h)
    have h₂ := lower_arc_progress C hn hr hl hrq hb
    have ht := add_le_add h₁ h₂
    rwa [← mul_add, sub_add_sub_cancel', sub_add_sub_cancel'] at ht

theorem centralBottom_horizontal (hp : p ∈ centralBottom C hn) (hq : q ∈ centralBottom C hn) :
    railK * |railLabel C n p - railLabel C n q| ≤ |x p - x q| := by
  have right {a b : Pt} (ha : a ∈ centralLowerRight C hn) (hb : b ∈ centralLowerRight C hn) :
      railK * |railLabel C n a - railLabel C n b| ≤ |x a - x b| :=
    abs_projection C x (fun _ h _ h' => centralLowerRight_progress C hn h h') ha hb
  have hw : rootStart R lower ∈ centralLowerRight C hn :=
    rootStart_mem_rightPrefix C hn (lowerRightSupport_mem_rightRail C hn)
  have start {a : Pt} (ha : a ∈ centralLowerRight C hn) :
      railK * |railLabel C n (rootStart R lower) - railLabel C n a| ≤ x a := by
    simpa only [rootStart_x, zero_sub, abs_neg, abs_of_nonneg (rightRail_x_nonneg C ha.1)]
      using right hw ha
  have cross {a b : Pt} (ha : a ∈ centralLowerRight C hn) (hb : b ∈ centralLowerRight C hn) :
      railK * |railLabel C n (mirrorPoint a) - railLabel C n b| ≤ |x (mirrorPoint a) - x b| := by
    have he := railLabel_reflection C hn hw.1
    rw [mirror_rootStart] at he
    rw [eq_sub_of_add_eq (railLabel_reflection C hn ha.1), ← he, sub_sub, add_sub_add_comm,
      x_mirrorPoint, sub_eq_add_neg (-x a), ← neg_add, abs_neg,
      abs_of_nonneg (add_nonneg (rightRail_x_nonneg C ha.1) (rightRail_x_nonneg C hb.1))]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _)
      (le_trans (by norm_num) railK_mem.1.le)).trans ?_
    rw [mul_add]
    exact add_le_add (start ha) (start hb)
  rcases hp with ⟨a, ha, rfl⟩ | ha <;> rcases hq with ⟨b, hb, rfl⟩ | hb
  · rw [eq_sub_of_add_eq (railLabel_reflection C hn ha.1),
      eq_sub_of_add_eq (railLabel_reflection C hn hb.1), sub_sub_sub_cancel_left,
      x_mirrorPoint, x_mirrorPoint, neg_sub_neg]
    exact right hb ha
  · exact cross ha hb
  · rw [abs_sub_comm, abs_sub_comm (x p)]
    exact cross hb ha
  · exact right ha hb

theorem centralBottom_chord : ChordBound C n (centralBottom C hn) :=
  fun _ hp _ hq => (centralBottom_horizontal C hn hp hq).trans (abs_x_sub_le_dist _ _)

end TwoWingChain
end DelaunayStretch.LowerBound
