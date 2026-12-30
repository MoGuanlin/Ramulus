import DelaunayDirect.SignChanges.ExitInterval
import DelaunayDirect.SignChanges.ExitSegment
import DelaunayDirect.SignChanges.TrigBounds
import DelaunayDirect.NumericInterface

namespace DelaunayDirect.SignChanges

open DirectModel Real Set

noncomputable section

theorem interval_increment {g d : ℝ → ℝ} {S : Set ℝ} {a b : ℝ}
    (hd : ∀ z ∈ S, HasDerivWithinAt g (d z) S z) (hs : uIcc a b ⊆ S) :
    ∃ z ∈ uIcc a b, g b - g a = d z * (b - a) := by
  let p := coord a (b - a)
  have hp : MapsTo p (Icc 0 1) (uIcc a b) :=
    coord_mapsTo (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  have h (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (g ∘ p) (d (p t) * (b - a)) (Icc 0 1) t :=
    (hd _ (hs (hp ht))).comp t (coord_deriv _ _ _).hasDerivWithinAt (hp.mono_right hs)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (g ∘ p) (fun t => d (p t) * (b - a))
    zero_lt_one (HasDerivWithinAt.continuousOn h)
    (fun t ht => (h t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  exact ⟨p t, hp (Ioo_subset_Icc_self ht), by simpa [p, coord] using he.symm⟩

theorem inverse_update {l r m y q e : ℝ} (hm : m ∈ Icc l r) (hy : y ∈ Icc l r)
    (he : y + sin y = q + e) (safe : ∀ z ∈ Icc l r, 1 + cos z ≠ 0) :
    ∃ z ∈ Icc l r, y = m + (q - m - sin m + e) / (1 + cos z) := by
  have h (x : ℝ) (_ : x ∈ Icc l r) :
      HasDerivWithinAt (fun v => v + sin v) (1 + cos x) (Icc l r) x :=
    ((hasDerivAt_id' x).add (Real.hasDerivAt_sin x)).hasDerivWithinAt
  have hs := uIcc_subset_Icc hm hy
  obtain ⟨z, hz, hinc⟩ := interval_increment (d := fun z => 1 + cos z) h hs
  refine ⟨z, hs hz, ?_⟩
  have hr : (q - m - sin m + e) / (1 + cos z) = y - m :=
    (div_eq_iff (safe z (hs hz))).mpr (by linarith only [he, hinc])
  rw [hr, add_sub_cancel]

inductive InverseSteps (Q E start : ExitInterval) : ℕ → ExitInterval → Prop where
  | initial : InverseSteps Q E start 0 start
  | step {n : ℕ} {J R : ExitInterval} {m : ℝ} (prev : InverseSteps Q E start n J)
      (hm : m ∈ J.carrier) (s c : ExitInterval) (hs : sin m ∈ s.carrier)
      (hc : ∀ z ∈ J.carrier, cos z ∈ c.carrier) (hp : 0 < 1 + c.lo)
      (round : R.Covers (ExitInterval.update m Q s E c)) :
      InverseSteps Q E start (n + 1) (J.inter R)

theorem InverseSteps.retain {Q E I J : ExitInterval} {n : ℕ} {q e y : ℝ}
    (steps : InverseSteps Q E I n J) (hy : y ∈ I.carrier)
    (hq : q ∈ Q.carrier) (he : e ∈ E.carrier) (eq : y + sin y = q + e) : y ∈ J.carrier := by
  induction steps with
  | initial => exact hy
  | step _ hm _ _ hs hc hp round ih =>
    obtain ⟨z, hz, hz'⟩ := inverse_update hm ih eq
      (fun z hz => (hp.trans_le (add_le_add le_rfl (hc z hz).1)).ne')
    have h := ExitInterval.mem_update hq hs he (hc z hz) hp
    exact ExitInterval.mem_inter ih (hz'.symm ▸ round.subset h)

structure IsExitInverse (T : ℝ) (f : ℝ → ℝ) : Prop where
  value : ∀ A ∈ Icc T (π - T), f A ∈ Ioc 0 T
  equation : ∀ A ∈ Icc T (π - T), f A + sin (f A) = A - sin A
  df : ∀ A ∈ Icc T (π - T), HasDerivWithinAt f (exitJ A (f A)) (Icc T (π - T)) A
  slope : ∀ A ∈ Icc T (π - T), exitJ A (f A) ∈ Icc 0 1

theorem IsExitInverse.displacement {T b A : ℝ} {f : ℝ → ℝ} (hf : IsExitInverse T f)
    (hb : b ∈ Icc T (π - T)) (ha : A ∈ Icc T (π - T)) :
    f A - f b ∈ uIcc 0 (A - b) := by
  have hs := uIcc_subset_Icc hb ha
  obtain ⟨z, hz, he⟩ := interval_increment (d := fun x => exitJ x (f x)) hf.df hs
  have hj := hf.slope z (hs hz)
  rw [he]
  rcases le_total b A with h | h
  · exact mem_uIcc_of_le (mul_nonneg hj.1 (sub_nonneg.mpr h))
      (mul_le_of_le_one_left (sub_nonneg.mpr h) hj.2)
  · exact mem_uIcc_of_ge (by simpa only [one_mul] using
      mul_le_mul_of_nonpos_right hj.2 (sub_nonpos.mpr h))
      (mul_nonpos_of_nonneg_of_nonpos hj.1 (sub_nonpos.mpr h))

theorem exit_rhs_increment (b A : ℝ) :
    ∃ z ∈ uIcc b A, A - sin A = b - sin b + (A - b) * (1 - cos z) := by
  have h (x : ℝ) (_ : x ∈ uIcc b A) :
      HasDerivWithinAt (fun v => v - sin v) (1 - cos x) (uIcc b A) x :=
    ((hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)).hasDerivWithinAt
  obtain ⟨z, hz, he⟩ := interval_increment (d := fun x => 1 - cos x) h (Subset.refl _)
  exact ⟨z, hz, by linarith only [he]⟩

open ExitInterval

def FFor (L U angles out : ExitInterval) : Prop :=
  ∃ (m : ℝ) (J S W E : ExitInterval),
    let K := (point 0).hull L
    let B := L.clamp U m
    let Q := B.sub S
    let D := (point 0).hull (angles.sub B)
    let H := angles.hull B
    (∀ b ∈ B.carrier, sin b ∈ S.carrier) ∧ InverseSteps Q (point 0) K 6 J ∧
      (∀ z ∈ H.carrier, 1 - cos z ∈ W.carrier) ∧ E.Covers (D.mul W) ∧
      InverseSteps Q E ((J.add D).inter K) 2 out

theorem InverseSteps.shrink {Q E I J : ExitInterval} {n : ℕ}
    (steps : InverseSteps Q E I n J) : I.Covers J := by
  induction steps with
  | initial => exact ⟨le_rfl, le_rfl⟩
  | step _ _ _ _ _ _ _ _ ih =>
    exact ⟨ih.1.trans (le_max_left _ _), (min_le_left _ _).trans ih.2⟩

theorem FFor.clipped {L U angles out : ExitInterval} (run : FFor L U angles out) :
    ((point 0).hull L).Covers out := by
  obtain ⟨_, _, _, _, _, _, _, _, _, two⟩ := run
  exact ⟨(le_max_right _ _).trans two.shrink.1, two.shrink.2.trans (min_le_right _ _)⟩

theorem FFor.mem {T A : ℝ} {f : ℝ → ℝ} {L U angles out : ExitInterval}
    (run : FFor L U angles out) (hf : IsExitInverse T f)
    (hl : T ∈ L.carrier) (hu : π - T ∈ U.carrier)
    (ha : A ∈ Icc T (π - T)) (hbox : A ∈ angles.carrier) : f A ∈ out.carrier := by
  obtain ⟨m, J, S, W, E, hs, six, hw, round, two⟩ := run
  let b := min (π - T) (max T m)
  have hb : b ∈ Icc T (π - T) :=
    ⟨le_min (ha.1.trans ha.2) (le_max_left _ _), min_le_left _ _⟩
  have hc : b ∈ (L.clamp U m).carrier := mem_clamp hl hu m
  have hq := ExitInterval.mem_sub hc (hs b hc)
  have init (x) (hx : x ∈ Icc T (π - T)) : f x ∈ ((point 0).hull L).carrier :=
    hull_covers (mem_point 0) hl (mem_uIcc_of_le (hf.value x hx).1.le (hf.value x hx).2)
  have hj := six.retain (init b hb) hq (mem_point 0) (by rw [hf.equation b hb, add_zero])
  have hD := hull_covers (mem_point 0) (ExitInterval.mem_sub hbox hc)
  have hshift := ExitInterval.mem_add hj (hD (hf.displacement hb ha))
  rw [add_sub_cancel] at hshift
  obtain ⟨z, hz, he⟩ := exit_rhs_increment b A
  rw [uIcc_comm] at hz
  refine two.retain (ExitInterval.mem_inter hshift (init A ha)) hq
    (e := (A - b) * (1 - cos z)) ?_ ((hf.equation A ha).trans he)
  exact round.subset (ExitInterval.mem_mul (hD right_mem_uIcc) (hw z (hull_covers hbox hc hz)))

theorem IsExitInverse.eq_of_equation {T A y : ℝ} {f : ℝ → ℝ} (hf : IsExitInverse T f)
    (ha : A ∈ Icc T (π - T)) (hy : y ∈ Icc 0 T) (he : y + sin y = A - sin A) :
    f A = y := by
  have hT : T ≤ π / 2 := by linarith [ha.1, ha.2]
  have hm : StrictMonoOn (fun z => z + sin z) (Icc 0 T) := by
    intro a ha b hb hab
    exact add_lt_add_of_lt_of_le hab (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [ha.1, pi_pos]) (hb.2.trans hT) hab.le)
  exact hm.injOn (Ioc_subset_Icc_self (hf.value A ha)) hy ((hf.equation A ha).trans he.symm)

theorem IsExitInverse.offset_mono {T : ℝ} {f : ℝ → ℝ} (hf : IsExitInverse T f) :
    MonotoneOn (fun A => A - f A) (Icc T (π - T)) := by
  intro a ha b hb hab
  have h := hf.displacement ha hb
  rw [uIcc_of_le (sub_nonneg.mpr hab)] at h
  linarith only [h.2]

variable {M : MatchingRootBounds} {f : ℝ → ℝ}
local notation "T" => r0_of M.a0
local notation "F" => (π - T)

theorem sin_cut (M : MatchingRootBounds) : sin (r0_of M.a0) = M.a0 := by
  rw [r0_of, P_pi2, sin_pi_div_two_sub, M.ha0_root.2.2]

theorem physical_sine {A : ℝ} (ha : A ∈ Icc T F) : sin A ∈ Icc M.a0 1 := by
  refine ⟨?_, sin_le_one A⟩
  have ht : -(π / 2) ≤ T := by linarith [M.hr0_bounds.1, pi_pos]
  rw [← sin_cut M]
  rcases le_total A (π / 2) with h | h
  · exact sin_le_sin_of_le_of_le_pi_div_two ht h ha.1
  · rw [← sin_pi_sub A]
    exact sin_le_sin_of_le_of_le_pi_div_two ht (by linarith) (by linarith [ha.2])

theorem IsExitInverse.at_top (hf : IsExitInverse T f) : f F = T := by
  have ht : 0 ≤ T := by linarith [M.hr0_bounds.1]
  have hF : T ≤ F := by linarith [M.hr0_bounds.2, pi_gt_three]
  apply hf.eq_of_equation (right_mem_Icc.mpr hF) (right_mem_Icc.mpr ht)
  rw [sin_pi_sub, sin_cut M, r0_of, P_pi2]
  ring

theorem IsExitInverse.offset_mem (hf : IsExitInverse T f) {A : ℝ} (ha : A ∈ Icc T F) :
    A - f A ∈ Icc (T - f T) (2 * M.a0) := by
  have h := ha.1.trans ha.2
  have hF : F - f F = 2 * M.a0 := by rw [hf.at_top, r0_of, P_pi2]; ring
  exact ⟨hf.offset_mono (left_mem_Icc.mpr h) ha ha.1,
    (hf.offset_mono ha (right_mem_Icc.mpr h) ha.2).trans_eq hF⟩

end

end DelaunayDirect.SignChanges
