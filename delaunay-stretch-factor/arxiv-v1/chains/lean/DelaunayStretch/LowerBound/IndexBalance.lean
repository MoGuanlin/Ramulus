module

public import DelaunayStretch.LowerBound.IndexContinuity

@[expose] public noncomputable section

namespace DelaunayStretch
open Set

namespace PathArgument

variable {m : ℕ} {p : Pt}

theorem notMem_range_trans {a b c : Pt} {γ : Path a b} {δ : Path b c}
    (hp : p ∉ range (γ.trans δ)) : p ∉ range γ ∧ p ∉ range δ := by
  rwa [Path.trans_range, mem_union, not_or] at hp

theorem range_concat (v : Fin (m + 1) → Pt)
    (γ : ∀ i : Fin m, Path (v i.castSucc) (v i.succ)) :
    range (Path.concat v γ) = {v 0} ∪ ⋃ i, range (γ i) := by
  induction m with
  | zero => rw [Path.concat_zero, Path.refl_range, iUnion_of_empty, union_empty]
  | succ m ih =>
    rw [Path.concat_succ]
    refine (Path.trans_range _ _).trans ?_
    rw [ih, iUnion_fin_add_one_eq_iUnion_castSucc (fun i => range (γ i)), union_assoc]
    rfl

theorem change_concat (v : Fin (m + 1) → Pt)
    (γ : ∀ i : Fin m, Path (v i.castSucc) (v i.succ))
    (hp : p ∉ range (Path.concat v γ)) :
    change (Path.concat v γ) p = ∑ i, change (γ i) p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Path.concat_succ] at hp ⊢
    have h := notMem_range_trans hp
    refine (change_trans _ _ h.1 h.2).trans ?_
    rw [ih _ _ h.1, Fin.sum_univ_castSucc (fun i => change (γ i) p)]

variable [NeZero m] (v : Fin m → Pt) (γ : ∀ i, Path (v i) (v (i + 1)))

open scoped Fin.NatCast in
def cyclePath : Path (v 0) (v 0) :=
  (Path.concat (fun j : Fin (m + 1) => v j.val) fun i =>
    (γ i).cast (by simp) (by simp)).cast (by simp) (by simp)

theorem range_cyclePath : range (cyclePath v γ) = ⋃ i, range (γ i) := by
  rw [cyclePath, Path.cast_coe, range_concat]
  simp only [Path.cast_coe, Fin.val_zero, Fin.natCast_zero]
  rw [union_eq_right, singleton_subset_iff, mem_iUnion]
  exact ⟨0, (γ 0).source_mem_range⟩

theorem change_cyclePath (hp : p ∉ range (cyclePath v γ)) :
    change (cyclePath v γ) p = ∑ i, change (γ i) p := by
  rw [cyclePath, Path.cast_coe] at hp
  rw [cyclePath, change_cast, change_concat _ _ hp]
  simp only [change_cast]

end PathArgument

namespace LowerBound.TwoWingChain
open PathArgument

variable {R : ODERootData} {n : ℕ} (C : LowerNumericCertificate R) (hn : 0 < n)
  {p : Pt}

def railLoop : Path (supportPoint C hn 0) (supportPoint C hn 0) :=
  (cyclePath (supportPoint C hn) fun i => (railPortionPath C hn i).symm).symm

theorem range_railLoop : range (railLoop C hn) = railCurve C n := by
  simp only [railLoop, Path.symm_range, range_cyclePath, range_railPortionPath,
    iUnion_railPortion]

def railChange (p : Pt) : ℝ := ∑ i, change (railPortionPath C hn i) p

theorem change_railLoop (hp : p ∉ railCurve C n) :
    change (railLoop C hn) p = railChange C hn p := by
  rw [← range_railLoop C hn, railLoop, Path.symm_range] at hp
  rw [railLoop, change_symm, change_cyclePath _ _ hp]
  simp only [change_symm, Finset.sum_neg_distrib, neg_neg, railChange]

def outerLoop : Path (rayTip C hn 0) (rayTip C hn 0) :=
  cyclePath (rayTip C hn) (outerArcPath C hn)

theorem range_outerLoop_subset_outerSphere :
    range (outerLoop C hn) ⊆ Metric.sphere (rootDisk R).center 20 := by
  rw [outerLoop, range_cyclePath]
  exact iUnion_subset (range_outerArcPath_subset_outerSphere C hn)

theorem range_outerLoop_disjoint_outerBall :
    Disjoint (range (outerLoop C hn)) (Metric.ball (rootDisk R).center 20) :=
  Metric.sphere_disjoint_ball.mono_left (range_outerLoop_subset_outerSphere C hn)

theorem change_outerLoop (hb : p ∈ Metric.ball (rootDisk R).center 20) :
    change (outerLoop C hn) p = ∑ i, change (outerArcPath C hn i) p :=
  change_cyclePath _ _ ((range_outerLoop_disjoint_outerBall C hn).notMem_of_mem_right hb)

theorem index_outerLoop_eq_rootCenter (hb : p ∈ Metric.ball (rootDisk R).center 20) :
    index (outerLoop C hn) p = index (outerLoop C hn) (rootDisk R).center :=
  index_eq_of_isPreconnected _ (convex_ball _ _).isPreconnected
    (range_outerLoop_disjoint_outerBall C hn) hb (Metric.mem_ball_self (by norm_num))

theorem change_outerLoop_eq_rootCenter (hb : p ∈ Metric.ball (rootDisk R).center 20) :
    change (outerLoop C hn) p = change (outerLoop C hn) (rootDisk R).center := by
  rw [change_eq_index_mul_two_pi, index_outerLoop_eq_rootCenter C hn hb,
    ← change_eq_index_mul_two_pi]

theorem change_portionLoop (i : Fin 5) (hp : p ∉ range (portionLoop C hn i)) :
    change (portionLoop C hn i) p =
      change (railPortionPath C hn i) p + change (truncatedRayPath C hn i) p -
        change (truncatedRayPath C hn (i + 1)) p + change (outerArcPath C hn i) p := by
  have hloop := notMem_range_trans hp
  have hpath := notMem_range_trans hloop.1
  have hout := notMem_range_trans hpath.2
  rw [portionLoop, change_trans _ _ hloop.1 hloop.2, excursionPortionPath,
    change_trans _ _ hpath.1 hpath.2, change_trans _ _ hout.1 hout.2, change_symm, neg_add_eq_sub]

theorem sum_change_portionLoop (hb : p ∈ Metric.ball (rootDisk R).center 20)
    (hp : ∀ i, p ∉ range (portionLoop C hn i)) :
    ∑ i, change (portionLoop C hn i) p = railChange C hn p + change (outerLoop C hn) p := by
  have hshift : ∑ i : Fin 5, change (truncatedRayPath C hn (i + 1)) p =
      ∑ i, change (truncatedRayPath C hn i) p :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) (fun i => change (truncatedRayPath C hn i) p)
  simp_rw [fun i => change_portionLoop C hn i (hp i)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift,
    add_sub_cancel_right, railChange, change_outerLoop C hn hb]

theorem two_pi_mul_sum_relativeIndex_of_mem_outerBall
    (hb : p ∈ Metric.ball (rootDisk R).center 20) (hp : ∀ i, p ∉ range (portionLoop C hn i)) :
    2 * Real.pi * (↑(∑ i, relativeIndex C hn p i) : ℝ) =
      railChange C hn p - railChange C hn (rootDisk R).center := by
  have h₀ : (rootDisk R).center ∈ Metric.ball (rootDisk R).center 20 :=
    Metric.mem_ball_self (by norm_num)
  have hm (i : Fin 5) := (range_portionLoop_disjoint_interior_diskUnion C hn i).notMem_of_mem_right
    (rootCenter_mem_interior_diskUnion C n)
  rw [mul_comm, Int.cast_sum, Finset.sum_mul]
  simp only [relativeIndex, Int.cast_sub, sub_mul, ← change_eq_index_mul_two_pi]
  rw [Finset.sum_sub_distrib, sum_change_portionLoop C hn hb hp, sum_change_portionLoop C hn h₀ hm,
    change_outerLoop_eq_rootCenter C hn hb, add_sub_add_right_eq_sub]

theorem two_pi_mul_sum_relativeIndex (hb : p ∈ pathBox R) (hf : p ∉ excursionSet C hn) :
    2 * Real.pi * (↑(∑ i, relativeIndex C hn p i) : ℝ) =
      railChange C hn p - railChange C hn (rootDisk R).center :=
  two_pi_mul_sum_relativeIndex_of_mem_outerBall C hn (pathBox_subset_outerBall R hb)
    (notMem_range_portionLoop_of_notMem_excursionSet C hn hb hf)

theorem sum_relativeIndex_eq_sub_railLoop_index (hb : p ∈ pathBox R)
    (hf : p ∉ excursionSet C hn) :
    ∑ i, relativeIndex C hn p i =
      index (railLoop C hn) p - index (railLoop C hn) (rootDisk R).center := by
  have hp : p ∉ railCurve C n := fun h => hf (railCurve_subset_excursionSet C hn h)
  have h₀ := (disjoint_interior_diskUnion_railCurve C hn).notMem_of_mem_left
    (rootCenter_mem_interior_diskUnion C n)
  apply Int.cast_injective (α := ℝ)
  apply mul_right_cancel₀ Real.two_pi_pos.ne'
  rw [Int.cast_sub, sub_mul, ← change_eq_index_mul_two_pi, ← change_eq_index_mul_two_pi,
    change_railLoop C hn hp, change_railLoop C hn h₀, mul_comm,
    two_pi_mul_sum_relativeIndex C hn hb hf]

end LowerBound.TwoWingChain
end DelaunayStretch
