module

public import DelaunayDirect.DelaunayCompletion.Rhombus
public import DelaunayDirect.DelaunayCompletion.RhombusAttachment

@[expose] public section
namespace DelaunayDirect.DelaunayCompletion

open CapFamily

variable {ι : Type*} {M : ℕ} {V : ℤ → ι} {r k : ℤ} {w : ι}

theorem CapFamily.slotResidue_eq_iff (hM : 0 < M) :
    slotResidue M k = slotResidue M r ↔ ∃ q : ℤ, k = r + q * M := by
  constructor
  · intro he
    have hk := slotResidue_add_div_mul hM k
    have hr := slotResidue_add_div_mul hM r
    rw [he] at hk
    exact ⟨k / M - r / M, by rw [sub_mul]; omega⟩
  · rintro ⟨q, rfl⟩
    exact slotResidue_add_mul M r q

namespace PeriodicSwap

def replaceVertex (M : ℕ) (r : ℤ) (w : ι) (V : ℤ → ι) (k : ℤ) : ι :=
  if slotResidue M k = slotResidue M (r + 1) then w else V k

theorem replaceVertex_periodic (hp : Function.Periodic V (M : ℤ)) (r : ℤ) (w : ι) :
    Function.Periodic (replaceVertex M r w V) (M : ℤ) := by
  intro k
  have he : slotResidue M (k + M) = slotResidue M k := by simpa using slotResidue_add_mul M k 1
  rw [replaceVertex, he, hp k, replaceVertex]

theorem replaceVertex_of_translate (M : ℕ) (r q : ℤ) (w : ι) (V : ℤ → ι) :
    replaceVertex M (r + q * M) w V = replaceVertex M r w V := by
  funext k
  rw [replaceVertex, add_right_comm r (q * M) 1, slotResidue_add_mul, replaceVertex]

theorem replaceVertex_middle (M : ℕ) (r q : ℤ) (w : ι) (V : ℤ → ι) :
    replaceVertex M r w V (r + 1 + q * M) = w := by
  rw [replaceVertex, slotResidue_add_mul, ite_eq_left rfl]

theorem replaceVertex_other (hM : 0 < M) (hout : ∀ q, k ∉ pair M r q) (w : ι) (V : ℤ → ι) :
    replaceVertex M r w V k = V k ∧ replaceVertex M r w V (k + 1) = V (k + 1) := by
  constructor
  · apply ite_eq_right
    intro he
    obtain ⟨q, hq⟩ := (slotResidue_eq_iff hM).mp he
    exact hout q (mem_pair.mpr (Or.inr hq))
  · apply ite_eq_right
    intro he
    obtain ⟨q, hq⟩ := (slotResidue_eq_iff hM).mp he
    exact hout q (mem_pair.mpr (Or.inl (by omega)))

end PeriodicSwap

open PeriodicSwap

namespace IndexedFaces

variable {F : Finset (ι × ι × ι)}

structure CyclicBoundary (F : Finset (ι × ι × ι)) (M : ℕ) (V : ℤ → ι) : Prop where
  pos : 0 < M
  periodic : Function.Periodic V (M : ℤ)
  sides : Set.BijOn (fun k : ℤ => (V k, V (k + 1))) (Finset.Ico (0 : ℤ) M)
    {p | Exposed F p.1 p.2}

namespace CyclicBoundary

variable (c : CyclicBoundary F M V)
include c

theorem step_add_mul (k q : ℤ) :
    (V (k + q * M), V (k + q * M + 1)) = (V k, V (k + 1)) := by
  rw [add_right_comm k (q * M) 1]
  exact Prod.ext (c.periodic.int_mul q k) (c.periodic.int_mul q (k + 1))

theorem step_residue (k : ℤ) :
    (V k, V (k + 1)) = (V (slotResidue M k), V ((slotResidue M k : ℤ) + 1)) := by
  have he := c.step_add_mul (slotResidue M k) (k / M)
  rwa [slotResidue_add_div_mul c.pos] at he

private theorem residue_mem (k : ℤ) : (slotResidue M k : ℤ) ∈ Finset.Ico (0 : ℤ) M :=
  Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (slotResidue_lt c.pos k)⟩

theorem exposed (k : ℤ) : Exposed F (V k) (V (k + 1)) := by
  obtain ⟨hx, hy⟩ := Prod.mk.inj (c.step_residue k)
  rw [hx, hy]
  exact c.sides.mapsTo (c.residue_mem k)

theorem step_eq_iff (k r : ℤ) :
    (V k, V (k + 1)) = (V r, V (r + 1)) ↔ ∃ q : ℤ, k = r + q * M := by
  rw [c.step_residue k, c.step_residue r, ← slotResidue_eq_iff c.pos]
  simpa using c.sides.injOn.eq_iff (c.residue_mem k) (c.residue_mem r)

theorem replaceVertex_path (r q : ℤ) (w : ι) :
    let V' := replaceVertex M r w V
    V' (r + q * M) = V r ∧ V' (r + 1 + q * M) = w ∧ V' (r + 2 + q * M) = V (r + 2) := by
  intro V'
  have keep (i : ℤ) (hne : V i ≠ V (r + 1)) : V' (i + q * M) = V i := by
    have he : V' (i + q * M) = V' i := (replaceVertex_periodic c.periodic r w).int_mul q i
    rw [he]
    apply ite_eq_right
    intro he
    obtain ⟨p, hp⟩ := (slotResidue_eq_iff c.pos).mp he
    exact hne ((congrArg V hp).trans (c.periodic.int_mul p (r + 1)))
  refine ⟨keep r (c.exposed r).ne, replaceVertex_middle M r q w V, keep (r + 2) ?_⟩
  simpa only [show r + 1 + 1 = r + 2 by omega] using (c.exposed (r + 1)).ne.symm

variable [DecidableEq ι] (fresh : w ∉ vertices F)
include fresh

theorem attachment (r : ℤ) : RhombusAttachment F (V r) (V (r + 1)) (V (r + 2)) w :=
  ⟨c.exposed r, by simpa only [show r + 1 + 1 = r + 2 by omega] using c.exposed (r + 1), fresh⟩

theorem replaceVertex_eq_fresh_iff (r k : ℤ) :
    replaceVertex M r w V k = w ↔ ∃ q : ℤ, k = r + 1 + q * M := by
  have hn : V k ≠ w := fun e => fresh (e ▸ (c.exposed k).ends.1)
  rw [← slotResidue_eq_iff c.pos, replaceVertex]
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false hn ‹_›

open RhombusAttachment

theorem stepPerm_apply (r k : ℤ) :
    let V' := replaceVertex M r w V
    stepPerm (V r) (V (r + 1)) (V (r + 2)) w (V k, V (k + 1)) = (V' k, V' (k + 1)) := by
  have a := c.attachment fresh r
  dsimp only
  by_cases hk : ∃ q, k ∈ pair M r q
  · obtain ⟨q, hq⟩ := hk
    obtain ⟨hx, hy, hz⟩ := c.replaceVertex_path r q w
    rcases mem_pair.mp hq with rfl | rfl
    · rw [c.step_add_mul, a.stepPerm_first, add_right_comm r (q * M) 1, hx, hy]
    · rw [c.step_add_mul, add_right_comm (r + 1) (q * M) 1, show r + 1 + 1 = r + 2 by omega,
        a.stepPerm_second, hy, hz]
  · have hout := not_exists.mp hk
    obtain ⟨hx, hy⟩ := replaceVertex_other c.pos hout w V
    rw [hx, hy]
    apply a.stepPerm_other (c.exposed k)
    · intro he
      obtain ⟨q, hq⟩ := (c.step_eq_iff k r).mp he
      exact hout q (mem_pair.mpr (Or.inl hq))
    · rw [Ne, ← show r + 1 + 1 = r + 2 by omega, c.step_eq_iff]
      exact fun ⟨q, hq⟩ => hout q (mem_pair.mpr (Or.inr hq))

theorem attach (r : ℤ) :
    CyclicBoundary (F ∪ faces (V r) (V (r + 1)) (V (r + 2)) w) M (replaceVertex M r w V) :=
  ⟨c.pos, replaceVertex_periodic c.periodic r w,
    ((c.attachment fresh r).stepPerm_bijOn.comp c.sides).congr fun k _ =>
      c.stepPerm_apply fresh r k⟩

end CyclicBoundary

structure LiftedBoundary (F : Finset (ι × ι × ι)) (M : ℕ) (V : ℤ → ι)
    (P : ι → Pt) (h : ℝ) (β : ℤ → ℝ) : Prop where
  boundary : CyclicBoundary F M V
  step_pos : 0 < h
  sorting : SortingInvariant M β
  vector : ∀ k : ℤ, P (V (k + 1)) - P (V k) = h • unitDir (β k)

variable {P : ι → Pt} {h : ℝ} {β : ℤ → ℝ}

namespace LiftedBoundary

open Real SortingRun RhombusAttachment

variable (c : LiftedBoundary F M V P h β)
include c

theorem length (k : ℤ) : dist (P (V k)) (P (V (k + 1))) = h :=
  dist_of_sub_eq_unitDir c.step_pos.le (c.vector k)

theorem exchanged_step (hi : Inversion β r (r + 1))
    (hw : P w = P (V r) + P (V (r + 2)) - P (V (r + 1))) (k : ℤ) :
    let V' := replaceVertex M r w V
    P (V' (k + 1)) - P (V' k) = h • unitDir (exchange M r β k) := by
  dsimp only
  by_cases hk : ∃ q, k ∈ pair M r q
  · obtain ⟨q, hq⟩ := hk
    obtain ⟨hx, hy, hz⟩ := c.boundary.replaceVertex_path r q w
    have hv := c.vector (r + 1)
    rw [show r + 1 + 1 = r + 2 by omega] at hv
    have hs : Strict M β [r] := strict_cons.mpr ⟨hi, along_nil⟩
    have he := c.sorting.exchanged_steps_add_mul (xs := []) (ys := []) (r := r)
      hs c.step_pos (c.vector r) hv q
    rcases mem_pair.mp hq with rfl | rfl
    · rw [add_right_comm r (q * M) 1, hx, hy, hw]
      exact he.1
    · rw [add_right_comm (r + 1) (q * M) 1, show r + 1 + 1 = r + 2 by omega, hy, hz, hw]
      exact he.2
  · have hout := not_exists.mp hk
    obtain ⟨hx, hy⟩ := replaceVertex_other c.boundary.pos hout w V
    rw [hx, hy, exchange, Function.comp_apply, (move_eq_self_iff c.sorting.two_le r k).mpr hout]
    exact c.vector k

theorem exchanged_seam (hi : Inversion β ((M : ℤ) - 1) M)
    (hw : P w = P (V ((M : ℤ) - 1)) + P (V 1) - P (V 0)) :
    let r := (M : ℤ) - 1
    let V' := replaceVertex M r w V
    V' 0 = w ∧ P (V' 0) - P (V' r) = h • unitDir (β 0 + 2 * π) ∧
      P (V' 1) - P (V' 0) = h • unitDir (β r - 2 * π) := by
  intro r V'
  have h₁ : r + 1 = 0 + (M : ℤ) := by omega
  have h₂ : r + 2 = 1 + (M : ℤ) := by omega
  have hr : Inversion β r (r + 1) := by rwa [h₁, zero_add]
  have hp : V' (r + 1) = V' 0 := by
    rw [h₁]
    exact replaceVertex_periodic c.boundary.periodic r w 0
  have he := c.exchanged_step hr (w := w) (by
    rw [h₁, h₂, c.boundary.periodic 0, c.boundary.periodic 1]
    exact hw)
  obtain ⟨hl, hf⟩ := exchange_seam c.sorting.two_le c.sorting.turn
  refine ⟨hp.symm.trans (by simp [V', replaceVertex]), ?_, ?_⟩
  · rw [← hp, ← hl]
    exact he r
  · rw [← hf]
    simpa only [zero_add] using he 0

variable [DecidableEq ι]

theorem attach (hi : Inversion β r (r + 1)) (fresh : w ∉ vertices F)
    (hw : P w = P (V r) + P (V (r + 2)) - P (V (r + 1))) :
    LiftedBoundary (F ∪ faces (V r) (V (r + 1)) (V (r + 2)) w) M
      (replaceVertex M r w V) P h (exchange M r β) :=
  ⟨c.boundary.attach fresh r, c.step_pos, (c.sorting.step hi).2.1, c.exchanged_step hi hw⟩

omit c in
noncomputable def placeVertex (r : ℤ) (w : ι) (V : ℤ → ι) (P : ι → Pt) : ι → Pt :=
  Function.update P w (P (V r) + P (V (r + 2)) - P (V (r + 1)))

theorem attach_fresh (hi : Inversion β r (r + 1)) (fresh : w ∉ vertices F) :
    let P' := placeVertex r w V P
    Set.EqOn P' P (vertices F) ∧
      LiftedBoundary (F ∪ faces (V r) (V (r + 1)) (V (r + 2)) w) M
        (replaceVertex M r w V) P' h (exchange M r β) := by
  intro P'
  have keep : Set.EqOn P' P (vertices F) := by
    intro i hi
    exact Function.update_of_ne (show i ≠ w from fun e => fresh (e ▸ hi)) _ _
  have old (k : ℤ) : P' (V k) = P (V k) := keep (c.boundary.exposed k).ends.1
  have d : LiftedBoundary F M V P' h β := by
    refine ⟨c.boundary, c.step_pos, c.sorting, fun k => ?_⟩
    rw [old, old, c.vector]
  refine ⟨keep, d.attach hi fresh ?_⟩
  rw [old, old, old]
  exact Function.update_self _ _ _

end LiftedBoundary
end IndexedFaces

open IndexedFaces

theorem CapFamily.Positioned.liftedBoundary [DecidableEq ι] {F : Finset (ι × ι × ι)}
    {b : ℕ} {D : CapBoundary b} {h : ℝ} {m : ℤ → ℕ} {φ : ℤ → ℝ} {ha : D.Admissible h m φ}
    {f : ℤ → ℕ → ι} {P : ι → Pt} (place : Positioned ha f P) (join : MatchingEndpoints b m f)
    (c : CapFamily F (Finset.Ico (0 : ℤ) b) m f)
    (cover : ∀ x y, Exposed F x y → (x, y) ∈ (Finset.Ico (0 : ℤ) b).image (base m f)) :
    LiftedBoundary (capped F (Finset.Ico (0 : ℤ) b) m f) (start m b) (boundaryVertex b m f)
      P h (initialArg b m D.α φ) := by
  obtain ⟨hp, hb, _, he⟩ := place.initial_boundary join c cover
  exact ⟨⟨ha.step_period_pos, hp, hb⟩, ha.step_pos, ha.initial_sortingInvariant, fun k => (he k).1⟩

end DelaunayDirect.DelaunayCompletion
