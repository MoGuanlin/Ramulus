import DelaunayDirect.Basic.GeneralPosition
import DelaunayDirect.GPMotion.LiftDeterminant
import DelaunayDirect.GPMotion.MotionDeterminants

noncomputable section

namespace DelaunayDirect.GPMotion

open Filter
open scoped Topology

variable {ι : Type*} {p : ι → Pt} {i j k l : ι}

private theorem injective_triple (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective ![i, j, k] :=
  Fin.cons_injective_of_injective (by simp [hij, hik]) (Matrix.injective_pair_iff_ne.mpr hjk)

theorem NonzeroDeterminants.not_collinear (h : NonzeroDeterminants p)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬Collinear ℝ ({p i, p j, p k} : Set Pt) := by
  let a : Fin 3 ↪ ι := ⟨![i, j, k], injective_triple hij hik hjk⟩
  exact mt (det_orientMatrix_eq_zero_iff (p ∘ a)).mpr (h.1 a)

theorem NonzeroDeterminants.not_cocircular (h : NonzeroDeterminants p) (O : Disk)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    ¬(p i ∈ O.circle ∧ p j ∈ O.circle ∧ p k ∈ O.circle ∧ p l ∈ O.circle) := by
  let a : Fin 4 ↪ ι := ⟨![i, j, k, l], Fin.cons_injective_of_injective
    (by simp [hij, hik, hil]) (injective_triple hjk hjl hkl)⟩
  have hn := h.not_collinear hij hik hjk
  exact fun hc => h.2 a ((det_liftMatrix_eq_zero_iff_cocircular (p ∘ a) hn).mpr ⟨O, hc⟩)

section Image

variable [Finite ι]

def siteImage (p : ι → Pt) : Finset Pt := (Set.finite_range p).toFinset

theorem mem_siteImage_iff {a : Pt} : a ∈ siteImage p ↔ ∃ i, p i = a :=
  (Set.finite_range p).mem_toFinset

@[simp] theorem coe_siteImage (p : ι → Pt) : (siteImage p : Set Pt) = Set.range p :=
  (Set.finite_range p).coe_toFinset

theorem mem_siteImage (p : ι → Pt) (i : ι) : p i ∈ siteImage p :=
  mem_siteImage_iff.mpr ⟨i, rfl⟩

def siteImageEquiv (hp : Function.Injective p) : ι ≃ siteImage p :=
  Equiv.ofBijective (fun i => ⟨p i, mem_siteImage p i⟩)
    ⟨fun _ _ he => hp (congrArg Subtype.val he), fun a => by
      obtain ⟨i, hi⟩ := mem_siteImage_iff.mp a.property
      exact ⟨i, Subtype.ext hi⟩⟩

@[simp] theorem siteImageEquiv_val (hp : Function.Injective p) (i : ι) :
    (siteImageEquiv hp i).val = p i := rfl

theorem card_siteImage (hp : Function.Injective p) : (siteImage p).card = Nat.card ι := by
  rw [← Nat.card_eq_finsetCard, Nat.card_congr (siteImageEquiv hp).symm]

theorem NonzeroDeterminants.generalPosition (h : NonzeroDeterminants p) :
    GeneralPosition (siteImage p) := by
  simp only [GeneralPosition, mem_siteImage_iff]
  constructor
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hik hjk
    exact h.not_collinear (ne_of_apply_ne p hij) (ne_of_apply_ne p hik) (ne_of_apply_ne p hjk)
  · rintro O _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ hij hik hil hjk hjl hkl
    exact h.not_cocircular O (ne_of_apply_ne p hij) (ne_of_apply_ne p hik)
      (ne_of_apply_ne p hil) (ne_of_apply_ne p hjk) (ne_of_apply_ne p hjl) (ne_of_apply_ne p hkl)

theorem nonzeroDeterminants_iff_generalPosition (hp : Function.Injective p) :
    NonzeroDeterminants p ↔ GeneralPosition (siteImage p) := by
  refine ⟨NonzeroDeterminants.generalPosition, fun hg => ⟨?_, ?_⟩⟩
  · intro a
    have hi := hp.comp a.injective
    apply mt (det_orientMatrix_eq_zero_iff (p ∘ a)).mp
    exact hg.1 _ (mem_siteImage p _) _ (mem_siteImage p _) _ (mem_siteImage p _)
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  · intro a
    have hi := hp.comp a.injective
    have hm (k) : (p ∘ a) k ∈ siteImage p := mem_siteImage p (a k)
    have hn := hg.1 _ (hm 0) _ (hm 1) _ (hm 2)
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
    intro hd
    obtain ⟨O, hc⟩ := (det_liftMatrix_eq_zero_iff_cocircular (p ∘ a) hn).mp hd
    exact hg.2 O _ (hm 0) _ (hm 1) _ (hm 2) _ (hm 3) (hi.ne (by decide))
      (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
      (hi.ne (by decide)) hc

end Image

variable {m : ℕ} (e : ι ≃ Fin m) (w : ι → Pt)

theorem tendsto_parabolaMotion (p w : ι → Pt) :
    Tendsto (parabolaMotion e p w) (𝓝 0) (𝓝 p) := by
  let _ := Fintype.ofEquiv (Fin m) e.symm
  simpa only [parabolaMotion_zero] using (hasDerivAt_parabolaMotion e p w).continuousAt.tendsto

theorem eventually_injective_parabolaMotion (hp : Function.Injective p) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), Function.Injective (parabolaMotion e p w τ) := by
  let _ := Fintype.ofEquiv (Fin m) e.symm
  exact ((tendsto_parabolaMotion e p w).eventually (eventually_forcedGraph_le hp)).mono
    fun _ h => h.1

theorem eventually_generalPosition_parabolaMotion [Finite ι] (hp : Function.Injective p) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), Function.Injective (parabolaMotion e p w τ) ∧
      GeneralPosition (siteImage (parabolaMotion e p w τ)) :=
  ((eventually_injective_parabolaMotion e w hp).filter_mono nhdsWithin_le_nhds).and
    ((eventually_nonzeroDeterminants_parabolaMotion e p w).mono fun _ h => h.generalPosition)

end DelaunayDirect.GPMotion
