import DelaunayDirect.EndRegions.ProfileEntryIsolation
import DelaunayDirect.EndRegions.ProfileRowArithmetic

noncomputable section
namespace DelaunayDirect.EndRegions

open Set
open scoped Pointwise

variable {E A B P F G Q : ProfileInterval}

namespace ProfileInterval

open NonemptyInterval

lemma sub_subset {S T : Set ℝ} (hs : S ⊆ (A : Set ℝ)) (ht : T ⊆ (B : Set ℝ)) :
    S - T ⊆ ↑(A - B) := by
  rintro _ ⟨_, hx, _, hy, rfl⟩
  exact NonemptyInterval.sub_mem_sub _ _ (hs hx) (ht hy)

lemma mul_fst_pos (ha : 0 < A.fst) (hb : 0 < B.fst) : 0 < (mul A B).fst := by
  have ha' := ha.trans_le A.fst_le_snd
  have hb' := hb.trans_le B.fst_le_snd
  simp only [mul, fst_sup, pure_fst, lt_inf_iff]
  exact ⟨⟨mul_pos ha hb, mul_pos ha hb'⟩, mul_pos ha' hb, mul_pos ha' hb'⟩

def hpp (E B P : ProfileInterval) : ProfileInterval :=
  let q := mul P P
  let d := 1 - q
  let w := mul B (1 + mul (pure 3) q) - mul P (pure 3 + q)
  mul E (recip (mul q P)) + mul (mul (pure 2) w) (recip (mul (mul d d) d))

theorem hpp_subset (hl : 0 < P.fst) (hu : P.snd < 1) :
    profileHppRange E B P ⊆ ↑(hpp E B P) := by
  have hp : (P : Set ℝ) ⊆ (P : Set ℝ) := Subset.rfl
  have h₁ := singleton_subset_iff.mpr (NonemptyInterval.one_mem_one (α := ℝ))
  have h₂ := singleton_subset_iff.mpr (mem_pure_self (2 : ℝ))
  have h₃ := singleton_subset_iff.mpr (mem_pure_self (3 : ℝ))
  have hq := mul_subset hp hp
  have hd := sub_subset h₁ hq
  have hd₀ := denom_pos hl hu
  have hw := sub_subset (mul_subset (Subset.rfl (s := (B : Set ℝ)))
    (add_subset h₁ (mul_subset h₃ hq))) (mul_subset hp (add_subset h₃ hq))
  exact add_subset
    (quot_subset Subset.rfl (mul_subset hq hp) (mul_fst_pos (mul_fst_pos hl hl) hl))
    (quot_subset (mul_subset h₂ hw) (mul_subset (mul_subset hd hd) hd)
      (mul_fst_pos (mul_fst_pos hd₀ hd₀) hd₀))

def newtonImage (P F G : ProfileInterval) : ProfileInterval :=
  pure P.center - mul F (recip G)

end ProfileInterval

open ProfileInterval

structure IsProfileNewtonRound (E A B P F G Q : ProfileInterval) : Prop where
  lo : 0 < P.fst
  hi : P.snd < 1
  numLo : F.fst ≤ profileHp E.snd A.snd B.fst P.center
  numHi : profileHp E.fst A.fst B.snd P.center ≤ F.snd
  curvature : hpp E B P ≤ G
  pos : 0 < G.fst
  lower : Q.fst ≤ max P.fst (newtonImage P F G).fst
  upper : min P.snd (newtonImage P F G).snd ≤ Q.snd

theorem IsProfileNewtonRound.test (h : IsProfileNewtonRound E A B P F G Q) :
    IsProfileNewtonTest E A B F G P.fst P.snd Q.fst Q.snd := by
  have hP := Icc_subset_Ioo h.lo h.hi
  have hm : P.center ∈ Ioo (0 : ℝ) 1 := by
    apply hP
    unfold ProfileInterval.center
    constructor <;> linarith only [P.fst_le_snd]
  refine ⟨hP, ?_, (hpp_subset h.lo h.hi).trans (NonemptyInterval.coe_subset_coe.mpr h.curvature),
    fun _ hg => h.pos.trans_le hg.1, ?_⟩
  · exact (profileHpRange_subset_Icc hm Subset.rfl Subset.rfl Subset.rfl).trans
      (Icc_subset_Icc h.numLo h.numHi)
  · intro x hx
    have him : x ∈ newtonImage P F G :=
      ProfileInterval.sub_subset (singleton_subset_iff.mpr (NonemptyInterval.mem_pure_self _))
        (quot_subset Subset.rfl Subset.rfl h.pos) hx.2
    exact ⟨h.lower.trans (max_le hx.1.1 him.1), (le_min hx.1.2 him.2).trans h.upper⟩

end DelaunayDirect.EndRegions
