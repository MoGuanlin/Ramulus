import DelaunayChains.LimitFigure.LinearSensitivity

namespace DelaunayChains.LimitFigure

open ODEModel Set
open scoped ContDiff

noncomputable section

def LevelRegular : ℕ → (ℝ → ℝ → ℝ) → Set ℝ → Prop
  | 0, F, J => ContinuousOn (Function.uncurry F) (boxI ×ˢ J)
  | n + 1, F, J => ∃ dF, HasContinuousLevelDeriv F dF J ∧ LevelRegular n dF J

variable {m n : ℕ} {F G : ℝ → ℝ → ℝ} {J K : Set ℝ} {t : ℝ}

namespace LevelRegular

theorem continuousOn (hF : LevelRegular n F J) :
    ContinuousOn (Function.uncurry F) (boxI ×ˢ J) := by
  cases n with
  | zero => exact hF
  | succ n =>
    obtain ⟨_, hd, _⟩ := hF
    exact hd.continuousOn

theorem of_succ (hF : LevelRegular (n + 1) F J) : LevelRegular n F J := by
  induction n generalizing F with
  | zero => exact hF.continuousOn
  | succ n ih =>
    obtain ⟨dF, hd, hr⟩ := hF
    exact ⟨dF, hd, ih hr⟩

theorem of_le (hF : LevelRegular n F J) (hmn : m ≤ n) : LevelRegular m F J := by
  induction hmn with
  | refl => exact hF
  | step _ ih => exact ih hF.of_succ

theorem mono (hF : LevelRegular n F J) (hK : K ⊆ J) : LevelRegular n F K := by
  have hi : boxI ×ˢ K ⊆ boxI ×ˢ J := prod_mono (Subset.refl _) hK
  induction n generalizing F with
  | zero => exact hF.continuousOn.mono hi
  | succ n ih =>
    obtain ⟨dF, hd, hr⟩ := hF
    exact ⟨dF, ⟨hd.continuousOn.mono hi, fun c hc u hu => hd.deriv c hc u (hK hu),
      hd.continuousOn_deriv.mono hi⟩, ih hr⟩

theorem congr (hF : LevelRegular n F J) (he : ∀ c ∈ boxI, ∀ u ∈ J, G c u = F c u) :
    LevelRegular n G J := by
  have hG : ContinuousOn (Function.uncurry G) (boxI ×ˢ J) :=
    hF.continuousOn.congr fun p hp => he p.1 hp.1 p.2 hp.2
  cases n with
  | zero => exact hG
  | succ n =>
    obtain ⟨dF, hd, hr⟩ := hF
    refine ⟨dF, ⟨hG, ?_, hd.continuousOn_deriv⟩, hr⟩
    exact fun c hc u hu => (hd.deriv c hc u hu).congr_of_mem (fun v hv => he v hv u hu) hc

theorem succ_iff_levelDeriv :
    LevelRegular (n + 1) F J ↔
      HasContinuousLevelDeriv F (levelDeriv F) J ∧ LevelRegular n (levelDeriv F) J := by
  refine ⟨?_, fun h => ⟨levelDeriv F, h⟩⟩
  rintro ⟨dF, hd, hr⟩
  have he (c) (hc : c ∈ boxI) (u) (hu : u ∈ J) : levelDeriv F c u = dF c u :=
    (hd.deriv c hc u hu).derivWithin (uniqueDiffOn_boxI c hc)
  have h := hr.congr he
  exact ⟨⟨hd.continuousOn, fun c hc u hu =>
    (hd.deriv c hc u hu).congr_deriv (he c hc u hu).symm, h.continuousOn⟩, h⟩

theorem contDiffOn_level (hF : LevelRegular n F J) (ht : t ∈ J) :
    ContDiffOn ℝ n (fun c => F c t) boxI := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hF.continuousOn.uncurry_right t ht
  | succ n ih =>
    obtain ⟨hd, hr⟩ := succ_iff_levelDeriv.mp hF
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin uniqueDiffOn_boxI]
    exact ⟨fun c hc => (hd.deriv c hc t ht).differentiableWithinAt, by simp, ih hr⟩

theorem continuousOn_iteratedDerivWithin (hF : LevelRegular n F J) :
    ContinuousOn (fun p : ℝ × ℝ => iteratedDerivWithin n (fun c => F c p.2) boxI p.1)
      (boxI ×ˢ J) := by
  induction n generalizing F with
  | zero =>
    simp only [iteratedDerivWithin_zero]
    exact hF.continuousOn
  | succ n ih =>
    simp only [iteratedDerivWithin_succ']
    exact ih (succ_iff_levelDeriv.mp hF).2

theorem add (hF : LevelRegular n F J) (hG : LevelRegular n G J) :
    LevelRegular n (fun c u => F c u + G c u) J := by
  induction n generalizing F G with
  | zero => exact hF.continuousOn.add hG.continuousOn
  | succ n ih =>
    obtain ⟨dF, hdF, hrF⟩ := hF
    obtain ⟨dG, hdG, hrG⟩ := hG
    have hr := ih hrF hrG
    exact ⟨_, ⟨hdF.continuousOn.add hdG.continuousOn, fun c hc u hu =>
      (hdF.deriv c hc u hu).add (hdG.deriv c hc u hu), hr.continuousOn⟩, hr⟩

theorem mul (hF : LevelRegular n F J) (hG : LevelRegular n G J) :
    LevelRegular n (fun c u => F c u * G c u) J := by
  induction n generalizing F G with
  | zero => exact hF.continuousOn.mul hG.continuousOn
  | succ n ih =>
    have hF₀ := hF.of_succ
    have hG₀ := hG.of_succ
    obtain ⟨dF, hdF, hrF⟩ := hF
    obtain ⟨dG, hdG, hrG⟩ := hG
    have hr := (ih hrF hG₀).add (ih hF₀ hrG)
    exact ⟨_, ⟨hdF.continuousOn.mul hdG.continuousOn, fun c hc u hu =>
      (hdF.deriv c hc u hu).mul (hdG.deriv c hc u hu), hr.continuousOn⟩, hr⟩

end LevelRegular

variable {A B Y : ℝ → ℝ → ℝ} {a b : ℝ} {z : ℝ → ℝ}

def iteratedLevelForcing : ℕ → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, A, _, _ => A
  | n + 1, A, B, Y =>
    iteratedLevelForcing n (fun c u => levelDeriv A c u + Y c u * levelDeriv B c u)
      B (levelDeriv Y)

theorem iteratedLevelForcing_succ (n : ℕ) (A B Y : ℝ → ℝ → ℝ) :
    iteratedLevelForcing (n + 1) A B Y = fun c u =>
      levelDeriv (iteratedLevelForcing n A B Y) c u +
        iteratedDerivWithin n (fun v => Y v u) boxI c * levelDeriv B c u := by
  induction n generalizing A Y with
  | zero => simp only [iteratedLevelForcing, iteratedDerivWithin_zero]
  | succ n ih =>
    rw [iteratedLevelForcing, ih]
    simp only [iteratedLevelForcing, iteratedDerivWithin_succ', levelDeriv]

section LinearVariation

variable (hab : a ≤ b)
  (hA : LevelRegular n A (Icc a b)) (hB : LevelRegular n B (Icc a b))
  (hs : ∀ c ∈ boxI, IsLinearVariation (A c) (B c) a b (z c) (Y c))
  (hz : ContDiffOn ℝ n z boxI)

include hab hA hB hs hz

theorem linearVariation_level_induction :
    LevelRegular n Y (Icc a b) ∧
    ContinuousOn (Function.uncurry (iteratedLevelForcing n A B Y)) (boxI ×ˢ Icc a b) ∧
    ∀ c ∈ boxI, IsLinearVariation (iteratedLevelForcing n A B Y c) (B c) a b
      (iteratedDerivWithin n z boxI c) (fun u => iteratedDerivWithin n (fun v => Y v u) boxI c) := by
  induction n generalizing A Y z with
  | zero =>
    refine ⟨continuousOn_linearVariation hA.continuousOn hB.continuousOn hs hz.continuousOn,
      hA.continuousOn, ?_⟩
    simpa only [iteratedLevelForcing, iteratedDerivWithin_zero] using hs
  | succ n ih =>
    have hY := (ih hA.of_succ hB.of_succ hs (hz.of_le (Nat.cast_le.mpr (Nat.le_succ n)))).1
    obtain ⟨hdA, hrA⟩ := LevelRegular.succ_iff_levelDeriv.mp hA
    obtain ⟨hdB, hrB⟩ := LevelRegular.succ_iff_levelDeriv.mp hB
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin uniqueDiffOn_boxI] at hz
    have dz (c) (hc : c ∈ boxI) := (hz.1 c hc).hasDerivWithinAt
    have hdY := hasContinuousLevelDeriv_linearVariation hdA hdB hY.continuousOn hs hab
      dz hz.2.2.continuousOn
    have hv := ih (Y := levelDeriv Y) (hrA.add (hY.mul hrB)) hB.of_succ
      (fun _ hc => isLinearVariation_levelDeriv hdA hdB hY.continuousOn hs hab hc (dz _ hc))
      hz.2.2
    refine ⟨⟨levelDeriv Y, hdY, hv.1⟩, hv.2.1, ?_⟩
    simp only [iteratedDerivWithin_succ']
    exact hv.2.2

theorem levelRegular_linearVariation : LevelRegular n Y (Icc a b) :=
  (linearVariation_level_induction hab hA hB hs hz).1

theorem levelRegular_linearVariation_velocity :
    LevelRegular n (fun c u => A c u + Y c u * B c u) (Icc a b) :=
  hA.add ((levelRegular_linearVariation hab hA hB hs hz).mul hB)

end LinearVariation

end

end DelaunayChains.LimitFigure
