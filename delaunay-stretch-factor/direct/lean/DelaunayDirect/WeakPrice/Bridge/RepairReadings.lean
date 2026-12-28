module

public import DelaunayDirect.WeakPrice.Bridge.IntegratedReadings
public import DelaunayDirect.WeakPrice.Repair.InputJets
import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

namespace DelaunayDirect.WeakPrice

open Set MeasureTheory
open TerminalRefinement (readingMap readingOpenBox isOpen_readingOpenBox)

variable {P : ℝ} {f : Repair.Reading} {g : IntegratedErrors.Params → ℝ}

namespace IntegratedErrors

theorem ReadingLaws.repairInput (hl : ReadingLaws g P)
    (hreg : LocallyLipschitzOn angularStrip g) :
    Repair.Input (fun t k z => g (t, k, z)) P where
  price := hl.price
  ends _ ht _ hk := ⟨hl.left ht hk, hl.right ht hk⟩
  reverse _ ht _ hk _ hz := hl.reverse ⟨ht, hk, hz⟩
  label _ ht _ hz _ hk _ hl' := by
    have h := hl.k_secants ht hz hk ⟨hk.1.trans hl'.1, hl'.2⟩ hl'.1
    simpa only [zero_mul, one_mul] using h
  position _ ht _ hk _ hy _ hz := by
    simpa only [Real.dist_eq] using (hl.z_secants ht hk).dist_le_mul le_rfl hy hz
  regular := hreg

end IntegratedErrors

namespace Repair

theorem Input.readingLaws (hf : Input f P) :
    IntegratedErrors.ReadingLaws (readingMap f) P where
  price := hf.price
  left _ _ ht hk := (hf.ends _ ht _ hk).1
  right _ _ ht hk := (hf.ends _ ht _ hk).2
  reverse _ _ _ hy := hf.reverse _ hy.1 _ hy.2.1 _ hy.2.2
  k_secants _ _ ht hz := by
    intro k l hk hl hkl
    rw [zero_mul, one_mul]
    exact hf.label _ ht _ hz k hk l ⟨hkl, hl.2⟩
  z_secants _ _ ht hk := by
    intro y z hy hz hyz
    have h := hf.position _ ht _ hk z hz y hy
    rw [abs_of_nonneg (sub_nonneg.mpr hyz), abs_le, ← neg_mul] at h
    exact h

theorem input_iff_readingLaws :
    Input f P ↔ IntegratedErrors.ReadingLaws (readingMap f) P ∧
      LocallyLipschitzOn IntegratedErrors.angularStrip (readingMap f) :=
  ⟨fun hf => ⟨hf.readingLaws, hf.regular⟩, fun ⟨hl, hreg⟩ => hl.repairInput hreg⟩

theorem ell_eq_l (t : ℝ) : ell t = IntegratedErrors.l t := by
  rw [ell, mul_assoc]
  rfl

theorem jet_eq_partials (f : Reading) {y : Triple} (hy : y ∈ readingOpenBox) :
    jet f y.1 y.2.1 y.2.2 =
      ⟨readingMap f y, IntegratedErrors.dt (readingMap f) y,
        IntegratedErrors.dk (readingMap f) y, IntegratedErrors.dz (readingMap f) y⟩ := by
  obtain ⟨ht, hk, hz⟩ := IntegratedErrors.partials_eq_of_eqOn_angularStrip
    (f := f) (g := readingMap f) (fun _ _ => rfl) hy
  rw [ht, hk, hz]
  rfl

theorem jet_residuals_eq (f : Reading) (P : ℝ) {y : Triple} (hy : y ∈ readingOpenBox) :
    let J := jet f y.1 y.2.1 y.2.2
    Bf y.1 y.2.1 y.2.2 J = IntegratedErrors.B (readingMap f) y ∧
      E P y.1 y.2.1 y.2.2 J = IntegratedErrors.E (readingMap f) P y ∧
      M J = IntegratedErrors.M (readingMap f) y := by
  dsimp only
  rw [jet_eq_partials f hy, E, ell_eq_l]
  exact ⟨rfl, rfl, rfl⟩

theorem ae_jet_residuals_eq (f : Reading) (P : ℝ) :
    ∀ᵐ y ∂volume.restrict Q,
      E P y.1 y.2.1 y.2.2 (jet f y.1 y.2.1 y.2.2) = IntegratedErrors.E (readingMap f) P y ∧
      M (jet f y.1 y.2.1 y.2.2) = IntegratedErrors.M (readingMap f) y := by
  change ∀ᵐ y ∂volume.restrict IntegratedErrors.Q, _
  rw [IntegratedErrors.restrict_Q_eq_readingOpenBox]
  filter_upwards [ae_restrict_mem isOpen_readingOpenBox.measurableSet] with y hy
  exact (jet_residuals_eq f P hy).2

theorem weakReading_iff_isWeakReading :
    WeakReading f P ↔ IntegratedErrors.IsWeakReading (readingMap f) P := by
  rw [WeakReading, input_iff_readingLaws]
  constructor
  · rintro ⟨⟨hl, hreg⟩, h⟩
    refine ⟨hl, hreg, ?_⟩
    filter_upwards [ae_jet_residuals_eq f P, h] with y he hy
    exact ⟨he.1.symm.trans hy.1, he.2.symm.trans hy.2⟩
  · intro h
    refine ⟨⟨h.toReadingLaws, h.locallyLipschitz⟩, ?_⟩
    filter_upwards [ae_jet_residuals_eq f P, h.residuals] with y he hy
    exact ⟨he.1.trans hy.1, he.2.trans hy.2⟩

theorem WeakReading.isWeakReading (hf : WeakReading f P) :
    IntegratedErrors.IsWeakReading (readingMap f) P :=
  weakReading_iff_isWeakReading.mp hf

end Repair

theorem IntegratedErrors.IsWeakReading.repairWeakReading
    (hg : IntegratedErrors.IsWeakReading g P) :
    Repair.WeakReading (fun t k z => g (t, k, z)) P :=
  Repair.weakReading_iff_isWeakReading.mpr hg

namespace Repair

theorem weakPrices_eq : {P | ∃ f, WeakReading f P} = IntegratedErrors.weakPrices := by
  ext P
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨_, hf.isWeakReading⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, hg.repairWeakReading⟩

theorem V_W_eq : V_W = IntegratedErrors.V_W := by
  rw [V_W, weakPrices_eq, IntegratedErrors.V_W]

variable {U₀ : ℝ} (hW : ∃ g, IntegratedErrors.IsWeakReading g U₀)
include hW

theorem exists_weakReading_V_W : ∃ f, WeakReading f V_W := by
  rw [V_W_eq]
  obtain ⟨g, hg⟩ := IntegratedErrors.V_W_mem_weakPrices hW
  exact ⟨_, hg.repairWeakReading⟩

end Repair

end DelaunayDirect.WeakPrice
