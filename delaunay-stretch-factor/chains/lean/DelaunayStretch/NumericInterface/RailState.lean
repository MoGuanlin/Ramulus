module

public import DelaunayStretch.NumericInterface.Characteristic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public noncomputable section

namespace DelaunayStretch.Calibration
open Real

structure RailState where
  z : ℝ
  h : ℝ
  H : ℝ
  X : ℝ
  Y : ℝ

def RailState.scale (r : RailState) (c : ℝ) : RailState :=
  ⟨r.z, c * r.h, c * r.H, c * r.X, c * r.Y⟩

def RailState.followedBy (r v : RailState) : RailState :=
  ⟨v.z, r.h * v.h, r.H + r.h * v.H, r.X + r.h * v.X, r.Y + r.h * v.Y⟩

def railWidth (σ : ℝ → ℝ) (l u θ : ℝ) : ℝ :=
  u * exp (-(∫ x in l..θ, 1 / σ x))

def railIntegral (σ : ℝ → ℝ) (l u : ℝ) (v : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ x in l..θ, railWidth σ l u x * v x

def railMeanRate (σ : ℝ → ℝ) (θ : ℝ) : ℝ := 1 / (σ θ * d (σ θ))

def railXRate (σ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  cos θ / d (σ θ) - d (σ θ) * sin θ / σ θ

def railYRate (σ : ℝ → ℝ) (θ : ℝ) : ℝ :=
  sin θ / d (σ θ) + d (σ θ) * cos θ / σ θ

def railFlow (σ : ℝ → ℝ) (l u θ : ℝ) : RailState :=
  ⟨σ θ, railWidth σ l u θ, railIntegral σ l u (railMeanRate σ) θ,
    railIntegral σ l u (railXRate σ) θ, railIntegral σ l u (railYRate σ) θ⟩

namespace RailState

variable (r : RailState)

def shortLength (u : ℝ) : ℝ := r.H - u + r.h
def longLength (u : ℝ) : ℝ := r.H + u - r.h
def longX (u l b : ℝ) : ℝ := r.X + r.h * sin b - u * sin l
def longY (u l b : ℝ) : ℝ := r.Y - r.h * cos b + u * cos l
def switchRadius (s : ℝ) : ℝ := r.h / s
def nextWidth (s t : ℝ) : ℝ := r.h * t / s

end RailState

end DelaunayStretch.Calibration
