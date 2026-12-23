import TorusFiveBridgePair
namespace Torus.Bridge
open Finset Torus.Strips
open scoped Classical
variable {q p : ℕ} [Fact q.Prime] [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

def Test (q p : ℕ) :=
  q*q*(q-1)+(p+1)*p*(q+1)+3*q*(p+q)<q*p*(p+q)

omit [Fact q.Prime] [Fact p.Prime] in
theorem test (large : 21≤q) (gap : 4*q≤p) (up : p≤12*q+4) : Test q p := by
  have one : 1≤q := by omega
  unfold Test
  zify [one] at large gap up ⊢
  have a : 0 ≤ (q:ℤ)^2-20*q-5 := by nlinarith
  have b : 0 < 3*(q:ℤ)^2-34*q-4 := by nlinarith
  nlinarith [mul_nonneg a (sub_nonneg.mpr gap),
    mul_nonneg (sub_nonneg.mpr up) (sub_nonneg.mpr gap),
    mul_pos (show (0:ℤ)<q by omega) b]

theorem Board.not_dense (h : Board q p f) (test : Test q p) {V : Finset I} {u:Q}
    (a : ∀ i∈V, low q (f i)=u) (dense : q*(p+1)≤V.card+4*q) : False := by
  have cnt := h.plane_bound a
  have e := Nat.sub_add_cancel (show 1≤q by have := h.odd;omega)
  have f₁ := Nat.mul_le_mul_right (q-1)
    (show V.card≤V.card-q*q+q*q by omega)
  unfold Test at test
  nlinarith [Nat.mul_le_mul_right (p+q) dense,
    congrArg (fun x => V.card*x) e]

#print axioms Board.not_dense
end Torus.Bridge
