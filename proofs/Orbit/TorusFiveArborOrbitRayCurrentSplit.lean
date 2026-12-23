import TorusFiveArborOrbitRayCurrentSpectral
namespace Torus.Duplex.Ridge.Current
open Finset
open scoped Classical
noncomputable section
variable {q k d n:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {S T:Finset (ZMod q)} {u v w a b c:ZMod q} {f g h:ZMod q→ZMod q}


variable {α:Type} {A:Finset α} {N:α→ℕ} {Z:α→Finset (ZMod q)}

structure Data (A:Finset α) (T:Finset (ZMod q)) (N:α→ℕ) (Z:α→Finset (ZMod q)):Prop where
  big:100000≤q
  size:A.card+2=q
  room:∑l∈A,N l≤4*(Tᶜ).card
  hit:∀l∈A,(Z l).card≤N l*T.card

def lost (A:Finset α) (Z:α→Finset (ZMod q)):ℕ:=∑l∈A,(q-(Z l).card)

def good (A:Finset α) (Z:α→Finset (ZMod q)):Finset α:=
  A.filter (fun l=>100*(q-(Z l).card)≤q)

def core (A:Finset α) (N:α→ℕ) (Z:α→Finset (ZMod q)):Finset α:=
  (good A Z).filter (fun l=>N l=2)

theorem split (D:Data A T N Z) (W:4000*lost A Z<q*q):
    49*q≤100*T.card ∧ 49*q≤100*(Tᶜ).card:=by
  have H:=sum_le_sum D.hit
  rw [←sum_mul] at H
  have J:=H.trans (Nat.mul_le_mul_right _ D.room)
  have G:A.card*q≤lost A Z+∑l∈A,(Z l).card:=by
    unfold lost
    rw [←sum_add_distrib,←smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ (by intro x _; omega)
  have L:=D.big
  have R:=card_add_card_compl T
  rw [ZMod.card] at R
  have P:3999*(T.card+(Tᶜ).card)^2<
      16000*(Tᶜ).card*T.card+8000*(T.card+(Tᶜ).card):=by
    rw [R]
    nlinarith only [W,G,J,congrArg (·*q) D.size]

  have aux:∀i j:ℕ,100000≤ i+j→3999*(i+j)^2<16000*j*i+8000*(i+j)→
      49*(i+j)≤100*i:=by
    intro i j U V
    by_contra! h
    have B:=Nat.mul_le_mul_right (i+j) h.le
    have F:=Nat.mul_le_mul_right (i+j) U
    zify at V B F
    nlinarith only [V,B,F,sq_nonneg (49*(j:ℤ)-51*i)]
  rw [←R] at L
  have E:=aux _ _ L P
  have I:=aux (Tᶜ).card T.card (by omega) (by nlinarith only [P])
  omega

end
end Torus.Duplex.Ridge.Current
