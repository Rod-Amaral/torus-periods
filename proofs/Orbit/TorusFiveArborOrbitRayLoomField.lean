import TorusFiveArborOrbitRayLoom
namespace Torus.Duplex.Loom
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime]


theorem twins (O:2<q):
    ∃D:ZMod q,¬IsSquare D ∧ ¬IsSquare (1-D):=by
  obtain ⟨d,N⟩:=FiniteField.exists_nonsquare
    (show ringChar (ZMod q)≠2 by rw [ZMod.ringChar_zmod_n];omega)
  have D:d≠0:=fun E=>N (by rw [E];exact IsSquare.zero)
  by_contra! h
  let A:={x:ZMod q // x≠0 ∧ IsSquare x}
  have T (x:A):¬IsSquare (d*x.val):=by
    intro I
    have :=I.div x.property.2
    rw [mul_div_cancel_right₀ _ x.property.1] at this
    exact N this
  let f:A→A:=fun x=>⟨1-d*x.val,
    sub_ne_zero.mpr (fun E=>T x (by rw [←E];exact IsSquare.one)),h _ (T x)⟩
  have I:Function.Injective f:=by
    intro x y E
    have K:=congrArg Subtype.val E
    exact Subtype.ext (mul_left_cancel₀ D (sub_right_inj.mp K))
  obtain ⟨x,H⟩:=Finite.surjective_of_injective I ⟨1,one_ne_zero,IsSquare.one⟩
  have G:1-d*x.val=1:=congrArg Subtype.val H
  exact mul_ne_zero D x.property.1 (sub_eq_self.mp G)

theorem symbol (O:2<q) {x:ZMod q} (H:x≠0):
    x^(q/2)=1 ∨ x^(q/2)=-1:=by
  obtain ⟨k,E⟩:=(Fact.out:q.Prime).odd_of_ne_two (by omega)
  apply sq_eq_one_iff.mp
  rw [←pow_mul,show q/2*2=q-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one H

theorem minus (O:2<q) {x:ZMod q} (N:¬IsSquare x):x^(q/2)=-1:=by
  have H:x≠0:=fun G=>N (by rw [G];exact IsSquare.zero)
  have J:=FiniteField.isSquare_iff
    (show ringChar (ZMod q)≠2 by rw [ZMod.ringChar_zmod_n];omega) H
  rw [ZMod.card] at J
  exact (symbol O H).resolve_left (mt J.mpr N)

theorem sign_ne (O:2<q):(1:ZMod q)≠-1:=by
  intro H
  have E:(2:ZMod q)=0:=by linear_combination H
  have ne:¬q∣2:=Nat.not_dvd_of_pos_of_lt (by decide) O
  exact ne ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using E))

end Torus.Duplex.Loom
