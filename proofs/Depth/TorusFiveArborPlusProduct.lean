import TorusFiveArborPlusPair
namespace Torus.Duplex.Partial
open Digits Ovals Finset
variable {p a b k t n u v w : ℕ}

theorem triples_pairs {r s:ℕ} (hr:0<r) (hs:0<s) (co:Nat.Coprime 3 (r*s))
    (base:u+v≤tau r s) (room:u+w≤3^b) (slots:v≤3*w) :
    3*u+2*v≤tau (3*r) (3^(b+1)*s) := by
  obtain ⟨e⟩:Nonempty (Pre u w b):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa using room
  obtain ⟨g⟩:Nonempty (Slot v w):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa [mul_comm] using slots
  obtain ⟨j⟩:Nonempty ((Fin u ⊕ Fin v) ↪ Fin (tau r s)):=by
    apply Function.Embedding.nonempty_of_card_le
    simpa using base
  obtain ⟨f,K⟩:=tau_spec hr hs
  have C:Nat.Coprime (3*3^(b+1)) (r*s):=co.mul_left (co.pow_left _)
  let α:Fin (3*u+2*v) ≃ Id u v:=(Fintype.equivFinOfCardEq (α:=Id u v)
    (n:=3*u+2*v) (by simp [Id,mul_comm])).symm
  have lift (i:Fin (3*u+2*v)):=glue C (ink e g (α i)) (f (j (mark (α i))))
  apply le_tau (by omega:0<3*r)
  refine ⟨fun i=>Classical.choose (lift i),?_⟩
  intro i h l ih il hl L
  obtain ⟨ia,ib,ic,id⟩:=Classical.choose_spec (lift i)
  obtain ⟨ha,hb,hc,hd⟩:=Classical.choose_spec (lift h)
  obtain ⟨la,lb,lc,ld⟩:=Classical.choose_spec (lift l)
  obtain ⟨A,B⟩:=(Torus.split C _ _ _).mp L
  obtain ⟨U,V,W⟩:=clear (line_congr ia ib ha hb la lb A)
    (α.injective.ne ih) (α.injective.ne il) (α.injective.ne hl)
  exact K _ _ _ (j.injective.ne U) (j.injective.ne V) (j.injective.ne W)
    (line_congr ic id hc hd lc ld B)

theorem at_three (hp:p.Prime) (big:3<p) (base:u+v≤p+1) (room:u+w≤3^b) (slots:v≤3*w) :
    3*u+2*v≤tau (3*p) (3^(b+1)*p) := by
  have E:Nat.Coprime 3 p:=(Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
  exact triples_pairs hp.pos hp.pos (E.mul_right E) (by rwa [plane p hp (by omega)]) room slots
end Torus.Duplex.Partial
