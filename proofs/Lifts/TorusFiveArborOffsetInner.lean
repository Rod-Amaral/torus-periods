import TorusFiveArborOffsetStep
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Pivot
open Torus.Chain Torus.Pencil.Arbor.Depth
variable {W Z:ℤ} {j₀ t:ℕ}

namespace Majority
variable {S T₀:Finset (ZMod (p^k))} {A₁ B₁ C₁:Point} {σ:ι→κ}

namespace Rays
variable {F:ι→Point} {M:Finset ι} {θ:ZMod (p^k)}

namespace Fan
open Torus.Compression.Sums
variable {F₀ G:ι→ℤ} {I J K E:Finset ι} {α β γ δ μ ν ξ:ZMod p} {c₀ t₀:ℤ}

namespace Offset
variable {F₁ F₂ F₃:ι→ZMod p} {N e b₀:ℕ} {u₀ v₀ w₀ l₀:ℤ}

theorem Step.bounds (P:Three p N h F₀ G E I J K δ)
    (Q:N=a+h+k) (U:I.Nonempty) (V:J.Nonempty)
    (S:Step p a h F₀ G I J K F₁ F₂ F₃):
    (∀x,units p h (sliceAt I F₁ x).card≤p^k) ∧
    (∀y,(sliceAt J F₂ y).card≤p^k) ∧ (∀z,(sliceAt K F₃ z).card≤p^k):=by
  obtain ⟨x,R⟩:=keep U F₁
  obtain ⟨y,T⟩:=keep V F₂
  have B (x y z:ZMod p):Three p N h F₀ G E (sliceAt I F₁ x) (sliceAt J F₂ y)
      (sliceAt K F₃ z) δ:=P.subset piece_of piece_of piece_of
  refine ⟨?_,?_,?_⟩
  · intro u
    obtain ⟨_,_,L,M,_⟩:=S u y (-(u+y)) (by simp)
    have D:=B u y 0
    exact lowMax Q P.clear D.fst D.snd T P.pos D.low D.mid L M
  · intro u
    obtain ⟨_,_,L,M,_⟩:=S x u (-(x+u)) (by simp)
    have D:=B x u 0
    exact highMax Q P.clear D.fst D.snd R P.pos D.low D.mid L M
  intro u
  obtain ⟨_,_,L,_,M⟩:=S x (-(x+u)) u (by ring)
  have D:=B x 0 u
  exact highMax Q P.clear D.fst D.thd R P.pos D.low D.top L M

theorem Three.inner {k:ℕ} (P:Three p N h F₀ G E I J K δ) (Q:N=a+h+k)
    (X:Track p a F₀ G I t₀ c₀)
    (Y:Track p (a+h) F₀ G J t₀ c₀) (Z:Track p (a+h) F₀ G K t₀ c₀):
    Fit p k (units p h I.card) J.card K.card:=by
  induction k generalizing a t₀ c₀ I J K with
  | zero=>
    apply Sums.empty
    intro W
    exact P.finish (by omega) X Y Z (card_pos.mp (units_pos.mp W.1))
      (card_pos.mp W.2.1) (card_pos.mp W.2.2)
  | succ k ih=>
    by_cases D:0<units p h I.card ∧ 0<J.card ∧ 0<K.card
    · obtain ⟨A,B,C,S⟩:=P.next X Y Z
      obtain ⟨L,M,T⟩:=S.bounds P (k:=k) (by omega)
        (card_pos.mp (units_pos.mp D.1)) (card_pos.mp D.2.1)
      have V:Fit p (k+1) (∑x,units p h (sliceAt I A x).card) (∑y,(sliceAt J B y).card)
          (∑z,(sliceAt K C z).card):=by
        apply Sums.merge L M T
        intro u v w H
        obtain ⟨_,_,F,G₁,H₁⟩:=S u v w H
        exact ih (P.subset piece_of piece_of piece_of) (by omega) F G₁ H₁
      rw [mass,mass] at V
      exact V.smaller (by rw [←mass I A];exact units_sum _) le_rfl le_rfl
    exact Sums.empty D

#print axioms Three.inner

end Offset

end Fan

end Rays

end Majority

end Pivot

end Torus.Compression
