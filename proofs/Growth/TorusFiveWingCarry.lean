import TorusFiveWingLast
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

variable {R S:K→ℕ}
theorem allowed (cap:FitsSlots 3 4 4 z) (h i:K) (p:ℤ) (g:d≤4):
    space (arr z h i p d) (left z h i p d 1) (left z h i p d 2):=by
  intro j u H
  obtain ⟨k,E⟩:=card_pos.mp H
  have P:=total_at E cap 1 k g (.inl (by decide))
  have Q:=total_at E cap 2 k g (.inl (by decide))
  unfold left
  omega

theorem cheaper (cap:FitsSlots 3 4 4 z) (g:d≤4)
    (H:Cells (arr z h i (addDigit p d u) (d+1)) S):
    need (arr z h i p d) (left z h i p d 1) (left z h i p d 2) u ≤ Price S:=by
  let R:=fun j=>top (arr z h i p d j u) (spaceAt z h i p d u j)
  have V:Refines R S:=by
    intro j
    have B:arr z h i p d j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
    obtain ⟨a,A,T⟩:=H j
    refine ⟨small _ _ B,H.rows j,?_⟩
    rw [T]
    exact Envelope.picks _ _ _ (priced cap g A) B
  exact (decrease V (by decide:0≤3) (by decide:0≤3)).1

theorem carry (cap:FitsSlots 3 4 4 z) (g:d≤4) (H:Cells (arr z h i p d) R)
    (V:ActiveAt z h i p d):
    ∃u:K,ActiveAt z h i (addDigit p d u) (d+1) ∧
       ∀S,Cells (arr z h i (addDigit p d u) (d+1)) S→
          Demand R (left z h i p d 1) (left z h i p d 2)≤Price S:=by
  let x:=left z h i p d 1
  let y:=left z h i p d 2
  by_cases Z:Demand R x y=0
  · obtain ⟨j,k,B⟩:=V
    obtain ⟨u,T⟩:=cover B
    exact ⟨u,⟨j,k,T⟩,fun _ _=>Z.le.trans (Nat.zero_le _)⟩
  obtain ⟨a,b,c,A,B,D,L⟩:=H.names
  have W:∃u:K,Demand R x y ≤need (arr z h i p d) x y u:=by
    rw [L]
    exact transfer A B D (allowed cap h i p g) (by unfold x left;omega) (by unfold y left;omega)
  obtain ⟨u,U⟩:=W
  refine ⟨u,?_,fun _ e=>U.trans (cheaper cap g e)⟩
  by_contra N
  have E (j:K):arr z h i p d j u=0:=by
    by_contra P
    obtain ⟨k,F⟩:=card_pos.mp (Nat.pos_of_ne_zero P)
    exact N ⟨j,k,F⟩
  have P (j:K):next (arr z h i p d) x y j u=0:=by
    simp [next,E,top,basic,alt]
  rw [need,P,P,P,show cost 0 0 0=0 by decide +kernel] at U
  exact Z (Nat.eq_zero_of_le_zero U)

#print axioms carry

end Torus.Pencil.Fuse.Wing
