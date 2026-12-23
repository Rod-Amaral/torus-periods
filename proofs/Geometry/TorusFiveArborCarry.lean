import TorusFiveArborFree
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

variable {R S:K→ℕ}
theorem canPay (cap:Plan z B C) (h i:K) (p:ℤ) (g:d≤B):
    space (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2):=by
  intro j u H
  obtain ⟨k,E⟩:=card_pos.mp H
  have P:=lineCap E cap 1 k g (.inl (by decide))
  have Q:=lineCap E cap 2 k g (.inl (by decide))
  unfold roomAt
  omega

theorem discount (cap:Plan z B C) (g:d≤B)
    (H:Cells (arr z h i (addDigit p d u) (d+1)) S):
    need (arr z h i p d) (roomAt z C h i p d 1) (roomAt z C h i p d 2) u ≤ Price S:=by
  let R:=fun j=>top (arr z h i p d j u) (vacant z C h i p d u j)
  have V:Refines R S:=by
    intro j
    have B:arr z h i p d j u≤3:=(card_le_univ _).trans (ZMod.card 3).le
    obtain ⟨a,A,T⟩:=H j
    refine ⟨small _ _ B,H.rows j,?_⟩
    rw [T]
    exact Envelope.picks _ _ _ (canPrice cap g A) B
  exact (decrease V (by decide:0≤3) (by decide:0≤3)).1

theorem defer (cap:Plan z B C) (g:d≤B) (H:Cells (arr z h i p d) R)
    (V:ActiveAt z h i p d):
    ∃u:K,ActiveAt z h i (addDigit p d u) (d+1) ∧
       ∀S,Cells (arr z h i (addDigit p d u) (d+1)) S→
          Demand R (roomAt z C h i p d 1) (roomAt z C h i p d 2)≤Price S:=by
  let x:=roomAt z C h i p d 1
  let y:=roomAt z C h i p d 2
  by_cases Z:Demand R x y=0
  · obtain ⟨j,k,B⟩:=V
    obtain ⟨u,T⟩:=cover B
    exact ⟨u,⟨j,k,T⟩,fun _ _=>Z.le.trans (Nat.zero_le _)⟩
  obtain ⟨a,b,c,A,B,D,L⟩:=H.names
  have W:∃u:K,Demand R x y ≤need (arr z h i p d) x y u:=by
    rw [L]
    exact transfer A B D (canPay cap h i p g) (roomAt_le _ _ _ _ _ _ _) (roomAt_le _ _ _ _ _ _ _)
  obtain ⟨u,U⟩:=W
  refine ⟨u,?_,fun _ e=>U.trans (discount cap g e)⟩
  by_contra N
  have E (j:K):arr z h i p d j u=0:=by
    by_contra P
    obtain ⟨k,F⟩:=card_pos.mp (Nat.pos_of_ne_zero P)
    exact N ⟨j,k,F⟩
  have P (j:K):Wing.next (arr z h i p d) x y j u=0:=by
    simp [Wing.next,E,top,basic,alt]
  rw [need,P,P,P,show Wing.cost 0 0 0=0 by decide +kernel] at U
  exact Z (Nat.eq_zero_of_le_zero U)


#print axioms defer

end Torus.Pencil.Fuse.Arbor
