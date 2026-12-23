import TorusFiveArborTwinTable
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

open Torus.Pencil.Trio.Deeper
variable {n:ℕ}

theorem modeBound (cap:Plan z B C) (g:3<B) (D:paid z C q 3+n=162)
    (Q:outside z h i q 2 0=81) (u:K):
    9*need (arr z h i q 2) (roomAt z C h i q 2 1) (roomAt z C h i q 2 2) u≤54+n:=by
  by_cases J:ActiveAt z h i (addDigit q 2 u) 3
  · obtain ⟨S,A⟩:=gather cap h i (addDigit q 2 u) (by omega:2≤B)
    have L:=depth cap (by decide:0<3) g.le A J
    have W:=next_flow z h i 2 (keep q 2 u)
    have F:=discount (p:=q) (u:=u) (d:=2) cap (by omega) A
    rw [←pay_same z C ((keep q 2 u).of_dvd (pow_dvd_pow _ (by decide:3≤2+2)))] at L
    rw [show (2:ℕ)+1=3 by decide] at W
    omega
  have X (j:K):arr z h i q 2 j u=0:=by
    by_contra C
    obtain ⟨k,B⟩:=card_pos.mp (Nat.pos_of_ne_zero C)
    exact J ⟨j,k,B⟩
  have Y (j:K):Wing.next (arr z h i q 2) (roomAt z C h i q 2 1) (roomAt z C h i q 2 2) j u=0:=by
    simp [Wing.next,X,top,basic,alt]
  rw [need,Y,Y,Y]
  exact (by decide +kernel:9*Wing.cost 0 0 0≤54).trans (Nat.le_add_right _ _)

def twinList (n:ℕ) := if n=0 then fullTwin else shortTwin

theorem modeRow (cap:Plan z B C) (g:3<B) (D:paid z C q 3+n=162) (small:n≤9)
    (Q:outside z h i q 2 0=81) (P:hits z h i q 4=9)
    (U:roomAt z C h i q 2 1+roomAt z C h i q 2 2=6 ↔ n=0):
    encode (layout z C h q 2 i)∈twinList n ∧ (n=0 ∨ n=9):=by
  obtain ⟨R,H⟩:=gather cap h i q (by omega:1≤B)
  rw [show (1:ℕ)+1=2 by decide] at H
  obtain ⟨a,b,c,F,G,W,_⟩:=H.names
  obtain ⟨s,t,v,E⟩:=as_picture F G W
  have T:twinModes (arr z h i q 2):=by rw [E];exact twinTable a b c s t v (by rw [←E];exact full P)
  have L:=modeBound cap g D Q
  have S:=canPay cap h i q (by omega:2≤B)
  have A:=roomAt_le z C h i q 2 1
  have B0:=roomAt_le z C h i q 2 2
  unfold layout nextType twinList
  by_cases e:n=0
  · have X:roomAt z C h i q 2 1=3:=by omega
    have Y:roomAt z C h i q 2 2=3:=by omega
    rw [X,Y] at S L
    rw [X,Y,ite_eq_left e]
    exact ⟨T.1 S (fun u=>by have:=L u;omega),.inl e⟩
  rw [ite_eq_right e]
  obtain ⟨F,u,V⟩:=T.2 ⟨_,Nat.lt_succ_iff.mpr A⟩ ⟨_,Nat.lt_succ_iff.mpr B0⟩
    (by dsimp only;omega) S (fun u=>by dsimp only;have:=L u;omega)
  dsimp only at V
  exact ⟨F,.inr (by have:=L u;omega)⟩

#print axioms modeRow

end Torus.Pencil.Fuse.Arbor
