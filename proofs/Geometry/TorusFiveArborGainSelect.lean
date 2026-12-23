import TorusFiveArborGainLimit
namespace Torus.Pencil.Trio.Gain
open Finset Torus.Tree Torus.Square
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

def count (z:ℕ→ℤ) (c:T):ℕ:=
  ∑i:T,∑j:T,if color z i j=c then (1:ℕ) else 0

theorem countF (L:Label z):count z=freq3 (frequent L) (single L):=by
  funext c
  simp only [count,L.count]
  rw [neighbors 0,show (0:T)+1=1 by decide,show (0:T)-1=2 by decide]
  rfl

theorem occupied (P:0<count z c):∃i j:T,color z i j=c:=by
  by_contra! h
  simp [count,h] at P

def types (f:T→ℕ) (c:T):Prop:=
  Census f c 6 3 0 ∨ Census f c 4 4 1 ∨ Census f c 5 4 0

def localRule (z:ℕ→ℤ) (c:T):Prop:=
  (count z c=5 ∧ ¬(pile z c 1=1 ∧ pile z c 2=1)) ∨
    (count z c≠5 ∧ ∀r:T,r≠0 → pile z c r%3=0)

theorem select (H:Slim b z):
    ∃c:T,types (count z) c ∧ localRule z c ∧
      ∃i j:T,color z i j=c ∧ 5≤waste 3 2 b z (put i j.val):=by
  obtain ⟨L⟩:=label_exists H.good H.vary
  rcases catalog L H with ⟨i,j,k,X⟩|⟨c,X⟩|⟨i,X⟩|⟨i,X⟩
  · exact (normal H L X).elim
  · have F:count z c=6:=(congrFun (countF L) c).trans X.1.1
    exact ⟨c,.inl (by rw [countF L];exact X.1),.inr ⟨by omega,fun _ n=>sixLimit H X n⟩,
      0,L.A 0,(X.2 0).1,richTop H (X.2 0).2 rfl⟩
  · have F:count z (frequent L i)=4:=(congrFun (countF L) _).trans X.1.1
    exact ⟨frequent L i,.inr (.inl (by rw [countF L];exact X.1)),
      .inr ⟨by omega,fun _ n=>fourLimit H X n⟩,i,L.A i,rfl,richTop H X.2.1 rfl⟩
  have F:count z (frequent L i)=5:=(congrFun (countF L) _).trans X.1.1
  obtain ⟨l,j,J,E,G⟩:=pairTop H X.2
  refine ⟨frequent L i,.inr (.inr (by rw [countF L];exact X.1)),.inl ⟨F,fiveLimit H X⟩,
    l,j,E.trans ?_,G⟩
  rcases J with rfl|rfl
  · rfl
  exact X.2.1.symm

#print axioms select

end Torus.Pencil.Trio.Gain
