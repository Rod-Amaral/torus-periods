import TorusFiveArborLevelFront
namespace Torus.Pencil.Trio.Gain.Front
open Finset Torus.Tree Torus.Square Torus.Pencil.Arbor.Depth
variable {a b d n x y:ℕ} {z : ℕ → ℤ}
local notation "T" => ZMod 3
variable {i j k l r s t u v w c:ZMod 3} {M R:ZMod 3→ZMod 3}

variable {L:Label z}

theorem unitPart (H:Slim b z) (E:color z i j=frequent L i):
    3≤part 2 0 z (put i j.val):=by
  obtain ⟨k,nb,Y⟩:=unit_gap L H.good (H.vary i) E (by decide:0<3^0)
  rw [put_zero,Nat.zero_add,Nat.zero_add] at Y
  norm_num at Y
  unfold part
  rcases cases3 k with rfl|rfl|rfl
  · contradiction
  · omega
  omega

theorem richFirst (H:Slim b z) (P:rich (frequent L) (single L) i)
    (E:color z i j=frequent L i):4≤part 2 0 z (put i j.val)+part 2 1 z (put i j.val):=by
  have X:=deep_one_gap L H.good H.flat E (by decide:(1:T)≠0) P.1.1 P.2.1
  have W:=unitPart H E
  unfold part at *
  omega

theorem pairFirst (H:Slim b z) (P:pair (frequent L) (single L) i):
    ∃l j:T,(l=i ∨ l=i+1) ∧ color z l j=frequent L l ∧
      4≤part 2 0 z (put l j.val)+part 2 1 z (put l j.val):=by
  refine ⟨i,L.A i,.inl rfl,rfl,?_⟩
  have e:color z i (L.A i)=frequent L i:=rfl
  have W:=unitPart H e
  unfold part at *
  rcases P.2.2.2.2.1 with v|v
  · have U:=deep_one_gap L H.good H.flat e (by decide:(1:T)≠0) P.2.2.1.1 v
    omega
  have U:=deep_one_gap L H.good H.flat e (by decide:(2:T)≠0) P.2.2.1.2 v
  omega

theorem pickEarly (H:Slim b z):
    ∃c:T,types (count z) c ∧ localRule z c ∧
      ∃i j:T,color z i j=c ∧ 4≤part 2 0 z (put i j.val)+part 2 1 z (put i j.val):=by
  obtain ⟨L⟩:=label_exists H.good H.vary
  rcases catalog L H with ⟨i,j,k,X⟩|⟨c,X⟩|⟨i,X⟩|⟨i,X⟩
  · exact (normal H L X).elim
  · have F:count z c=6:=(congrFun (countF L) c).trans X.1.1
    exact ⟨c,.inl (by rw [countF L];exact X.1),.inr ⟨by omega,fun _ n=>sixLimit H X n⟩,
      0,L.A 0,(X.2 0).1,richFirst H (X.2 0).2 rfl⟩
  · have F:count z (frequent L i)=4:=(congrFun (countF L) _).trans X.1.1
    exact ⟨frequent L i,.inr (.inl (by rw [countF L];exact X.1)),
      .inr ⟨by omega,fun _ n=>fourLimit H X n⟩,i,L.A i,rfl,richFirst H X.2.1 rfl⟩
  have F:count z (frequent L i)=5:=(congrFun (countF L) _).trans X.1.1
  obtain ⟨l,j,J,E,G⟩:=pairFirst H X.2
  refine ⟨frequent L i,.inr (.inr (by rw [countF L];exact X.1)),.inl ⟨F,fiveLimit H X⟩,
    l,j,E.trans ?_,G⟩
  rcases J with rfl|rfl
  · rfl
  exact X.2.1.symm

#print axioms pickEarly

end Torus.Pencil.Trio.Gain.Front
