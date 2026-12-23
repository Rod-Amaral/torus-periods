import TorusFiveArborOrbitRayGladeNormal
namespace Torus.Duplex.Forest
open Finset
open scoped Classical
noncomputable section
variable {α β ι:Type} {n m k h d r a b:ℕ}

variable {G:Route α h} {x y:α} {i j:Fin h} {I J:Finset (Fin h)} {u v w:Word h}

def Abelian (G:Route α h) (m:ℕ):Prop:=
  ∀x u v,loop G m x u → loop G m x v → straight (u++v) → u++v=v++u

theorem Abelian.bad (L:Abelian G m) (U:loop G m x u) (V:loop G m x v)
    (A:u.head?=some i) (B:u.getLast?=some j) {s:Fin h} (C:v.getLast?=some s):s=i ∨ s=j:=by
  by_cases I:s=i
  · exact .inl I
  have E:straight (v++u):=V.2.1.next U.2.1 (by simp [A,C,I])
  have K:=congrArg List.getLast? (L x v u V U E)
  simp [List.getLast?_append,B,C] at K
  exact .inr K.symm

theorem ends (U:u≠[]):∃i j,u.head?=some i ∧ u.getLast?=some j:=by
  obtain ⟨i,v,rfl⟩:=List.exists_cons_of_ne_nil U
  exact ⟨i,v.getLast?.getD i,rfl,List.getLast?_cons⟩

theorem Abelian.clean (L:Abelian G (n+n)):Clean G n:=by
  intro x
  by_cases E:∃w,loop G (n+n) x w
  · obtain ⟨w,W⟩:=E
    obtain ⟨i,j,A,B⟩:=ends W.1
    let T:Finset (Fin h):={i,j}
    have C:T.card≤2:=(card_insert_le _ _).trans (by simp)
    refine ⟨Tᶜ,by rw [card_compl,Fintype.card_fin];omega,?_⟩
    apply Unique.tree'
    apply Unique.of_no_loop
    intro v V K
    obtain ⟨_,s,_,S⟩:=ends V.1
    have X:s∉T:=mem_compl.mp (K.2 s S)
    exact X (by simpa [T] using L.bad W V A B S)
  refine ⟨univ,by simp,Unique.tree' (Unique.of_no_loop ?_)⟩
  exact fun v V=>False.elim (E ⟨v,V⟩)

end
end Torus.Duplex.Forest
