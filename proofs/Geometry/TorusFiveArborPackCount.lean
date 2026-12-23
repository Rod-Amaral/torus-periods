import TorusFiveArborGroupPeriod
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

def Good (p a:ℕ) (S:Finset ι) (cols:ι→ℤ) (F:ι→ℕ) (heights:ι→ℤ):Prop:=
  ∀i∈S,∀j∈S,i≠j → F i=F j →
    Gap p a 0 (cols i, heights i) (cols j,heights j)

def Fits (p a:ℕ) (S:Finset ι) (cols:ι→ℤ) (n:ℕ):Prop:=
  ∃F:ι→ℕ,∃heights:ι→ℤ,(S.image F).card≤n ∧ Good p a S cols F heights

noncomputable def need (p:ℕ) [Fact p.Prime]:ℕ→Finset ι→(ι→ℤ)→ℕ
  | 0,S,_=>S.card
  | a+1,S,cols=>
    ((∑r:ZMod p,need p a (child p S cols r) (tail p cols))+p-1)/p

theorem rank (S:Finset ι):∃F:ι→ℕ,(∀i∈S,F i<S.card) ∧ Set.InjOn F ↑S:=by
  let e:=equivFin S
  let f:=fun i=>if h:i∈S then (e ⟨i,h⟩).val else 0
  refine ⟨f,?_,?_⟩
  · intro i hi
    simp only [f,dite_eq_left hi]
    exact (e ⟨i,hi⟩).isLt
  intro i hi j hj E
  have I:i∈S:=hi
  have J:j∈S:=hj
  simp only [f,dite_eq_left I,dite_eq_left J] at E
  exact congrArg Subtype.val (e.injective (Fin.ext E))

omit [Fact p.Prime] in
theorem zero :Fits p 0 S cols n ↔ S.card≤n:=by
  constructor
  · rintro ⟨F,H,K,T⟩
    have I:Set.InjOn F ↑S:=by
      intro i hi j hj E
      by_contra Q
      obtain ⟨_,L,_⟩:=T i hi j hj Q E
      omega
    rwa [card_image_of_injOn I] at K
  intro K
  obtain ⟨F,_,I⟩:=rank S
  exact ⟨F,fun _=>0,card_image_le.trans K,fun _ hi _ hj N E=>False.elim (N (I hi hj E))⟩

theorem ceil_iff (p m n:ℕ) [Fact p.Prime]:(m+p-1)/p≤n ↔ m≤n*p:=by
  rw [←Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul (prime p).pos,Nat.succ_mul]
  have:0<p:=(prime p).pos
  omega

#print axioms zero

end Packing

end Torus.Compression
