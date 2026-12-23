import TorusFiveArborCopiesSheet
namespace Torus.Projection.Box.Copies
open Finset Torus.Shear Rigid Torus.Pencil Torus.Tree
open scoped Classical
variable {ι κ:Type} {p q a b k m n r s t d:ℕ} [Fact p.Prime]
variable {f:ι→Point} {g:κ→Finset ι} {S T:Finset κ} {V W:Finset ι} {i j l:κ}

theorem space (N:0<m) (H:safe m n f V):V.card≤tau m n:=by
  let e:Fin V.card ≃ ↥V:=(Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
  have E {i j:Fin V.card} (I:i≠j):(e i).val≠(e j).val:=fun F=>I (e.injective (Subtype.ext F))
  exact le_tau N ⟨fun i=>f (e i).val,fun i j l A B C=>
    H _ (e i).property _ (e j).property _ (e l).property (E A) (E B) (E C)⟩

theorem Family.base (ha:0<a) (H:Family (p^a) (p^b) f g S) (K:1<S.card):
    heightIndex p a≤b:=by
  obtain ⟨i,I,j,J,U⟩:=one_lt_card.mp K
  have G:=space (Nat.pow_pos (prime p).pos) (H.free _ I _ J U)
  rw [card_union_of_disjoint (H.split i I j J U),H.size i I,H.size j J,←two_mul] at G
  exact (power_full_iff (prime p) ha).mp (le_antisymm (tau_bound _ _) G)

def strip (p:ℕ) (f:ι→Point) (x:ι):Point:=((f x).1,(f x).2/p)

theorem division (H:safe m (p*n) f V) {c:ℕ}
    (L:∀x∈V,label f p x=c):safe m n (strip p f) V:=by
  have R (x:ι) (X:x∈V): (f x).2=(c:ℤ)+p*(strip p f x).2:=by
    have T:(f x).2%(p:ℤ)=(c:ℤ):=by
      rw [←L x X,label,ZMod.val_intCast]
    rw [←T]
    exact (Int.emod_add_mul_ediv _ _).symm
  intro x X y Y z Z A B C
  rintro ⟨i,j,u,v,F,G,U,W⟩
  apply H _ X _ Y _ Z A B C
  refine ⟨i,j,u,p*v,F,?_,U,?_⟩
  · rw [R y Y,R x X,add_sub_add_left_eq_sub,←mul_sub,mul_left_comm i,Nat.cast_mul]
    exact G.mul_left'
  rw [R z Z,R x X,add_sub_add_left_eq_sub,←mul_sub,mul_left_comm j,Nat.cast_mul]
  exact W.mul_left'

theorem Family.down (H:Family m (p^(b+1)) f g S) (U:T⊆S) {c:ℕ}
    (L:∀i∈T,∀x∈g i,label f p x=c):
    Family m (p^b) (strip p f) g T:=by
  refine ⟨fun i I=>H.size i (U I),fun i I j J=>H.split i (U I) j (U J),?_⟩
  intro i I j J D
  apply division (c:=c)
  · rw [←pow_succ']
    exact H.free _ (U I) _ (U J) D
  intro x X
  exact (mem_union.mp X).elim (L i I x) (L j J x)

#print axioms Family.down

end Torus.Projection.Box.Copies
