import TorusFiveBraidExtend

namespace Torus.Paired.Braid
open Finset Tall Shear
open scoped Classical
variable {a p n : ℕ} [Fact p.Prime] (B : Board a p n)

theorem rows {ι:Type} {S:Finset ι} {U V:ι→ZMod p} (r:regular S U V)
    (m:mixed S V) : (S.image V).card=2 := by
  obtain ⟨eq,h⟩:=size r m
  have E:S.card=∑ y ∈ S.image V, (S.filter fun j => V j=y).card :=
    card_eq_sum_card_fiberwise (f:=V) (fun i hi => mem_image_of_mem V hi)
  have f:S.card=(S.image V).card*p:=by
    rw [E,←smul_eq_mul,←sum_const]
    apply sum_congr rfl
    intro y hy
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hy
    exact h i hi
  exact Nat.eq_of_mul_eq_mul_right (Tree.prime p).pos (f.symm.trans eq)

theorem no_three {ι:Type} {S:Finset ι} {U V:ι→ZMod p} (r:regular S U V)
    (g:ZMod p→ZMod p) {i j l:ι} (hi:i∈S) (hj:j∈S) (hl:l∈S)
    (ij:i≠j) (il:i≠l) (jl:j≠l) (x:U i=g (V i)) (y:U j=g (V j)) (z:U l=g (V l)) :
    False := by
  by_cases m:mixed S V
  · have f {i j:ι} (hi:i∈S) (hj:j∈S) (ij:i≠j) (x:U i=g (V i)) (y:U j=g (V j)) :
        V i≠V j := fun h=> ij (inject r m hi hj (by rw [x,y,h]) h)
    have big:2<(S.image V).card := two_lt_card.mpr
      ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,_,mem_image_of_mem _ hl,
        f hi hj ij x y,f hi hl il x z,f hj hl jl y z⟩
    exact (rows r m).not_gt big
  have same {j} (hj:j∈S) : V j=V i := by_contra fun e=>m ⟨j,hj,i,hi,e⟩
  apply jl
  exact (r i hi 0).unique ⟨hj,ij,by rw [x,y,same hj,zero_mul,sub_self]⟩
    ⟨hl,il,by rw [x,z,same hl,zero_mul,sub_self]⟩

theorem Board.within (co:Nat.Coprime 2 (p*n)) (ha:1≤a) {i j l:Idx a p}
    (h:Line (W a) (H a) (B.f i) (B.f j) (B.f l)) :
    ∃ S, regular S B.X B.Y ∧ i∈S ∧ j∈S ∧ l∈S := by
  obtain ⟨m,o,d,e,X,Y,R,T⟩ := h
  obtain ⟨D,s,b⟩:=extend ha d e
  refine ⟨B.on (B.f i) D,?_,mem_filter.mpr ⟨mem_univ _,0,by simp⟩,
    mem_filter.mpr ⟨mem_univ _,b _ _ ⟨m,X,Y⟩⟩,mem_filter.mpr ⟨mem_univ _,b _ _ ⟨o,R,T⟩⟩⟩
  rcases s with s|⟨t,rfl⟩
  · exact B.paired co _ s
  exact B.vertical_pair co t i

#print axioms no_three
#print axioms Board.within
end Torus.Paired.Braid
