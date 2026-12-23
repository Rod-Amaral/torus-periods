import TorusFiveArborPackDigit
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Packing
open Torus.Branch
variable {F:ι→ℕ} {cols heights:ι→ℤ} {S:Finset ι} {t:ℕ}

/-- Record the parent index and the next output digit together. -/
def refineTag (p:ℕ) [Fact p.Prime] (F:ι→ℕ) (H:ι→ℤ) (i:ι):ℕ:=
  (Branch.digit p H i).val+p*F i

theorem sameTag (Q:refineTag p F heights i=refineTag p F heights j):
    F i=F j ∧ Branch.digit p heights i=Branch.digit p heights j:=by
  unfold refineTag at Q
  have K:=congrArg (·%p) Q
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Branch.digit p heights i).val_lt,
    Nat.mod_eq_of_lt (Branch.digit p heights j).val_lt] at K
  rw [K] at Q
  exact ⟨Nat.eq_of_mul_eq_mul_left (prime p).pos (Nat.add_left_cancel Q),ZMod.val_injective p K⟩

theorem tag_count (F:ι→ℕ) (H:ι→ℤ) (S:Finset ι):
    (S.image (refineTag p F H)).card≤(S.image F).card*p:=by
  let R:=(S.image F) ×ˢ (univ:Finset (ZMod p))
  let f:=fun q:ℕ×ZMod p=>q.2.val+p*q.1
  have B:S.image (refineTag p F H)⊆R.image f:=by
    intro i hi
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
    exact mem_image.mpr ⟨(F x,Branch.digit p H x),
      mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩,rfl⟩
  apply (card_le_card B).trans
  exact card_image_le.trans (by simp [R,ZMod.card])

theorem Good.below (G:Good p (a+1) S cols F heights) (r:ZMod p):
    Good p a (child p S cols r) (tail p cols) (refineTag p F heights) (tail p heights):=by
  intro i hi j hj N Q
  obtain ⟨K,L⟩:=sameTag Q
  exact (nextDigit (G i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 N K) L).2

theorem Good.disjoint (G:Good p (a+1) S cols F heights):
    (↑(univ:Finset (ZMod p)):Set (ZMod p)).PairwiseDisjoint
      (fun r=>(child p S cols r).image (refineTag p F heights)):=by
  intro r _ t _ N
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
  obtain ⟨j,hj,Q⟩:=mem_image.mp hy
  obtain ⟨I,X⟩:=mem_filter.mp hi
  obtain ⟨J,Y⟩:=mem_filter.mp hj
  apply N
  have M:i≠j:=by rintro rfl;exact N (X.symm.trans Y)
  obtain ⟨K,L⟩:=sameTag Q.symm
  exact X.symm.trans ((nextDigit (G _ I _ J M K) L).1.trans Y)

theorem Good.lower (G:Good p a S cols F heights):
    need p a S cols≤(S.image F).card:=by
  induction a generalizing S cols F heights with
  | zero=>exact (zero (p:=p) (S:=S) (cols:=cols)).mp ⟨_,_,le_rfl,G⟩
  | succ a ih=>
    rw [need,ceil_iff]
    apply (sum_le_sum (s:=univ) (fun r _=>ih (G.below r))).trans
    rw [←card_biUnion G.disjoint]
    apply le_trans _ (tag_count F heights S)
    apply card_le_card
    intro x hx
    obtain ⟨r,_,K⟩:=mem_biUnion.mp hx
    obtain ⟨i,I,rfl⟩:=mem_image.mp K
    exact mem_image_of_mem _ (mem_filter.mp I).1

#print axioms Good.lower

end Packing

end Torus.Compression
