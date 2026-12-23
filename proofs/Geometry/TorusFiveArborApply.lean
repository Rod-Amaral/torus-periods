import TorusFiveArborSym
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def invariant (Q:Map'→Prop):Prop :=
    (∀M v,Q (shiftCols M v) → Q M) ∧ (∀M,Q (reflect M) → Q M)

theorem invar0 :invariant target0:=by
  constructor
  · rintro M v ⟨i,u,U⟩
    exact ⟨i,u+v,U⟩
  rintro M ⟨i,u,U⟩
  exact ⟨i,-u,U⟩

theorem invar4 :invariant target4:=by
  constructor
  · rintro M v ⟨F,i,u,U⟩
    refine ⟨fun w=>?_,i,u+v,U⟩
    simpa only [span,masses,shiftCols,sub_add_cancel] using F (w-v)
  rintro M ⟨F,i,u,U⟩
  refine ⟨fun w=>?_,i,-u,U⟩
  simpa only [span,masses,reflect,neg_neg] using F (-w)

theorem verifies.sorted {Q:Map'→Prop} (V:verifies x Q) (H:clean M x)
    (A:∀i:K,arrangementOf (M i)∈forms 1) (O:orderOK (countsOf (encode (M 0)))):Q M:=by
  obtain ⟨a,L,U⟩:=bundled (by decide:1≤9) _ (A 0)
  obtain ⟨b,N,W⟩:=bundled (by decide:1≤9) _ (A 1)
  obtain ⟨c,R,Z⟩:=bundled (by decide:1≤9) _ (A 2)
  rw [U.2] at O
  have P:=H.accord U W Z
  have T:=H.accord W Z U
  have G:=H.accord Z U W
  have B:=V a L O b N c R ⟨_,U.1,P⟩ ⟨_,W.1,T⟩ ⟨_,Z.1,G⟩ _ U.1 P _ W.1 T _ Z.1 G
  have D:trio (encode (M 0)) (encode (M 1)) (encode (M 2))=M:=by
    funext j
    unfold trio
    rw [decode,decode,decode]
    rcases digits j with rfl|rfl|rfl <;> rfl
  rwa [D] at B

theorem verifies.apply {Q:Map'→Prop} (V:verifies x Q) (J:invariant Q) (H:clean M x)
    (A:∀i:K,arrangementOf (M i)∈forms 1):Q M:=by
  obtain ⟨v,_,T⟩:=exists_min_image univ (masses M 0) univ_nonempty
  have P:=T (1+v) (mem_univ _)
  have U:=T (2+v) (mem_univ _)
  apply J.1 _ v
  rcases le_total (masses M 0 (1+v)) (masses M 0 (2+v)) with D|D
  · apply V.sorted (H.shift v) (fun i=>by rw [show (shiftCols M v i)=(fun u=>M i (u+v)) from rfl,order_shift];exact A i)
    change masses M 0 (0+v)≤masses M 0 (1+v) ∧ masses M 0 (1+v)≤masses M 0 (2+v)
    rw [zero_add]
    exact ⟨P,D⟩
  apply J.2
  apply V.sorted (H.shift v).flip
  · intro i
    rw [flip_order]
    exact (order_shift (M i) v).symm ▸ A i
  change masses M 0 (-0+v)≤masses M 0 (-1+v) ∧ masses M 0 (-1+v)≤masses M 0 (-2+v)
  rw [neg_zero,zero_add,show -(1:K)=2 by decide,show -(2:K)=1 by decide]
  exact ⟨U,D⟩

#print axioms verifies.apply

end Torus.Pencil.Fuse.Arbor
