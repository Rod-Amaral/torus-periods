import TorusFiveArborMosaicPlots
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


def fourAt (a d:ℕ) (r:ℤ) (m:Fin 4):ZMod (2^a):=↑(r+(2^d:ℕ)* (m.val:ℤ))

theorem fourAt_inj (r:ℤ) (N:d+2≤a):Function.Injective (fourAt a d r):=by
  intro i j E
  have K:=baseEq (p:=2) N ((ZMod.intCast_eq_intCast_iff _ _ _).mp E)
  rw [pow_add,Nat.cast_mul] at K
  have W:=Int.ModEq.mul_left_cancel' (by positivity) (K.add_left_cancel' r)
  apply Fin.ext
  norm_num [Int.ModEq] at W
  omega

theorem Board.plotFour (F:Board 3 a (b+1) t) (N:d+2≤a)
    (restrict:∀l v,F.h (l,x,v) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)] → F.rootAt x l v=P)
    (S:F.S (k,x,w)∈F.plots x P)
    (outside:¬F.h (k,x,w) ≡ F.h (i,x,u) [ZMOD (2^d:ℕ)]):
    5≤(F.plots x P).card:=by
  let r:=F.h (i,x,u)
  let A:=univ.image (fourAt a d r)
  have size:A.card=4:=by unfold A;rw [card_image_of_injective _ (fourAt_inj r N),card_univ,Fintype.card_fin]
  have equal (m:Fin 4):r ≡ r+(2^d:ℕ)*(m.val:ℤ) [ZMOD (2^d:ℕ)]:=
    Int.modEq_iff_add_fac.mpr ⟨_,rfl⟩
  have good:A⊆F.plots x P:=by
    intro z Z
    obtain ⟨m,_,rfl⟩:=mem_image.mp Z
    refine mem_filter.mpr ⟨mem_univ _,.inl ⟨d,by omega,_,rfl,⟨i,u,equal m⟩,?_⟩⟩
    exact fun l v e=>restrict l v (e.trans (equal m).symm)
  have extra:F.S (k,x,w)∉A:=by
    intro X
    obtain ⟨m,_,G⟩:=mem_image.mp X
    exact outside ((baseEq (show d≤a by omega) ((ZMod.intCast_eq_intCast_iff _ _ _).mp G.symm)).trans
      (equal m).symm)
  have C:=card_le_card (insert_subset S good)
  rw [card_insert_of_notMem extra,size] at C
  exact C

end
end Torus.Duplex.Ridge
