import TorusFiveArborRealSlice
import TorusFiveArborPoolThreshold
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

open Torus.Compression.Pivot.Majority.Rays.Fan
open Offset Offset.Pool Offset.Pool.Full Offset.Pool.Full.Threshold
variable {i j : ι} {g:ι→Point}

def edge (p a:ℕ) := boundary p a - 2

theorem clear_of_bound (A:Bound (p^a) 2 f V):
    Clear p a (fun i=>(f i).2) (fun i=>(f i).1) V:=by
  intro i I j J k K N U W t c B C D
  apply (A t c).not_gt
  rw [On,←Nat.cast_pow] at B C D
  exact two_lt_card_iff.mpr ⟨i,j,k,mem_filter.mpr ⟨I,B⟩,mem_filter.mpr ⟨J,C⟩,
    mem_filter.mpr ⟨K,D⟩,N,U,W⟩

theorem split_above (hp:p.Prime) (ha:2≤a) (A:Bound (p^a) 2 f V)
    (J:2*p^a<V.card+edge p a) (I:i∈V) (T:j∈V)
    (N:Near.digit p f i≠Near.digit p f j):Near.Split p a f V:=by
  let _:Fact p.Prime:=⟨hp⟩
  let F:=fun i=>(f i).2
  let G:=fun i=>(f i).1
  have E:¬F i≡F j [ZMOD p]:=fun X=>N ((ZMod.intCast_eq_intCast_iff _ _ _).mpr X)
  have C:Clear p a F G V:=clear_of_bound A
  have Q:Fits p a 0 V F:=⟨F,G,C,fun _ _=>.refl _⟩
  have D:=twice (p:=p) ha
  have R:2≤boundary p a:=le_trans (show 2≤1+1 by decide)
    (Nat.add_le_add (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos))
  rw [edge] at J
  have K:=cover Q (by omega) I T E
  have U:=congrArg Finset.card K
  rw [card_union_of_disjoint (fiber_disjoint E)] at U
  have S:=Single.apart (L:=F) (fiber_single (E:=V)) (fiber_single (E:=V)) E
  have B:=compulsory C fiber_sub fiber_sub fiber_single S.flip ha
    (Q.small fiber_sub fiber_sub ⟨_,fiber_mem p T F⟩ S) (by omega)
  have P:=compulsory C fiber_sub fiber_sub fiber_single S ha
    (Q.small fiber_sub fiber_sub ⟨_,fiber_mem p I F⟩ S.flip) (by omega)
  refine ⟨fun v=>decide (v∈fiber p V F (F i)),?_⟩
  intro x X y Y L H
  have Z:∀t,¬Meet p a F G x y t:=by
    simp only [decide_eq_decide] at H
    by_cases M:x∈fiber p V F (F i)
    · exact B _ M _ (H.mp M) L
    exact P _ ((mem_union.mp (K ▸ X)).resolve_left M) _
      ((mem_union.mp (K ▸ Y)).resolve_left (mt H.mpr M)) L
  apply Near.zeroApart hp
  unfold hits
  apply sum_eq_zero
  intro t _
  apply ite_eq_right
  rw [Nat.cast_pow]
  exact Z t.val

end Genuine

end Torus.Projection.Energy.Fill
