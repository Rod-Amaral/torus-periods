import TorusFiveArborTrineNear
namespace Torus.Pencil.Arbor.Depth.Trine
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth
open Torus.Pencil.Arbor.Depth.Duet
variable {C I J K L:ZMod 3}

structure Node (a t D c n:ℕ) (z:ℕ→ℤ) (f:ℕ→F):Prop where
  proof:Barren 3 D t (a+t+1) n z
  tint:Tint 3 (a+t+2) t z f
  depth:t<D
  free:∀C:F,OpenLevels 3 (a+t+1) t D z f C
  lim:n≤heightIndex 3 (a+1)+D+(t+1)
  exact_height:n=a+t+2+(a+c+D+1)

def Rich (m q:ℕ) (f:ℕ→F):Prop:=∀A:F,q<away 3 m f A

theorem Rich.less (R:Rich m v f) (K:u≤v):Rich m u f:=fun A=>K.trans_lt (R A)

theorem Rich.other (R:Rich m (2*q) f) (A:F):∃B:F,A≠B ∧ q<groupSize 3 m f B:=by
  by_contra! L
  have E:away 3 m f A=∑B∈univ.erase A,groupSize 3 m f B:=by
    have H (x) (X:x∈(range (3^m)).filter fun x=>f x≠A):f x∈univ.erase A:=
      mem_erase.mpr ⟨(mem_filter.mp X).2,mem_univ _⟩
    unfold away
    rw [card_eq_sum_card_fiberwise H]
    apply sum_congr rfl
    intro B V
    unfold groupSize
    congr 1
    ext x
    simp only [mem_filter]
    refine ⟨fun U=>⟨U.1.1,U.2⟩,fun U=>⟨⟨U.1,?_⟩,U.2⟩⟩
    exact fun Z=>(mem_erase.mp V).1 (U.2.symm.trans Z)
  apply (R A).not_ge
  rw [E]
  have K:=sum_le_sum (s:=univ.erase A) (fun B W=>L B (Ne.symm (mem_erase.mp W).1))
  rwa [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at K

theorem Node.transmit (S:Node a (t+1) D c (n+1) z f)
    (R:Rich (a+t+3) (96*q+2*high (a+t+3) (t+1) D z) f) (i:F):
    Rich (a+t+2) q (f ∘ put i):=by
  intro B
  by_contra! Y
  obtain ⟨A,N,U⟩:=(R.less (show 2*(48*q+high (a+t+3) (t+1) D z)≤_ by omega)).other B
  exact U.not_ge (spread S.proof S.tint (S.free A) S.depth Y N)

theorem Rich.out (R:∀l:F,Rich (m+1) q (f ∘ put l)) (i A:F):Beyond 3 (m+1) f i A:=by
  obtain ⟨x,X⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) (R (i+1) A))
  obtain ⟨W,V⟩:=mem_filter.mp X
  exact ⟨i+1,by simp,x,mem_range.mp W,V⟩

theorem Node.down (S:Node a (t+1) D c (n+1) z f) (R:∀l:F,Rich (a+t+2) q (f ∘ put l)) (i:F):
    Node a t D c n (child z i) (f ∘ put i):=
  ⟨S.proof.down i,S.tint.down S.proof.good.lip i,by have :=S.depth;omega,
    fun A=>(S.free A).step S.proof.good S.tint (Rich.out R i A),
    by have :=S.lim;omega,by have :=S.exact_height;omega⟩
end Torus.Pencil.Arbor.Depth.Trine
