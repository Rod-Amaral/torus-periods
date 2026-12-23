import TorusFiveArborDuetPick
namespace Torus.Pencil.Arbor.Depth.Duet
open Finset Torus.Tree Torus.Square
open scoped Classical
variable {a n m t d k b D x y q c j u v:ℕ} {z : ℕ → ℤ}
local notation "F" => ZMod 3
variable {i l r A B:ZMod 3} {f g:ℕ→ZMod 3}
open Torus.Chain.Divide Torus.Chain.Canopy.Energy
open Torus.Chain.Canopy.Jump Torus.Compression.Pivot.Majority.Rays.Fan
open Torus.Pencil.Trio.Reach.Fifth

theorem present (M:high m t D z<groupSize 3 m f A):Present 3 m f A:=by
  obtain ⟨x,X⟩:=card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) M)
  obtain ⟨R,C⟩:=mem_filter.mp X
  exact ⟨x,mem_range.mp R,C⟩

theorem Scene.witness (S:Scene a t D n z f A B)
    (M:high (a+t+2) t D z<groupSize 3 (a+t+2) f A)
    (N:high (a+t+2) t D z<groupSize 3 (a+t+2) f B):
    Witness (a+t+2) t D z f B:=by
  by_contra C
  exact M.not_ge (S.few (present N) C)

theorem Scene.pair_load (S:Scene a t D n z f A B)
    (Q:n≤heightIndex 3 (a+1)+D+(t+1))
    (P:PartialPrefix 3 (a+t+2) D z f A) (R:PartialPrefix 3 (a+t+2) D z f B)
    (J:j≤t) (U:7*high (a+t+2) t D z≤q)
    (M:3^j*q<groupSize 3 (a+t+2) f A) (N:3^j*q<groupSize 3 (a+t+2) f B)
    (small:6*(3^j*q)<3^(a+t+2)) (b:ℕ):
    ∃x<3^(a+t+2), ∃y<3^(a+t+2), f x=A ∧ f y=B ∧
      (4*(a+1)+2*j)*3^(a+t+1)≤late (a+t+2) b D z x+late (a+t+2) b D z y:=by
  induction j generalizing t n z f with
  | zero=>
    rw [pow_zero,one_mul] at M N
    obtain ⟨x,X,C,V⟩:=witness_load S.proof.good.lip (S.swap.witness (by omega) (by omega)) b
    obtain ⟨y,Y,E,W⟩:=witness_load S.proof.good.lip (S.witness (by omega) (by omega)) b
    refine ⟨x,X,y,Y,C,E,?_⟩
    rw [show 4*(a+1)+2*0=2*(a+1)+2*(a+1) by omega,add_mul]
    exact Nat.add_le_add V W
  | succ j ih=>
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    have h:=S.proof.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    rw [pow_succ' 3 j,mul_assoc] at M N small
    rw [←add_assoc a t 1,show a+t+1+2=a+t+3 by omega,pow_succ' 3 (a+t+2)] at small
    have L:6*(3^j*q)<3^(a+t+2):=by omega
    obtain ⟨i,I,K⟩:=S.pick L M N
    have Z:q≤3^j*q:=Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    have W:Both (a+t+2) f A B:=⟨S.every (by omega),S.swap.every (by omega)⟩
    have U₁:7*high (a+t+1+2) (t+1) D z<groupSize 3 (a+t+1+2) f B:=
      lt_of_le_of_lt U (lt_of_le_of_lt (Z.trans (Nat.le_mul_of_pos_left _ (by decide:0<3))) N)
    have U₂:7*high (a+t+1+2) (t+1) D z<groupSize 3 (a+t+1+2) f A:=
      lt_of_le_of_lt U (lt_of_le_of_lt (Z.trans (Nat.le_mul_of_pos_left _ (by decide:0<3))) M)
    have P':=S.swap.continue_prefix Q ⟨W.2,W.1⟩ U₁ P i
    have R':=S.continue_prefix Q W U₂ R i
    have U':7*high (a+t+2) t D (child z i)≤q:=
      (Nat.mul_le_mul_left 7 (high_le S.proof.good.lip i)).trans U
    obtain ⟨x,X,y,Y,C,E,T⟩:=ih (S.down W i) (by omega) P' R' (by omega) U' I K L
    refine ⟨put i x,put_lt i X,put i y,put_lt i Y,C,E,?_⟩
    apply le_trans _ (cover S.proof.good.lip P R S.colors X Y C E b)
    apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 3 T) (2*3^(a+t+2)))
    rw [←add_assoc a t 1,pow_succ' 3 (a+t+1)]
    ring_nf
    exact le_rfl
end Torus.Pencil.Arbor.Depth.Duet
