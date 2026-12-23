import TorusFiveArborTrineMissing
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

theorem Node.full_bill (S:Node a t D c n z f)
    (P:Aligned (a+t+2) D z f) (G:Dense (a+t+2) f B)
    (E:Witness (a+t+2) t D z f B ∨ 0<j)
    (R:Rich (a+t+2) (100^j*(2*q)) f) (V:cost c*high (a+t+2) t D z≤q):
    Bill a t D (a+c) j z f B:=by
  induction j generalizing t n z f with
  | zero=>exact initial_bill S.proof.good.lip (E.resolve_right (by omega))
  | succ j ih=>
    have F₁:high (a+t+2) t D z≤2*q:=(big_cost c _).trans (Nat.mul_le_mul_left 2 V)
    obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (S.start (rich_now R F₁)).ne'
    have h:=S.proof.good.high_odd (by decide)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    have W:=S.child_rich R F₁
    have H (i:F):cost c*high (a+t+2) t D (child z i)≤q:=
      (Nat.mul_le_mul_left _ (high_le S.proof.good.lip i)).trans V
    have W₁ (i:F):Rich (a+t+2) (2*q) (f ∘ put i):=
      (W i).less (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    have T:=S.all_witness P W₁ H
    obtain ⟨i,I⟩:=G.next
    have L:i+1≠i:=by simp
    have Q:Aligned (a+t+2) D (child z i) (f ∘ put i):=fun C=>S.carry (P C) L (T _ C)
    have Y:=ih (S.down W i) Q I (.inl (T i B)) (W i) (H i)
    exact Y.ascend S.proof.good.lip (P B) I

theorem some_dense (m:ℕ) (f:ℕ→F):∃B:F,Dense m f B:=by
  by_contra! R
  unfold Dense at R
  push Not at R
  have K:=sum_lt_sum_of_nonempty (s:=univ) (f:=fun B:F=>6*groupSize 3 m f B)
    (g:=fun _:F=>3^m) univ_nonempty (fun B _=>R B)
  have H:3^m=∑B:F,groupSize 3 m f B:=by
    exact (card_range _).symm.trans (card_eq_sum_card_fiberwise (f:=f) (fun _ _=>mem_univ _))
  rw [←mul_sum,←H,sum_const,card_univ,ZMod.card,smul_eq_mul] at K
  omega

theorem Node.core (S:Node a t D c n z f) (P:Aligned (a+t+2) D z f):
    ∃A:F,away 3 (a+t+2) f A≤cost c*(2*(cost c*high (a+t+2) t D z)):=by
  by_contra! R
  obtain ⟨B,G⟩:=some_dense (a+t+2) f
  have K:=S.limit (S.full_bill (j:=6*c+13) P G (.inr (by omega)) R le_rfl)
  omega
end Torus.Pencil.Arbor.Depth.Trine
