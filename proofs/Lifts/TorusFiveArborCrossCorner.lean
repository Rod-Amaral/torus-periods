import TorusFiveArborCrossBudget
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

def Half (m n k:ℕ) (f:ι→Point) (V:Finset ι):Prop:=
  ∀u:ℤ→ℤ,Local m u → Bound n k f (pick m u f V)

theorem Twins.rest (hm:0<m) (A:Half m n k f V) (E:Half n m k f V) (T:Twins m u v):
    Bound n ((m-1)*k) f (V \ pick m u f V):=by
  intro t c
  let w:=fun y=>t*y+c
  have K:Local n w:=fun _ _ _ _ Q=>(Q.mul_left t).add_right _
  have B:=T.remove hm (E _ K)
  rw [pick_comm u w,pick_comm v w] at B
  have Y:(pick n w f (pick m v f V)).card≤k:=A v T.right t c
  have D:pick n w f (V \ pick m u f V)=pick n w f V \ pick n w f (pick m u f V):=by
    ext x; simp only [pick,mem_filter,mem_sdiff];tauto
  rw [D,Nat.sub_mul,one_mul]
  have:=Nat.mul_le_mul_right k hm
  omega

theorem corner (hm:0<m) (hn:0<n) (A:Half m n k f V) (E:Half n m k f V)
    (T:Twins m u v) (P:Twins n w g)
    (Z:(pick n g f (pick m v f V)).card≤(pick n w f (pick m u f V)).card):
    V.card+m*k+n*k≤(pick m u f V).card+(pick n w f V).card+m*n*k:=by
  have B:=P.budget hn (T.rest hm A E)
  have D (y:ℤ→ℤ):pick n y f (V \ pick m u f V)=
      pick n y f V \ pick m u f (pick n y f V):=by
    rw [pick_comm u y]
    ext x;simp only [pick,mem_filter,mem_sdiff];tauto
  rw [D,D] at B
  have X:=T.remove hm (E _ P.right)
  rw [pick_comm v g] at X
  have W:pick m u f V⊆V:=filter_subset _ _
  have L:pick m u f (pick n w f V)⊆pick n w f V:=filter_subset _ _
  rw [card_sdiff_of_subset W,card_sdiff_of_subset L] at B
  rw [pick_comm w u] at Z
  have:=card_le_card W
  have:=card_le_card L
  have R:(m-1)*k+k=m*k:=by rw [←Nat.succ_mul,show (m-1).succ=m by omega]
  have R':n*((m-1)*k)+n*k=m*n*k:=by rw [←mul_add,R,mul_comm m n,mul_assoc]
  omega

end Crossing

end Torus.Projection.Energy.Fill
