import TorusFiveArborCrossTwins
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Crossing
variable {u v w g h:ℤ→ℤ} {α β γ:ℤ} {i j l:ι} {S T:Finset ι} {q e:ℕ}

theorem two_cost (hm:0<m) (H:Bound m k f V) (t:ℤ) (N:¬α≡β [ZMOD m]):
    V.card+2*k≤(pick m (fun y=>t*y+α) f V).card+(pick m (fun y=>t*y+β) f V).card+m*k:=by
  let _:NeZero m:=⟨hm.ne'⟩
  let G:=fun c:ZMod m=>(pick m (fun y=>t*y+c.val) f V).card
  have E (e:ℤ):G (e:ZMod m)=(pick m (fun y=>t*y+e) f V).card:=by
    simp only [G,pick,card_filter,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_natCast,
      ZMod.natCast_zmod_val]
  have B:∑c:ZMod m,(k-G c)+V.card=m*k:=by
    rw [show V.card=∑c:ZMod m,G c from (translate_sum _ _ (fun y=>t*y)).symm,
      ←sum_add_distrib]
    simp only [show ∀c:ZMod m,k-G c+G c=k from fun c=>Nat.sub_add_cancel (H _ _),sum_const,
      card_univ,ZMod.card,smul_eq_mul]
  have A:∑c∈({(α:ZMod m),(β:ZMod m)}:Finset (ZMod m)),(k-G c)≤∑c:ZMod m,(k-G c):=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair (mt (ZMod.intCast_eq_intCast_iff α β m).mp N),E,E] at A
  omega

theorem Twins.budget (hm:0<m) (T:Twins m u v) (H:Bound m k f V):
    V.card+2*k≤(pick m u f V).card+(pick m v f V).card+m*k:=by
  obtain ⟨t,a,b,N,A⟩:=T.swaps
  have B: (pick m u f V).card+(pick m v f V).card=
      (pick m (fun y=>t*y+a) f V).card+(pick m (fun y=>t*y+b) f V).card:=by
    simp only [pick,card_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases A (f i).2 with ⟨L,R⟩|⟨L,R⟩
    · rw [L,R]
    rw [L,R,add_comm]
  rw [B]
  exact two_cost hm H t N

theorem Twins.remove (hm:0<m) (T:Twins m u v) (H:Bound m k f V):
    (V \ pick m u f V).card+2*k≤(pick m v f V).card+m*k:=by
  have A:=T.budget hm H
  have B:pick m u f V⊆V:=filter_subset _ _
  rw [card_sdiff_of_subset B]
  have:=card_le_card B
  omega

end Crossing

end Torus.Projection.Energy.Fill
