import TorusFiveArborRectList
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

theorem hit_nonneg (u:Play m) (A:Point):0≤hit u A:=by unfold hit;split <;>omega

theorem same_hit (K:Same m A B) (u:Play m):hit u A=hit u B:=by
  have H:=u.property m (dvd_refl _) _ _ K.2
  exact if_congr ⟨fun X=>K.1.symm.trans (X.trans H),fun X=>K.1.trans (X.trans H.symm)⟩ rfl rfl

theorem containing
    (i:ι) (I:i∈V) (T:Same n A (f i)) (v:Play n):hit v A≤∑j∈V,hit v (f j):=by
  rw [same_hit T]
  exact single_le_sum (f:=fun j=>hit v (f j)) (fun _ _=>hit_nonneg _ _) I

theorem cross_token (hn:0<n) (G:Room n d) (L:row D u+row D w≤d)
    (X:Made 1 n (Slice D u)) (Y:Made 1 n (Slice D w))
    (K:∀v:Play n,hit v A≤D u v+D w v):
    (∀v,hit v A≤D u v) ∨ ∀v,hit v A≤D w v:=by
  obtain ⟨α,S,f,E,T⟩:=row_supply hn X
  obtain ⟨β,U,g,B,R⟩:=row_supply hn Y
  have N:(S.disjSum U).card≤d:=by rw [card_disjSum];omega
  obtain ⟨t,c,P,Z⟩:=isolate hn G N (Sum.elim f g) A
  let v:Play n:=⟨fun y=>t*y+c,fun _ _ _ _ H=>(H.mul_left _).add_right _⟩
  have H:hit v A=1:=ite_eq_left P
  have M:=K v
  rw [H,T,R] at M
  by_contra! W
  obtain ⟨⟨s,F⟩,⟨l,J⟩⟩:=W
  have O:∑i∈S,hit v (f i)=0:=by
    apply sum_eq_zero
    intro i I
    apply ite_eq_right
    intro V
    have Q:Same n A (f i):=Z (.inl i) (inl_mem_disjSum.mpr I) V
    rw [T] at F
    exact F.not_ge (containing i I Q s)
  have D:∑i∈U,hit v (g i)=0:=by
    apply sum_eq_zero
    intro i I
    apply ite_eq_right
    intro V
    have Q:Same n A (g i):=Z (.inr i) (inr_mem_disjSum.mpr I) V
    rw [R] at J
    exact J.not_ge (containing i I Q l)
  omega

end Rect

end Torus.Projection.Energy.Fill
