import TorusFiveArborRealDigits
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Genuine
variable {h e : ℕ} {u z l : ℤ}

variable {g:ι→Point}
def Slice (m:ℕ) (f:ι→Point) (V:Finset ι) :=∃t c,∀i∈V,Pass m t c (f i)

theorem slice_bound (hm:0<m) (hr:0<r) (co:m.Coprime r) (H:Cap (m*r) n f)
    (S:Slice m f V) (E:∀i∈V,(f i).1=(g i).1 ∧ (f i).2=l*(g i).2+z):
    Bound r 2 g V:=by
  have K:Cap (m*r) n (fun i:V=>g i):=by
    intro i j k ij ik jk L
    obtain ⟨s,t,u,v,A,B,C,D⟩:=L
    apply H _ _ _ (Subtype.val_injective.ne ij) (Subtype.val_injective.ne ik) (Subtype.val_injective.ne jk)
    refine ⟨s,t,u,l*v,?_,?_,?_,?_⟩
    · rwa [(E _ i.2).1,(E _ j.2).1]
    · rw [(E _ i.2).2,(E _ j.2).2,add_sub_add_right_eq_sub,←mul_sub,mul_left_comm s]
      exact B.mul_left _
    · rwa [(E _ i.2).1,(E _ k.2).1]
    rw [(E _ i.2).2,(E _ k.2).2,add_sub_add_right_eq_sub,←mul_sub,mul_left_comm t]
    exact D.mul_left _
  have B:Bound (m*r) 2 g V:=by
    intro t c
    apply le_trans _ (Near.fromCap (Nat.mul_pos hm hr) K t c)
    rw [pick]
    simp only [card_filter]
    rw [←sum_attach]
    rfl
  obtain ⟨t,c,S⟩:=S
  have U:pick m (fun y=>t*l*y+(t*z+c)) g V=V:=by
    apply filter_true_of_mem
    intro i I
    have X:=S i I
    rw [Pass,(E _ I).1,(E _ I).2,mul_add,←mul_assoc,add_assoc] at X
    exact X
  have R:=B.reduce co (t*l) (t*z+c)
  rwa [U] at R

theorem split (hp:p.Prime) (ha:2≤a) (hm:0<m) (co:m.Coprime (p^a))
    (H:Cap (m*p^a) n f) (S:Slice m f V) (J:2*p^a<V.card+p):
    Near.Split p a f V:=by
  have W:=Nat.pow_le_pow_right hp.pos ha
  have L:=hp.two_le
  have R:2*p≤p^a:=le_trans (Nat.mul_le_mul_right p L) (by rwa [sq] at W)
  obtain ⟨g,l,z,E,i,I,j,T,U⟩:=normalize hp H (V:=V) (by omega)
  have B:=slice_bound hm (Nat.pow_pos hp.pos) co H S E
  obtain ⟨w,W⟩:=Near.mixedSplit hp (by omega:a>0) B J (by omega) I T U
  refine ⟨w,?_⟩
  intro i I j T A D
  obtain ⟨X,Y⟩:=W i I j T A D
  rw [Near.Apart,(E _ I).1,(E _ T).1,(E _ I).2,(E _ T).2,add_sub_add_right_eq_sub,←mul_sub]
  exact ⟨X,fun d G M=>dvd_mul_of_dvd_right (Y d G M) _⟩

end Genuine

end Torus.Projection.Energy.Fill
