import TorusFiveArborRectMass
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

theorem Made.list (H:Made m n D) (hm:0<m) (hn:0<n):
    ∃(ι:Type) (V:Finset ι) (f g:ι→Point), mass D=V.card ∧
      ∀u v,D u v=∑i∈V,hit u (f i)*hit v (g i):=by
  induction H with
  | zero=>exact ⟨Unit,∅,fun _=>(0,0),fun _=>(0,0),by simp [mass,row]⟩
  | unit A B=>
    refine ⟨Unit,{()},fun _=>A,fun _=>B,?_⟩
    constructor
    · rw [mass_unit hm hn];simp
    intro u v
    rw [sum_singleton]
    rfl
  | add X Y h g=>
    obtain ⟨α,S,l,r,E,T⟩:=h
    obtain ⟨β,U,c,w,F,R⟩:=g
    refine ⟨α ⊕ β,S.disjSum U,Sum.elim l c,Sum.elim r w,?_,?_⟩
    · rw [mass_add,E,F,card_disjSum,Nat.cast_add]
    intro u v
    simp only [T,R,sum_disjSum,Sum.elim_inl,Sum.elim_inr]

theorem single_one (u:Play 1) (A:Point):hit u A=1:=by simp [hit,Int.modEq_iff_dvd]

def Slice (D:Play m→Play n→ℤ) (u:Play m) (_:Play 1) (v:Play n):ℤ:=D u v

theorem row_mass (D:Play m→Play n→ℤ) (u:Play m):mass (Slice D u)=row D u:=by
  simp [mass,row,Slice]

theorem row_supply (hn:0<n) (H:Made 1 n (Slice D u)):
    ∃(ι:Type) (V:Finset ι) (f:ι→Point), row D u=V.card ∧
      ∀v,D u v=∑i∈V,hit v (f i):=by
  obtain ⟨α,S,_,g,E,T⟩:=H.list (by decide) hn
  rw [row_mass] at E
  refine ⟨α,S,g,E,fun v=>?_⟩
  simpa only [Slice,single_one,one_mul] using T (fixed 1 0) v

theorem one_token (hn:0<n) (H:Made 1 n (Slice D u)) (K:row D u=1):
    ∃B:Point,∀v,D u v=hit v B:=by
  obtain ⟨α,S,f,E,T⟩:=row_supply hn H
  obtain ⟨i,rfl⟩:=card_eq_one.mp (by omega:S.card=1)
  exact ⟨f i,fun v=>by simpa using T v⟩

theorem missed (hn:0<n) (H:Made 1 n (Slice D u)) (K:row D u=0):
    ∀v,D u v=0:=by
  obtain ⟨α,S,f,E,T⟩:=row_supply hn H
  have B:S=∅:=card_eq_zero.mp (by omega)
  simpa only [B,sum_empty] using T

end Rect

end Torus.Projection.Energy.Fill
