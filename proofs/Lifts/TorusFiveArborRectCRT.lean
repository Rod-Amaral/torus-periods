import TorusFiveArborRectExtend
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

abbrev Match (m n:ℕ):=Play m→Play n→Play (m*n)
variable {C:Match m n} {F:Play 1→Play (m*n)→ℤ}

def Covers (C:Match m n):Prop:=∀u v P,hit (C u v) P=hit u P*hit v P

theorem covers (co:m.Coprime n):∃C:Match m n,Covers C:=by
  choose C E using compose co
  exact ⟨C,E⟩

noncomputable def split (C:Match m n) (F:Play 1→Play (m*n)→ℤ) (u:Play m) (v:Play n):ℤ:=
  F (fixed 1 0) (C u v)

theorem Span.divide (H:Span 1 (m*n) F) (R:Covers C):Span m n (Rect.split C F):=by
  induction H with
  | zero=>exact .zero
  | unit A B=>
    unfold Rect.split
    simp only [atom,single_one,one_mul,R _ _ B]
    exact .unit B B
  | add _ _ h g=>exact .add h g
  | sub _ _ h g=>exact .sub h g

theorem Span.weight (H:Span 1 (m*n) F) (hm:0<m) (hn:0<n) (R:Covers C):
    mass (Rect.split C F)=mass F:=by
  induction H with
  | zero=>simp [mass,row,Rect.split]
  | unit A B=>
    have T:Rect.split C (atom 1 (m*n) A B)=atom m n B B:=by
      funext u v
      simp only [Rect.split,atom,single_one,one_mul,R _ _ B]
    rw [T,mass_unit hm hn,mass_unit (by decide) (Nat.mul_pos hm hn)]
  | @add D E _ _ h g=>
    rw [show Rect.split C (fun u v=>D u v+E u v)=
      (fun u v=>Rect.split C D u v+Rect.split C E u v) from rfl,mass_add,mass_add,h,g]
  | @sub D E _ _ h g=>
    rw [show Rect.split C (fun u v=>D u v-E u v)=
      (fun u v=>Rect.split C D u v-Rect.split C E u v) from rfl,mass_sub,mass_sub,h,g]

def partL (w:Play (m*n)):Play m:=⟨w.val,w.property.restrict (dvd_mul_right _ _)⟩
def partR (w:Play (m*n)):Play n:=⟨w.val,w.property.restrict (dvd_mul_left _ _)⟩

theorem hit_crt (co:m.Coprime n) (v:Play (m*n)) (P:Point):
    hit v P=hit (partL v) P*hit (partR v) P:=by
  simp only [hit,partL,partR,Nat.cast_mul,←Int.modEq_and_modEq_iff_modEq_mul
    (by simpa using co : (m:ℤ).natAbs.Coprime (n:ℤ).natAbs)]
  by_cases X:P.1≡v.val P.2 [ZMOD m] <;> by_cases Y:P.1≡v.val P.2 [ZMOD n] <;> simp [X,Y]

theorem Span.back (H:Span 1 (m*n) F) (co:m.Coprime n) (R:Covers C):
    F=(fun _ w=>Rect.split C F (partL w) (partR w)):=by
  funext u w
  induction H with
  | zero=>rfl
  | unit A B=>
    simp only [Rect.split,atom,single_one,one_mul,R _ _ B,hit_crt co w]
  | add _ _ h g=>unfold Rect.split at *;dsimp;rw [h,g]
  | sub _ _ h g=>unfold Rect.split at *;dsimp;rw [h,g]

end Rect

end Torus.Projection.Energy.Fill
