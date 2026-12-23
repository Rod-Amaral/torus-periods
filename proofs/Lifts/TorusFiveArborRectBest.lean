import TorusFiveArborRectToken
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

def Best (D:Play m→Play n→ℤ) (u:Play m):Prop:=∀x,row D u≤row D x

theorem best (P:Positive D):∃u,Best D u:=by
  let R (k:ℕ):Prop:=∃u,row D u=(k:ℤ)
  have H:R (row D (fixed m 0)).toNat:=⟨fixed m 0,(Int.toNat_of_nonneg (P.row _)).symm⟩
  have K:∃k,R k:=⟨_,H⟩
  obtain ⟨u,T⟩:=Nat.find_spec K
  refine ⟨u,fun x=>?_⟩
  have E:=Nat.find_min' K (m:=(row D x).toNat) ⟨x,(Int.toNat_of_nonneg (P.row _)).symm⟩
  have:=P.row x
  omega

theorem Best.cap (H:Span m n D) (hm:0<m) (K:Best D u) (x:Play m):
    row D x+(m-1:ℤ)*row D u≤mass D:=by
  have B:=single_le_sum (f:=fun i:ℕ=>row D (drift x i)-row D u)
    (fun _ _=>sub_nonneg.mpr (K _)) (mem_range.mpr hm)
  have X:drift x 0=x:=by apply Subtype.ext;funext;simp [drift]
  rw [Nat.cast_zero,X,sum_sub_distrib,H.average hm,sum_const,card_range,nsmul_eq_mul] at B
  rw [sub_mul,one_mul]
  omega

theorem Best.small (H:Span m n D) (hm:0<m) (K:Best D u)
    (L:mass D<2*(m:ℤ)):row D u≤1:=by
  have T:=K.cap H hm u
  by_contra! R
  rw [sub_mul,one_mul] at T
  nlinarith

theorem Best.reserve (H:Span m n D) (hm:0<m) (K:Best D u) (I:row D u=1)
    (x:Play m) (T:mass D+2<(m:ℤ)+q):
    row D x+1<q:=by
  have Y:=K.cap H hm x
  rw [I,mul_one] at Y
  omega

theorem Best.compare (H:Span m n D) (P:Positive D) (hm:0<m) (hn:0<n)
    (K:Best D u) (G:Room n (q-1)) (R:0<q) (L:mass D<2*(m:ℤ))
    (T:mass D+2<(m:ℤ)+q) (Y:∀x,Made 1 n (Slice D x)) {x g₀:Play m}
    (J:∀v,D w v+D x v=D u v+D g₀ v):
    (∀v,D u v≤D w v) ∨ ∀v,D u v≤D x v:=by
  have U:=K.small H hm L
  have:=P.row u
  rcases eq_or_lt_of_le U with I|I
  · have F:=K.reserve H hm I g₀ T
    have B:row D w+row D x=row D u+row D g₀:=by
      unfold row
      rw [←sum_add_distrib,←sum_add_distrib]
      exact sum_congr rfl fun _ _=>J _
    obtain ⟨A,W⟩:=one_token hn (Y _) I
    simp_rw [W]
    exact cross_token hn G (by omega:row D w+row D x≤((q-1:ℕ):ℤ)) (Y w) (Y x)
      (fun v=>by rw [J,←W];exact le_add_of_nonneg_right (P _ _))
  exact Or.inl (fun v=>by rw [missed hn (Y u) (by omega)];exact P _ _)

end Rect

end Torus.Projection.Energy.Fill
