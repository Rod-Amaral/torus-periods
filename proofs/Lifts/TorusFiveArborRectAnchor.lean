import TorusFiveArborRectPatch
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

def Keeps (R:Root p m) (D:Play m→Play n→ℤ) (u:Play m) (i:ℕ):Prop:=
  ∀v y,D u y≤D (patch R u v i) y

structure Anchor (R:Root p m) (D:Play m→Play n→ℤ) (u:Play m) (j:ℕ):Prop where
  inside:j<p
  keep:∀i,i≠j → Keeps R D u i

theorem keeps_outside (R:Root p m) (D:Play m→Play n→ℤ) (u:Play m) (L:p≤ i):
    Keeps R D u i:=by
  intro v y
  have K:patch R u v i=u:=by
    apply Subtype.ext
    funext x
    have Q:digit p x≠i:=(lt_of_lt_of_le (digit_lt R.pos x) L).ne
    simp [patch,Q]
  rw [K]

theorem no_loss {D:Play m→Play 1→ℤ} (R:Root p m) (H:Span m 1 D) (K:Best D u):Anchor R D u 0:=by
  refine ⟨R.pos,fun i _ v y=>?_⟩
  have F (x:Play m):row D x=D x y:=by
    clear K
    induction H with
    | zero=>simp [row]
    | unit A B=>simp only [row_unit (by decide:0<1),atom,single_one,mul_one]
    | add _ _ h g=>simp only [row,sum_add_distrib] at *;omega
    | sub _ _ h g=>simp only [row,sum_sub_distrib] at *;omega
  exact by rw [←F,←F];exact K _

theorem has_anchor (R:Root p m) (H:Span m n D) (P:Positive D)
    (hm:0<m) (hn:0<n) (G:Room n (q-1)) (B:0<q) (L:mass D<2*(m:ℤ))
    (T:mass D+2<(m:ℤ)+q) (Y:∀x,Made 1 n (Slice D x)):
    ∃u j,Anchor R D u j:=by
  obtain ⟨u,K⟩:=best P
  by_cases Z:∀i,Keeps R D u i
  · exact ⟨u,0,R.pos,fun i _=>Z i⟩
  push Not at Z
  obtain ⟨i,I⟩:=Z
  refine ⟨u,i,lt_of_not_ge (fun M=>I (keeps_outside _ _ _ M)),?_⟩
  intro j J v
  by_contra W
  apply I
  intro w
  exact (K.compare H P hm hn G B L T Y (H.independent R u w v (Ne.symm J))).resolve_right W

noncomputable def piece (R:Root p m) (D:Play m→Play n→ℤ) (u:Play m) (j i:ℕ)
    (v:Play m) (y:Play n):ℤ:=D (patch R u v i) y-(if i=j then 0 else D u y)

theorem Anchor.ok {R:Root p m} (A:Anchor R D u j) (P:Positive D) (i:ℕ):
    Positive (piece R D u j i):=by
  intro v y
  unfold piece
  split
  · exact sub_nonneg.mpr (P _ _)
  next N=>exact sub_nonneg.mpr (A.keep i N _ _)

theorem Anchor.sum {R:Root p m} (A:Anchor R D u j) (H:Span m n D) (v:Play m) (y:Play n):
    (∑i∈range p,piece R D u j i v y)=D v y:=by
  have E (i:ℕ):piece R D u j i v y=(D (patch R u v i) y-D u y)+(if i=j then D u y else 0):=by
    unfold piece
    split <;>omega
  simp only [E,sum_add_distrib,H.split R u v y,sum_ite_eq',mem_range,ite_eq_left A.inside,
    sub_add_cancel]

end Rect

end Torus.Projection.Energy.Fill
