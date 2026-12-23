import TorusFiveArborRectSpan
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

def Positive (D:Play m→Play n→ℤ):Prop:=∀u v,0≤D u v

noncomputable def row (D:Play m→Play n→ℤ) (u:Play m):ℤ:=
  ∑y∈range n,D u (fixed n y)

noncomputable def mass (D:Play m→Play n→ℤ):ℤ:=∑x∈range m,row D (fixed m x)

theorem mass_swap (D:Play m→Play n→ℤ):mass (fun v u=>D u v)=mass D:=by
  unfold mass row
  exact sum_comm

theorem mass_add (D E:Play m→Play n→ℤ):
    mass (fun u v=>D u v+E u v)=mass D+mass E:=by simp [mass,row,sum_add_distrib]

theorem mass_sub (D E:Play m→Play n→ℤ):
    mass (fun u v=>D u v-E u v)=mass D-mass E:=by simp [mass,row,sum_sub_distrib]

theorem row_unit (hn:0<n) (u:Play m) (A B:Point):row (atom m n A B) u=hit u A:=by
  simp only [row,atom,←mul_sum,fixed_sum hn,mul_one]

theorem mass_unit (hm:0<m) (hn:0<n) (A B:Point):mass (atom m n A B)=1:=by
  simp only [mass,row_unit hn,fixed_sum hm]

theorem Span.drift_sum (H:Span m n D) (hm:0<m) (u:Play m) (v:Play n):
    ∑x∈range m,D (drift u x) v=∑x∈range m,D (fixed m x) v:=by
  induction H with
  | zero=>rfl
  | unit A B=>simp only [atom,←sum_mul,one_sum hm,fixed_sum hm]
  | add _ _ h g=>simp only [sum_add_distrib,h,g]
  | sub _ _ h g=>simp only [sum_sub_distrib,h,g]

theorem Span.average (H:Span m n D) (hm:0<m) (u:Play m):
    ∑x∈range m,row D (drift u x)=mass D:=by
  unfold mass row
  rw [sum_comm]
  simp_rw [H.drift_sum hm]
  exact sum_comm

theorem Positive.row (P:Positive D) (u:Play m):0≤row D u:=
  sum_nonneg fun _ _=>P _ _

theorem Positive.mass (P:Positive D):0≤mass D:=sum_nonneg (fun _ _=>P.row _)

theorem Span.top (H:Span m n D) (hm:0<m) (P:Positive D) (u:Play m):
    row D u≤mass D:=by
  have K:drift u 0=u:=by apply Subtype.ext;funext;simp [drift]
  have B:=single_le_sum (f:=fun i:ℕ=>row D (drift u i)) (fun _ _=>P.row _) (mem_range.mpr hm)
  rw [Nat.cast_zero,K,H.average hm] at B
  exact B

theorem Span.restrict (H:Span m n D) (hr:0<r) (u:Play m):Span r n (fun _ v=>D u v):=by
  induction H with
  | zero=>exact .zero
  | unit A B=>
    by_cases Q:A.1≡u.val A.2 [ZMOD m]
    · simp only [atom,hit,ite_eq_left Q,one_mul]
      exact (all_left hr B).span
    simp only [atom,hit,ite_eq_right Q,zero_mul]
    exact .zero
  | add _ _ h g=>exact .add h g
  | sub _ _ h g=>exact .sub h g

end Rect

end Torus.Projection.Energy.Fill
