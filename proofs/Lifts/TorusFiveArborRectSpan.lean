import TorusFiveArborRectDigit
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

theorem fixed_sum (hm:0<m) (A:Point):∑i∈range m,hit (fixed m i) A=1:=by
  have K (x:ℤ):drift (fixed m 0) x=fixed m x:=by apply Subtype.ext;funext;simp [drift,fixed]
  simpa only [K] using one_sum hm A (fixed m 0)

noncomputable def atom (m n:ℕ) (A B:Point) (u:Play m) (v:Play n):ℤ:=hit u A*hit v B

inductive Span (m n:ℕ):(Play m→Play n→ℤ)→Prop where
  | zero:Span m n (fun _ _=>0)
  | unit (A B:Point):Span m n (atom m n A B)
  | add {D E:Play m→Play n→ℤ}:Span m n D → Span m n E → Span m n (fun u v=>D u v+E u v)
  | sub {D E:Play m→Play n→ℤ}:Span m n D → Span m n E → Span m n (fun u v=>D u v-E u v)

inductive Made (m n:ℕ):(Play m→Play n→ℤ)→Prop where
  | zero:Made m n (fun _ _=>0)
  | unit (A B:Point):Made m n (atom m n A B)
  | add {D E:Play m→Play n→ℤ}:Made m n D → Made m n E → Made m n (fun u v=>D u v+E u v)

theorem Made.span (H:Made m n D):Span m n D:=by
  induction H with
  | zero=>exact .zero
  | unit A B=>exact .unit A B
  | add _ _ h g=>exact .add h g

theorem Made.sum {F:ι→Play m→Play n→ℤ} (T:∀i∈V,Made m n (F i)):
    Made m n (fun u v=>∑i∈V,F i u v):=by
  induction V using Finset.induction_on with
  | empty=>simp;exact .zero
  | @insert x U X ih=>
    simp only [sum_insert X]
    exact .add (T x (mem_insert_self _ _)) (ih (fun _ J=>T _ (mem_insert_of_mem J)))

theorem Made.swap (H:Made m n D):Made n m (fun u v=>D v u):=by
  induction H with
  | zero=>exact .zero
  | unit A B=>simp only [atom,mul_comm];exact .unit B A
  | add _ _ h g=>exact .add h g

theorem Span.swap (H:Span m n D):Span n m (fun u v=>D v u):=by
  induction H with
  | zero=>exact .zero
  | unit A B=>exact (Made.unit A B).swap.span
  | add _ _ h g=>exact .add h g
  | sub _ _ h g=>exact .sub h g

theorem hit_sum (hm:0<m) (u:Play m):∑x∈range m,hit u (x,0)=1:=by
  have K (x:ℕ):hit u (x,0)=hit (fixed m x) (u.val 0,0):=by
    simp only [hit,fixed]
    exact if_congr ⟨Int.ModEq.symm,Int.ModEq.symm⟩ rfl rfl
  simp_rw [K]
  exact fixed_sum hm _

theorem all_left (hm:0<m) (B:Point):Made m n (fun _ v=>hit v B):=by
  have K:=Made.sum (m:=m) (n:=n) (V:=range m) (F:=fun x=>atom m n (x,0) B)
    (fun x _=>.unit _ _)
  simpa only [atom,←sum_mul,hit_sum hm,one_mul] using K

theorem all_one (hm:0<m) (hn:0<n):Made m n (fun _ _=>1):=by
  have K:=Made.sum (m:=m) (n:=n) (V:=range n) (F:=fun x _ v=>hit v (x,0))
    (fun x _=>all_left hm _)
  simpa only [hit_sum hn] using K

theorem Made.constant (hm:0<m) (hn:0<n) (k:ℕ):Made m n (fun _ _=>k):=by
  induction k with
  | zero=>simp;exact .zero
  | succ k ih=>simpa only [Nat.cast_succ] using ih.add (all_one hm hn)

end Rect

end Torus.Projection.Energy.Fill
