import TorusFiveArborRectBranch
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

variable {R:Root p (p*m)} {F:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

noncomputable def raise (R:Root p (p*m)) (D:Play m→Play n→ℤ) (i l:ℕ)
    (Y:Play (p*m)) (v:Play n):ℤ:=
  if digit p (Y.val i)=l then D (shrink R i Y) v else 0

theorem Made.up (H:Made m n D) (R:Root p (p*m)) (i:ℕ) (L:l<p):Made (p*m) n (raise R D i l):=by
  induction H with
  | zero=>unfold raise;simp;exact .zero
  | unit A B=>
    have E:raise R (atom m n A B) i l=atom (p*m) n (l+p*A.1,i+p*A.2) B:=by
      funext u v
      simp only [raise,atom,push_hit R _ _ _ L,ite_mul,zero_mul]
    rw [E]
    exact .unit _ _
  | @add D E _ _ h g=>
    have B:raise R (fun u v=>D u v+E u v) i l=
        fun u v=>raise R D i l u v + raise R E i l u v:=by
      funext u v;unfold raise;split <;>simp
    rw [B]
    exact h.add g

theorem combine (R:Root p (p*m)) (F:Play (p*m)→Play n→ℤ) (X:Play (p*m))
    (j i:ℕ) (Y:Play (p*m)) (v:Play n):
    (∑l∈range p,raise R (Rect.branch R F X j i l) i l Y v)=piece R F X j i Y v:=by
  simp only [raise,sum_ite_eq,mem_range,ite_eq_left (digit_lt R.pos _),branch,piece,reset]

theorem Anchor.restore (K:Anchor R F X j) (H:Span (p*m) n F)
    (L:∀i<p,∀l<p,Made m n (Rect.branch R F X j i l)):Made (p*m) n F:=by
  have B:Made (p*m) n (fun u v=>∑i∈range p,∑l∈range p,raise R (Rect.branch R F X j i l) i l u v):=by
    apply Made.sum (F:=fun i u v=>∑l∈range p,raise R (Rect.branch R F X j i l) i l u v)
    intro i I
    exact Made.sum (F:=fun l=>raise R (Rect.branch R F X j i l) i l)
      (fun l W=>(L i (mem_range.mp I) l (mem_range.mp W)).up R i (mem_range.mp W))
  simp only [combine,K.sum H] at B
  exact B

theorem Anchor.solve (hm:0<m) (H:Span (p*m) n F) (P:Positive F) (K:Anchor R F X j)
    (ih:∀D:Play m→Play n→ℤ,Span m n D → Positive D → mass D≤mass F → Made m n D):
    Made (p*m) n F:=by
  apply K.restore H
  intro i I l L
  exact ih _ (H.branch R hm X i j L) (K.branch P i l) (K.cost P H I L)

end Rect

end Torus.Projection.Energy.Fill
