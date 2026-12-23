import TorusFiveArborDoubleTable
namespace Torus.Projection.Box.Cycle.Pattern
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {M:Site→ℕ}

abbrev Columns (M:Site→ℕ):=(d:Site)→Fin (M d)
abbrev Item (M:Site→ℕ):=Bool × Columns M

def size (M:Site→ℕ):ℕ:=M 0*M 1*M 2
def height (h:ℕ):ℕ:=3+(4+h)

theorem count (M:Site→ℕ):Fintype.card (Columns M)=size M:=by
  simp [Columns,Fintype.card_pi,Fin.prod_univ_succ,size,mul_assoc]

theorem number (M:Site→ℕ):Fintype.card (Item M)=2*size M:=by
  unfold Item
  rw [Fintype.card_prod,Fintype.card_bool,count]

def zone (x:Fin r):Bool:=decide (x.val≠0)
def kind (x:Item M):Kind:=key x.1 (zone (x.2 0)) (zone (x.2 1)) (zone (x.2 2))

theorem main_bit (x:Item M):(entry (kind x)).testBit 3=x.1:=(read_key _ _ _ _).1

theorem zone_bit (x:Item M) (d:Site):lane (kind x) d=zone (x.2 d):=by
  have E:=read_key x.1 (zone (x.2 0)) (zone (x.2 1)) (zone (x.2 2))
  fin_cases d
  · exact E.2.1
  · exact E.2.2.1
  exact E.2.2.2

noncomputable def index (x:Item M):ℕ:=(Fintype.equivFin (Columns M) x.2).val
noncomputable def tail (x:Item M):Word:=(index x).testBit

noncomputable def code (x:Item M) (d:Site):Word:=
  put 3 (tag (kind x) d) (put 4 (kind x).val.testBit (tail x))

noncomputable def localPt (h:ℕ) (x:Item M) (d:Site):Point:=
  ((x.2 d).val,write (M d) (code x d) (height h))

variable {x y z:Item M}

theorem distinct (N:x≠y) (K:kind x=kind y):x.2≠y.2:=by
  intro T
  apply N
  exact Prod.ext (by rw [←main_bit x,←main_bit y,K]) T

theorem different (L:size M≤2^h) (N:x.2≠y.2):∃i<h,tail x i≠tail y i:=by
  have R (z:Item M):index z<2^h:=
    (Fintype.equivFin (Columns M) z.2).isLt.trans_le ((count M).le.trans L)
  exact bits (R x) (R y) (fun E=>N ((Fintype.equivFin _).injective (Fin.ext E)))

theorem copy (h:ℕ) (K:kind x=kind y) (N:kind x≠kind z) (d:Site):
    Fork (height h) (code x d) (code y d) (code z d):=by
  unfold code height
  rw [←K]
  by_cases P:row (kind x) d=row (kind z) d
  · have U:tag (kind x) d=tag (kind z) d:=by rw [tag,tag,P]
    rw [←U]
    apply Fork.after
    apply Fork.extend
    apply pair
    exact bits (kind x).isLt (kind z).isLt (fun E=>N (Fin.ext E))
  apply Fork.extend
  apply pair
  exact bits (row_small _ _) (row_small _ _) P

#print axioms copy

end Torus.Projection.Box.Cycle.Pattern
