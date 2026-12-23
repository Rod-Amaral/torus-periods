import TorusFiveArborDoubleAnchor
namespace Torus.Projection.Box.Cycle.Pattern.Anchor
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r s h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

abbrev dims (r s:ℕ):Site→ℕ:=![3,r,s]

def cat (x:Item (dims r s)):Cell:=slot x.1 (x.2 0) (zone (x.2 1)) (zone (x.2 2))

theorem main (x:Item (dims r s)):side (cat x)=x.1:=(read _ _ _ _).1
theorem tern (x:Item (dims r s)):col (cat x)=x.2 0:=(read _ _ _ _).2.1

theorem bit (x:Item (dims r s)) (d:Site) (N:d≠0):pos (cat x) d=zone (x.2 d):=by
  have E:=read x.1 (x.2 0) (zone (x.2 1)) (zone (x.2 2))
  fin_cases d
  · exact False.elim (N rfl)
  · exact E.2.2.1
  exact E.2.2.2

def length (h:ℕ):ℕ:=4+(5+h)

noncomputable def string (x:Item (dims r s)) (d:Site):Word:=
  put 4 (label (cat x) d) (put 5 (cat x).val.testBit (tail x))

noncomputable def pt (h:ℕ) (x:Item (dims r s)) (d:Site):Point:=
  if d=0 then fixed (cat x) else
  ((x.2 d).val,write (dims r s d) (string x d) (length h))

variable {x y z:Item (dims r s)}

theorem apart (N:x≠y) (K:cat x=cat y):∃d:Site,d≠0 ∧ x.2 d≠y.2 d:=by
  by_contra! T
  apply N
  refine Prod.ext (by rw [←main x,←main y,K]) (funext fun d=>?_)
  by_cases Z:d=0
  · subst d
    exact (tern x).symm.trans ((congrArg col K).trans (tern y))
  exact T _ Z

theorem common (h:ℕ) (K:cat x=cat y) (N:cat x≠cat z) (d:Site):
    Fork (length h) (string x d) (string y d) (string z d):=by
  unfold string length
  rw [←K]
  by_cases P:digit (cat x) d=digit (cat z) d
  · have U:label (cat x) d=label (cat z) d:=by rw [label,label,P]
    rw [←U]
    apply Fork.after
    apply Fork.extend
    apply pair
    exact bits (by have:=(cat x).isLt;omega) (by have:=(cat z).isLt;omega) (fun E=>N (Fin.ext E))
  apply Fork.extend
  apply pair
  exact bits (small _ _) (small _ _) P

#print axioms common

end Torus.Projection.Box.Cycle.Pattern.Anchor
