import TorusFiveArborDoublePartial
namespace Torus.Projection.Box.Cycle.Pattern.Anchor
open Finset Torus.Shear Rigid Torus.Compression.Pivot.Rows.Sample
open scoped Classical
variable {r s h l t:ℕ} {u v w u₁ v₁ w₁:ℕ→Bool}
variable {ι:Type} {p q a b k m n:ℕ} {S T V W:Finset ι} {i j:ι} {f:ι→Point}

variable {x y z:Item (dims r s)}

def coords (_K:Factors (dims r s)) (i:Cell) (d:Site):ℕ:=
  if d=0 then (col i).val else (pos i d).toNat

def refPt (K:Factors (dims r s)) (i:Cell):Item (dims r s):=
  (side i,fun d=>⟨coords K i d,by
    unfold coords
    split
    · subst d
      exact (col i).isLt
    have H:=K.big d
    cases pos i d <;>simp <;>omega⟩)

theorem identity (K:Factors (dims r s)) (i:Cell):cat (refPt K i)=i:=by
  have E (d:Site) (N:d≠0):zone ((refPt K i).2 d)=pos i d:=by
    have Q:∀b:Bool,decide (b.toNat≠0)=b:=by decide
    simp only [refPt,coords,zone,ite_eq_right N]
    exact Q _
  unfold cat
  rw [E 1 (by decide),E 2 (by decide)]
  exact recover i

def base (i:Cell) (d:Site):Point:=
  if d=0 then fixed i else ((pos i d).toNat,(label i d 0).toNat)

theorem keep {f:Item (dims r s)→Point} (K:Factors (dims r s)) (T:Board h f) (i:Cell) (d:Site):
    Match (dims r s d) (dims r s d) (f (refPt K i)) (base i d):=by
  have U:=T (refPt K i) d
  have E:0<power h d:=by unfold power length;split <;>omega
  have V:=U.2.of_dvd (Int.ofNat_dvd.mpr (dvd_pow_self _ E.ne'))
  have P:=U.1
  by_cases Z:d=0
  · simp only [pt,ite_eq_left Z,identity] at P V
    rw [base,ite_eq_left Z]
    exact ⟨P,V⟩
  simp only [pt,ite_eq_right Z] at P V
  rw [base,ite_eq_right Z]
  refine ⟨?_,V.trans ?_⟩
  · simpa only [refPt,coords,ite_eq_right Z] using P
  have W:=first (dims r s d) (string (refPt K i) d) (by unfold length;omega:0<length h)
  simpa only [string,identity,put,ite_eq_left (show 0<4 by decide)] using W

theorem aligned {i j:Cell} (D:adjacent24 i j) (r s:ℕ) (d:Site):
    ∃g:Point,Select (dims r s d) g (base i d) ∧ Select (dims r s d) g (base j d):=by
  by_cases Z:d=0
  · subst d
    obtain ⟨t,c,U,V⟩:=D.1
    exact ⟨(t.val,c.val),U,V⟩
  rw [base,base,ite_eq_right Z,ite_eq_right Z]
  exact two_points _ _ _ _ _ ((D.2 d Z).imp_left (fun H=>by rw [H]))

#print axioms keep

end Torus.Projection.Box.Cycle.Pattern.Anchor
