import TorusFiveChordSecant
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)
open Torus.Stack Torus.Strips
variable {a b c d:ℕ} {I:Type} [Fintype I] {f:I→Point}
variable {i j:I} {T U:ZMod p→I}


structure Flow (a b p:ℕ) (f:I→Point) (i:I) (T:ZMod p→I) : Prop where
  col_eq : ∀r, col a (f (T r))=col a (f i)
  height : ∀r,(f (T r)).2 ≡ (f i).2 [ZMOD b]
  mark : ∀r,low p (f (T r))=low p (f i)
  at_r : ∀r,col p (f (T r))=r

theorem flow_exists (h:Uniform (a*c*p) (b*d*p^2) f)
    (co:(a*b).Coprime (c*d)) (cp:(c*d).Coprime (p*p^2))
    (ha:0<a) (hc:0<c) (s:Rigid a b p) (i:I) : ∃ T,Flow (a*c) b p f i T := by
  let x:=col c (f i)
  let u:portion f x:=⟨i,part.mpr rfl⟩
  have g:=h.restrict co cp ha hc (Tree.prime p).pos s x
  choose v y z w using g.copy u
  refine ⟨fun r=>(v r).val,?_,fun r=>(g.stable (v r) u (y r) (z r)).2,z,w⟩
  intro r
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (merge (co.of_dvd (dvd_mul_right a b) (dvd_mul_right c d)) (y r)
      ((ZMod.intCast_eq_intCast_iff _ _ c).mp (part.mp (v r).property)))

def curve (p:ℕ) (f:I→Point) (T:ZMod p→I) (r:ZMod p):ZMod p := high p (f (T r))

theorem lift {A B C:Point} (u:low p B=low p A) (v:low p C=low p A)
    (L:det (col p A,high p A) (col p B,high p B) (col p C,high p C)=0) :
    Line p (p^2) A B C := by
  apply Paired.restore u v
  rw [plane_line (Tree.prime p)]
  exact sub_eq_zero.mp L

theorem Flow.arc (g:Flow a b p f i T) (h:Uniform (a*p) (c*p^2) f)
    (cp:(a*c).Coprime (p*p^2)) : Arc (Parabola.graph (curve p f T)) := by
  intro l hl m hm n hn lm ln mn e
  obtain ⟨x,_,rfl⟩:=mem_image.mp hl
  obtain ⟨y,_,rfl⟩:=mem_image.mp hm
  obtain ⟨z,_,rfl⟩:=mem_image.mp hn
  have same {r s:F} (h:T r=T s) : (r,curve p f T r)=(s,curve p f T s) := by
    have eq:=(g.at_r r).symm.trans ((congrArg (fun t=>col p (f t)) h).trans (g.at_r s))
    rw [eq]
  apply h.2 (T x) (T y) (T z) (mt same lm) (mt same ln) (mt same mn)
  apply (Torus.split cp _ _ _).mpr
  refine ⟨fixed_col ((g.col_eq y).trans (g.col_eq x).symm)
    ((g.col_eq z).trans (g.col_eq x).symm),lift ((g.mark y).trans (g.mark x).symm)
    ((g.mark z).trans (g.mark x).symm) ?_⟩
  rw [g.at_r,g.at_r,g.at_r]
  exact e

#print axioms Flow.arc
end
end Torus.Chord
