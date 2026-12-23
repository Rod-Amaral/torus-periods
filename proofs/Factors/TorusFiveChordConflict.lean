import TorusFiveChordFlow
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


theorem same_line {A B C:Point} (x:col a A=col a B) (y:A.2 ≡ B.2 [ZMOD b]) :
    Line a b A B C := by
  refine ⟨0,1,C.1-A.1,C.2-A.2,?_,?_,by simp,by simp⟩
  · simpa using ((ZMod.intCast_eq_intCast_iff _ _ _).mp x.symm).sub_right A.1
  simpa using y.symm.sub_right A.2

theorem Flow.conflict (g:Flow a b p f i T) (v:Flow a b p f j U)
    (h:Uniform (a*p) (b*d*p^2) f) (cp:(a*(b*d)).Coprime (p*p^2))
    (cd:b.Coprime d) (hd:0<d) (size:65600*d^2≤p)
    (e:low p (f i)=low p (f j)) (ne:col a (f i)≠col a (f j)) : False := by
  let _:NeZero d:=⟨hd.ne'⟩
  let tag (t:F):ZMod d:=(f (T t)).2
  let color (t:F) := (Fintype.equivFinOfCardEq (ZMod.card d)) (tag t)
  obtain ⟨t,x,s,tx,same,w⟩:=colored_secant hd size color (g.arc h cp) (v.arc h cp)
  have st : tag t=tag x:=(Fintype.equivFinOfCardEq (ZMod.card d)).injective same
  have y:=merge cd ((g.height t).trans (g.height x).symm)
    ((ZMod.intCast_eq_intCast_iff _ _ d).mp st)
  have diff (r:F) : T r≠U s := by
    intro l
    apply ne
    rw [←g.col_eq r,←v.col_eq s,l]
  have z:T t≠T x:=fun h=>tx ((g.at_r t).symm.trans
    ((congrArg (fun i=>col p (f i)) h).trans (g.at_r x)))
  apply h.2 (T t) (T x) (U s) z (diff t) (diff x)
  apply (Torus.split cp _ _ _).mpr
  refine ⟨same_line ((g.col_eq t).trans (g.col_eq x).symm) y,
    lift ((g.mark x).trans (g.mark t).symm) ((v.mark s).trans (e.symm.trans (g.mark t).symm)) ?_⟩
  rw [g.at_r,g.at_r,v.at_r]
  exact w

#print axioms Flow.conflict
end
end Torus.Chord
