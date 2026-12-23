import TorusFiveSpinSpread
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Torus.Strips Torus.Stack
variable {a b c d q n:ℕ} {I:Type} [Fintype I] {G:I→Point}
variable {i j:I} {A B:ZMod p→I}

structure ArrayOn (c p:ℕ) (G:I→Point) (Q:ZMod c→ZMod p→I) : Prop where
  left : ∀u x,col c (G (Q u x))=u
  right : ∀u x,col p (G (Q u x))=x
  mark : ∀u v x y,low p (G (Q u x))=low p (G (Q v y))
  top : ∀u v x,high p (G (Q u x))=high p (G (Q v x))

theorem array_on (hc:c.Prime) (sz:threshold (2*c)≤p) (h:Uniform (c*p) (c^k*p^2) G)
    (cp:(c*c^k).Coprime (p*p^2)) (s:Across c p G i) : ∃Q,ArrayOn c p G Q := by
  have odd:2<p:=by nlinarith [(threshold_simple (by have:=hc.pos;omega:0<2*c)).trans sz,hc.pos]
  have H:Uniform (1*c*p) (1*c^k*p^2) G:=by simpa using h
  have C:(1*c*(1*c^k)).Coprime (p*p^2):=by simpa using cp
  choose r u v using s
  choose Q D using fun x=>flow_exists H (by simp) cp Nat.one_pos hc.pos (rigid_one odd) (r x)
  refine ⟨Q,?_,fun x t=>(D x).at_r t,?_,?_⟩
  · intro x t
    have :=(D x).col_eq t
    rw [one_mul] at this
    exact this.trans (u x)
  · intro x y a b
    exact (((D x).mark a).trans (v x)).trans (((D y).mark b).trans (v y)).symm
  intro x y a
  by_cases z:x=y
  · rw [z]
  have dif:col (1*c) (G (r x))≠col (1*c) (G (r y)):=by rw [one_mul,u x,u y];exact z
  have eq:=(v x).trans (v y).symm
  have E:=coincide hc sz ((D x).arc H C) ((D y).arc H C)
    (clear_of (D x) (D y) H C (by simp) eq dif)
    (clear_of (D y) (D x) H C (by simp) eq.symm (Ne.symm dif))
  exact congrFun E a

#print axioms array_on

end
end Torus.Mirror.Spin
