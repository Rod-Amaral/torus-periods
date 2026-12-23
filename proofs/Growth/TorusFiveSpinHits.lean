import TorusFiveSpinSigned
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Polynomial
variable {D:Curve p}

def hit (D:Curve p) (t x v:F) := height D v=(t+x)*v-t*x
def secants (D:Curve p) (T:Finset F) (t x:F) := T.filter (hit D t x)

structure Closed (D:Curve p) (S T:Finset F) : Prop where
  left : ∀t∈S,delta D t≠0
  right : ∀v∈T,delta D v≠0
  paired : ∀t∈S,∀x∈S,t≠x→∀v,hit D t x v→v∈T

theorem solve (hp:2<p) {t x w:F} (s:eval x (disc D t)=w^2) :
    hit D t x ((w+t+x-D.b)/(2*D.a)) := by
  rw [disc,disc_eval] at s
  let v:=(w+t+x-D.b)/(2*D.a)
  have f:2*D.a*v=w+t+x-D.b:=mul_div_cancel₀ _ (mul_ne_zero (two_ne hp) D.bend)
  have z:(2*D.a*v-(t+x-D.b))^2=(t+x-D.b)^2-4*D.a*(t*x+D.c):=by
    rw [s,f];ring
  change D.a*v^2+D.b*v+D.c=(t+x)*v-t*x
  apply mul_left_cancel₀ (show 2*2*D.a≠0 from mul_ne_zero (mul_ne_zero (two_ne hp)
    (two_ne hp)) D.bend)
  linear_combination z

theorem Closed.lower (g:Closed D S T) (hp:2<p) (odd:2*m+1=p) {t x:F} (ht:t∈S) (hx:x∈S) :
    1+sign m (eval x (disc D t)) ≤ ((secants D T t x).card:ℤ)+(if t=x then 2 else 0) := by
  by_cases ne:t=x
  · have := sign_range m (eval x (disc D t))
    rw [ite_eq_left ne];omega
  rw [ite_eq_right ne,add_zero]
  let r (w:F):=(w+t+x-D.b)/(2*D.a)
  have good (w:F) (s:eval x (disc D t)=w^2) : r w∈secants D T t x:=by
    have l:=solve hp s
    exact mem_filter.mpr ⟨g.paired t ht x hx ne _ l,l⟩
  by_cases root:IsSquare (eval x (disc D t))
  · obtain ⟨w,hw⟩:=(isSquare_iff_exists_sq _).mp root
    by_cases zero:w=0
    · have h:=(card_pos.mpr ⟨r w,good w hw⟩)
      have pm:0<m:=by omega
      simp only [sign,hw,zero,zero_pow (by decide:2≠0),zero_pow pm.ne',zero_ne_one,
        ite_false,ite_true,add_zero]
      omega
    have diff:r w≠r (-w):=by
      intro e
      have j:=(div_left_inj₀ (mul_ne_zero (two_ne hp) D.bend)).mp e
      apply mul_ne_zero (two_ne hp) zero
      linear_combination j
    have c:=(one_lt_card.mpr ⟨_,good w hw,_,good (-w) (by rwa [neg_sq]),diff⟩)
    have := sign_range m (eval x (disc D t))
    omega
  rw [sign_ns hp odd _ root];omega
#print axioms Closed.lower
end
end Torus.Mirror.Spin
