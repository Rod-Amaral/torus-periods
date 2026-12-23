import TorusFiveSpinHits
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}
open Torus.Chord Polynomial
variable {D:Curve p}

theorem hit_eq {t x v:F} (ne:delta D v≠0) (h:hit D t x v) :
    flip D v t=x := by
  have g : delta D v=(x-v)*(t-v) := by
    unfold delta
    rw [show height D v=_ from h];ring
  have a:t-v≠0:=by
    intro z;apply ne;rw [g,z,mul_zero]
  rw [flip,g,mul_div_cancel_right₀ _ a]
  ring

theorem line_transfer (D:Curve p) {t v:F} (ne:t≠v) : hit D t (flip D v t) v := by
  have :=sub_ne_zero.mpr ne
  unfold hit flip delta
  field_simp
  ring

theorem Closed.upper (g:Closed D S T) :
    (∑x∈S,∑t∈S,(secants D T t x).card)+(∑v∈T,loss S (flip D v))≤T.card*S.card := by
  have h (v:F) (hv:v∈T) (t:F) (_:t∈S) :
      (∑x∈S,if hit D t x v then 1 else 0)+(if flip D v t∉S then 1 else 0)≤(1:ℕ) := by
    have le:=(sum_le_sum (s:=S) (fun x _=>(show (if hit D t x v then 1 else 0)≤
        (if flip D v t=x then (1:ℕ) else 0) by
      split
      next y=>rw [ite_eq_left (hit_eq (g.right v hv) y)]
      exact Nat.zero_le _)))
    rw [sum_ite_eq] at le
    split_ifs at * <;> omega
  have w:=sum_le_sum (s:=T) (fun v hv=>sum_le_sum (h v hv))
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at w
  simp only [secants,loss,miss,card_filter]
  simp_rw [sum_comm (s:=S) (t:=T)]
  conv_lhs => lhs; arg 2; ext v; rw [sum_comm]
  exact w
#print axioms Closed.upper
end
end Torus.Mirror.Spin
