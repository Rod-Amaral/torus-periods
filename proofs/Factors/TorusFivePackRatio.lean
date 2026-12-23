import TorusFivePackPiece
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w d h b l : ℕ}

variable {U V W:ℤ}

theorem piece_jump (lt:l<b) (low:OrderAt (h+l) (W-U)) (high:(2:ℤ)^(h+l+g)∣V-U)
    (start:(2:ℤ)^k∣(w:ℤ)-r)
    (eq:((s:ℤ)-r)*(piece h b W-piece h b U)=(piece h b V-piece h b U)*(w-r)) :
    (2:ℤ)^(k+g)∣(s:ℤ)-r := by
  have far := piece_order ((pow_dvd_pow _ (Nat.le_add_right h l)).trans low.1) lt low
  apply transfer_gap eq far _ start
  by_cases le:l+g≤b
  · rw [piece_dvd ((pow_dvd_pow _ (by omega : h≤h+l+g)).trans high) le,←Nat.add_assoc]
    exact high
  have v := piece_same ((pow_dvd_pow _ (by omega : h+b≤h+l+g)).trans high)
  rw [v,sub_self]
  exact dvd_zero _

abbrev Cell (a t:ℕ) (u:Group a p) := weave a t u.2.1.val u.2.2.val
abbrev col (u:Group a p) := u.2.2.val

variable {i m o:Group a p}

theorem cell_sep (big:p≤2^t) (im:i≠m) (e:i.1=m.1) : Cell a t m-Cell a t i ≠ 0 := by
  intro eq
  have d : (2:ℤ)^(2*(a+t))∣Cell a t m-Cell a t i := by rw [eq];simp
  obtain ⟨x,y⟩ := unpack_bits i.2.1.isLt m.2.1.isLt (i.2.2.isLt.trans_le big)
    (m.2.2.isLt.trans_le big) d
  have eqx := (mod_nat.mp ((pow_dvd_pow _ (by omega : a≤(2*(a+t)+1)/2)).trans x)).eq_of_lt_of_lt
    i.2.1.isLt m.2.1.isLt
  have eqy := (mod_nat.mp ((pow_dvd_pow _ (by omega : t≤2*(a+t)/2)).trans y)).eq_of_lt_of_lt
    (i.2.2.isLt.trans_le big) (m.2.2.isLt.trans_le big)
  exact im (Prod.ext e (Prod.ext (Fin.ext eqx) (Fin.ext eqy)))

def Straight (t h b:ℕ) (i m o:Group a p) : Prop :=
  ((col m:ℤ)-col i)*(piece h b (Cell a t o)-piece h b (Cell a t i))=
    (piece h b (Cell a t m)-piece h b (Cell a t i))*(col o-col i)

theorem Straight.rotate (u:Straight t h b i m o) : Straight t h b m o i := by
  unfold Straight at *
  linear_combination u

theorem piece_impossible (big:p≤2^t) (im:i≠m) (e:i.1=m.1) (f:i.1=o.1)
    (B:Flat ((2:ℤ)^a) ((2:ℤ)^(2*a-1)) (binary t i) (binary t m) (binary t o))
    (lt:l<b) (low:OrderAt (h+l) (Cell a t o-Cell a t i))
    (high:(2:ℤ)^(h+l+1)∣Cell a t m-Cell a t i)
    (eq:Straight t h b i m o) : False := by
  obtain ⟨u,hu⟩ := order_exists _ (cell_sep big im e)
  have ug : h+l<u := by
    by_contra! no
    exact hu.2 ((pow_dvd_pow _ (by omega : u+1≤h+l+1)).trans high)
  let g:=u-(h+l)
  have v : OrderAt (h+l+g) (Cell a t m-Cell a t i) := by
    rwa [show h+l+g=u by unfold g;omega]
  have first := (unpack_bits i.2.1.isLt o.2.1.isLt (i.2.2.isLt.trans_le big)
    (o.2.2.isLt.trans_le big) low.1).2
  have jump := piece_jump lt low v.1 first (s:=col m) eq
  simp only [binary,←e,←f] at B
  exact double_gap i.2.1.isLt m.2.1.isLt o.2.1.isLt (i.2.2.isLt.trans_le big)
    (m.2.2.isLt.trans_le big) (o.2.2.isLt.trans_le big) (by unfold g;omega : 0<g)
    low v jump B

#print axioms piece_impossible
end Torus.Interleave
