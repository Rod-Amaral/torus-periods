import TorusFiveArborSurplusPeriod
import TorusPlaneLine
namespace Torus.Compression.Repair
open Finset
open scoped Classical
namespace Chord
variable {n p q:ℕ} [Fact p.Prime] [Fact q.Prime] {i j k l:Fin n}
variable {G:Finset (Fin n × Fin n)}

def base (n:ℕ):ℤ:=2*((n:ℤ)+1)^2
def width (n:ℕ):ℤ:=base n*(n+1)
def tag (i:Fin n):ℤ:=width n+base n*i.val+(i.val:ℤ)^2

theorem positive (n:ℕ):0<base n:=by unfold base;positivity
theorem large (n:ℕ):0<width n:=mul_pos (positive _) (by positivity)

theorem low (i:Fin n):width n≤tag i:=by have:=positive n;unfold tag;nlinarith [show 0≤(i.val:ℤ) by positivity]

theorem digit_bound (i:Fin n):2*(i.val:ℤ)^2<base n:=by
  unfold base
  have B:(i.val:ℤ)<n:=by exact_mod_cast i.isLt
  have N:0≤(i.val:ℤ):=by positivity
  nlinarith

theorem high (i:Fin n):tag i<2*width n:=by
  have B:(i.val:ℤ)<n:=by exact_mod_cast i.isLt
  have H:=mul_lt_mul_of_pos_left B (positive n)
  have D:=digit_bound i
  have P:=positive n
  unfold tag width
  nlinarith

theorem strict_tag (H:i<j):tag i<tag j:=by
  have B:(i.val:ℤ)<j.val:=by exact_mod_cast H
  have K:=mul_lt_mul_of_pos_left B (positive n)
  have N:0≤(i.val:ℤ):=by positivity
  unfold tag
  nlinarith

theorem injective (n:ℕ):Function.Injective (tag (n:=n)):=by
  intro i j D
  exact lt_trichotomy i j |>.elim (fun G=>False.elim ((strict_tag G).ne D))
    (fun V=>V.resolve_right fun G=>(strict_tag G).ne D.symm)

theorem sidon (E:tag i+tag j=tag k+tag l): (i=k ∧ j=l) ∨ (i=l ∧ j=k):=by
  unfold tag at E
  have I:=digit_bound i
  have J:=digit_bound j
  have K:=digit_bound k
  have L:=digit_bound l
  have R:(i.val:ℤ)+j.val=k.val+l.val:=by
    rcases lt_trichotomy ((i.val:ℤ)+j.val) ((k.val:ℤ)+l.val) with A|A|A
    · have C:=mul_le_mul_of_nonneg_left (show (i.val:ℤ)+j.val+1≤k.val+l.val by omega) (positive n).le
      nlinarith [sq_nonneg (k.val:ℤ),sq_nonneg (l.val:ℤ)]
    · exact A
    have C:=mul_le_mul_of_nonneg_left (show (k.val:ℤ)+l.val+1≤ i.val+j.val by omega) (positive n).le
    nlinarith [sq_nonneg (i.val:ℤ),sq_nonneg (j.val:ℤ)]
  have U:2*((i.val:ℤ)-k.val)*(i.val-l.val)=0:=by
    linear_combination E-(base n+(j.val:ℤ)-i.val+k.val+l.val)*R
  simp only [mul_eq_zero,sub_eq_zero,Int.ofNat_inj] at U
  rcases U with (A|A)|A
  · norm_num at A
  · left;constructor <;>apply Fin.ext <;>omega
  right;constructor <;>apply Fin.ext <;>omega

end Chord

end Torus.Compression.Repair
