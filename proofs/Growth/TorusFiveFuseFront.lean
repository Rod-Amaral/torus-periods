import TorusFiveFuseGroup
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

def arrivals (z:ℕ→ℤ) (a:K) (p:ℤ) (r:K) :=
  (range 81).filter (fun y:ℕ=> (y:K)≠a ∧ z y ≡ p+27*r.val*((y:ℤ)-a.val) [ZMOD 81])
def bill (z:ℕ→ℤ) (a:K) (p:ℤ) (r:K):= #(arrivals z a p r)

theorem entry (h:y∈arrivals z a p r) : y<81 ∧ (y:K)≠a:=
  ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem outer {x:ℕ} (e:(x:K)=a) (h:y∈arrivals z a p r) :
    (↑((y:ℤ)-x):K)≠0:=by
  simp only [Int.cast_sub,Int.cast_natCast,e]
  exact sub_ne_zero.mpr (entry h).2

namespace Group
variable (G:Group z a p)
theorem outside (i j:K) (t:Bool) (h:y∈arrivals z a p r):
    1≤power z (G.point i j t) y 3 r:=by
  have H:=(mem_filter.mp h).2.2
  obtain ⟨c,hc⟩:=(Int.modEq_iff_dvd.mp H)
  let Y:ℤ:=r.val*((y:ℤ)-a.val)-3*(c+(G.e i j).val+3*(G.f i j).val+9*G.tail i j t)
  refine earns (h:=0) (Y:=Y) (by decide)
    (by rw [pow_zero,one_mul]) (outer (G.hit i j t) h) ?_ ?_
  · rw [G.read]
    unfold Y
    linear_combination -hc
  · simp [Y,G.hit,show (3:K)=0 by decide]

theorem outside4 (i j:K) (t:Bool) (h:y∈arrivals z a p 0) :
    1≤allFour z (G.point i j t) y:=by
  have H:=(mem_filter.mp h).2.2
  simp only [ZMod.val_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero] at H
  obtain ⟨c,hc⟩:=Int.modEq_iff_dvd.mp H
  refine earns_all (h:=0) (Y:=-c-(G.e i j).val-3*(G.f i j).val-9*G.tail i j t)
    (by decide) (by rw [pow_zero,one_mul]) (outer (G.hit i j t) h) ?_
  rw [G.read];linear_combination -hc

theorem x1 (i j k l:K) (t s:Bool):
    (G.point k l s:ℤ)-G.point i j t =
      3^1*((k.val:ℤ)-i.val+3*(l.val:ℤ)-3*j.val+
        9*(G.digit k l s).val-9*(G.digit i j t).val):=by
  simp only [point,addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
theorem x2 (i j l:K) (t s:Bool):
    (G.point i l s:ℤ)-G.point i j t =
      3^2*((l.val:ℤ)-j.val+3*(G.digit i l s).val-3*(G.digit i j t).val):=by
  simp only [point,addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
theorem x3 (i j:K) :
    (G.point i j true:ℤ)-G.point i j false =
      3^3*(((G.digit i j true).val:ℤ)-(G.digit i j false).val):=by
  simp only [point,addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring

#print axioms outside
end Group

end Torus.Pencil.Fuse
