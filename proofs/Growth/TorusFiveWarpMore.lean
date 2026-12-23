import TorusFiveWarpCode
namespace Torus.Refine.Warp
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}

variable {g:ℕ→ℕ}

theorem Split.agree (s:Split m b r k g) (hr:0<r) (e:index m b (r*2) x=index m b (r*2) y) :
    addBit m b r k g x=addBit m b r k g y:=by
  have a:=s.same (x:=x) (y:=y) (by rw [←half_index m b x hr,←half_index m b y hr,e])
  simp only [addBit,tag,e,a]

theorem Split.pair (s:Split m b r k g) (hr:0<r) (hm:0<m) (hk:0<k)
    (xy:x≠y) (xz:x≠z) (yz:y≠z) (h:Near m b 1 x y) (f:Near m b 1 x z)
    (a:area x y z (addBit m b r k g x) (addBit m b r k g y) (addBit m b r k g z)=0)
    (i:tag m b r x=tag m b r y) : tag m b r x=tag m b r z:=by
  by_contra v
  have n:index m b (r*2) x≠index m b (r*2) y:=by
    intro w
    have u:=s.agree hr w
    have eq:=(zero_pair xy xz yz a (Or.inl (by rw [u]))).2
    have bad:=apart s v
    rw [eq,sub_self,abs_zero] at bad
    exact (by positivity:(0:ℤ)<((r*2:ℕ):ℤ)*k).not_ge bad
  exact exclude hm (by omega:0<r*2) h f n i (tight s i) hk (apart s v) a

theorem Split.more (s:Split m b r k g) (hr:0<r) (hm:0<m) (hk:0<k) :
    Split m b (r*2) ((r*2+2)*k) (addBit m b r k g):=by
  refine ⟨?_,fun w=>s.agree hr w,?_⟩
  · intro x
    have t:tag m b r x<2:=Nat.mod_lt _ (by decide)
    have w:=s.bound x
    rw [addBit]
    nlinarith only [Nat.mul_le_mul_right ((r*2+1)*k) (show tag m b r x≤1 by omega),w]
  intro x y z xy xz yz h f a
  have t:tag m b r x=tag m b r y ∧ tag m b r x=tag m b r z:=by
    have e:tag m b r x<2:=Nat.mod_lt _ (by decide)
    have l:tag m b r y<2:=Nat.mod_lt _ (by decide)
    have u:tag m b r z<2:=Nat.mod_lt _ (by decide)
    rcases (by omega:tag m b r x=tag m b r y ∨ tag m b r x=tag m b r z ∨
        tag m b r y=tag m b r z) with i|i|i
    · exact ⟨i,s.pair hr hm hk xy xz yz h f a i⟩
    · exact ⟨s.pair hr hm hk xz xy yz.symm f h (by unfold area at *;linear_combination -a) i,i⟩
    have p:=(s.pair hr hm hk yz xy.symm xz.symm (h.join f) h.flip
      (by unfold area at *;linear_combination a) i).symm
    exact ⟨p,p.trans i⟩
  have eq:area x y z (g x) (g y) (g z)=0:=by
    simp only [area,addBit,←t.1,←t.2,Nat.cast_add] at a
    unfold area
    linear_combination a
  obtain ⟨w,j⟩:=s.rigid xy xz yz h f eq
  rw [←half_index m b x hr,←half_index m b y hr] at w
  rw [←half_index m b x hr,←half_index m b z hr] at j
  unfold tag at t
  omega

#print axioms Split.more
end Torus.Refine.Warp
