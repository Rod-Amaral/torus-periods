import TorusFiveBoxGrow
namespace Torus.Refine
open Digits Interleave
variable {a b d m n k p q t j r l x y z:ℕ} {u v w:ℤ}


def index (m b r x:ℕ) := band m (b*r) x % r

theorem band_back (hr:0<r) : band m (b*r) x / r=band m b x:=by
  unfold band
  rw [Nat.div_div_eq_div_mul,show b*r*x=r*(b*x) by ring,mul_comm m r,Nat.mul_div_mul_left _ _ hr]

theorem band_sum (hr:0<r) : index m b r x + r*band m b x=band m (b*r) x:=by
  have E:=Nat.mod_add_div (band m (b*r) x) r
  rw [band_back hr] at E
  exact E

theorem Near.extend (h:Near m b d x y) (hr:0<r) (e:index m b r x=index m b r y) :
    Near m (b*r) d x y := by
  refine ⟨?_,h.same⟩
  rw [←band_sum hr,←band_sum (x:=y) hr,h.room,e]

theorem Near.before (h:Near m b d x y) (hr:0<r) (e:index m b r x < index m b r y) :
    x < y := by
  by_contra! hle
  have v:band m (b*r) y ≤ band m (b*r) x := Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)
  rw [←band_sum hr,←band_sum (x:=x) hr,h.room] at v
  omega

theorem halve (hm:0<m) (hb:0<b) (later:Clear m (b*2) 1 n) : Clear m b 1 (n+1) := by
  apply grow hm hb (by decide) (Nat.coprime_one_left m) (index m b 2) _ _ later
  · intro x
    have := Nat.mod_lt (band m (b*2) x) (by decide:0<2)
    unfold index
    omega
  intro x y z xy xz yz v w A
  have lo (i:ℕ): index m b 2 i < 2:= Nat.mod_lt _ (by decide)
  have := lo x
  have := lo y
  have := lo z
  obtain ⟨i,j⟩ := zero_pair xy xz yz A (by omega)
  exact ⟨by omega,by omega,v.extend (by decide) (by omega),w.extend (by decide) (by omega)⟩

def zig (i:ℕ):ℕ := 2*(i%2)+(1-i/2)

theorem zig_lock (hx:x<4) (hy:y<4) : zig x = zig y → x=y:=by
  unfold zig
  omega

theorem wiggle (xy:x<y) (yz:y<z) (hz:z<4) :
    (zig x < zig y ∧ zig z < zig y) ∨ (zig y < zig x ∧ zig y < zig z) := by
  unfold zig
  omega

theorem turn (xy:x<y) (yz:y<z) (e:(u<v ∧ w<v) ∨ (v<u ∧ v<w)) :
    area x y z u v w≠0:=by
  have a:(x:ℤ)<y:=by omega
  have b:(y:ℤ)<z:=by omega
  rw [show area x y z u v w=((y:ℤ)-x)*(w-v)+(z-y)*(u-v) by unfold area;ring]
  rcases e with ⟨c,d⟩|⟨c,d⟩
  · exact (add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr a) (sub_neg.mpr d))
      (mul_neg_of_pos_of_neg (sub_pos.mpr b) (sub_neg.mpr c))).ne
  exact (add_pos (mul_pos (sub_pos.mpr a) (sub_pos.mpr d))
    (mul_pos (sub_pos.mpr b) (sub_pos.mpr c))).ne'

#print axioms halve
#print axioms turn
end Torus.Refine
