import TorusFiveRegionCount

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R : Finset (ZMod p)} {i j : Idx a p}

def reduceLine (a k : ℕ) (b v x : ℤ) : ZMod (W a) := ↑(b+(x-v)/2^k)

theorem reduce_mem (le : l≤a+1) (hx : Agree (l+k) v u) :
    reduceLine a k b v u∈binSet a l b := by
  obtain ⟨d,e⟩ := Int.modEq_iff_dvd.mp hx
  rw [reduceLine,mem_bin le,Agree,Int.modEq_iff_dvd,add_sub_cancel_left,e,
    add_comm l k,pow_add,mul_assoc,Int.mul_ediv_cancel_left _ (by positivity)]
  exact dvd_mul_right _ _

theorem reduce_eq (a : ℕ) (b : ℤ) (hx : Agree (l+k) v u) (hy : Agree (l+k) v w) :
    reduceLine a k b v u=reduceLine a k b v w ↔ Agree (a+1+k) u w := by
  obtain ⟨d,e⟩ := Int.modEq_iff_dvd.mp (down hx (show k≤l+k by omega))
  obtain ⟨f,g⟩ := Int.modEq_iff_dvd.mp (down hy (show k≤l+k by omega))
  rw [reduceLine,reduceLine,ZMod.intCast_eq_intCast_iff,e,g,
    Int.mul_ediv_cancel_left _ (by positivity),Int.mul_ediv_cancel_left _ (by positivity),
    W,Nat.cast_pow,Nat.cast_ofNat,Int.modEq_iff_dvd,add_sub_add_left_eq_sub,Agree,
    Int.modEq_iff_dvd,show w-u=2^k*(f-d) by linear_combination g-e,
    add_comm (a+1) k,pow_add (2:ℤ) k (a+1)]
  exact (Int.mul_dvd_mul_iff_left (show (2:ℤ)^k≠0 by positivity)).symm

structure Filled (B : Board a p) (z : ZMod p) (b : ℤ) (l k : ℕ)
    (R : Finset (ZMod p)) (v : ℤ) : Prop where
  many : 2<R.card
  heights : ∀ i∈B.band z b l R, Agree (l+k) v (B.y i)

theorem Filled.line (h : Filled B z b l k R v) (u : ℤ) (hi : i∈B.band z b l R) :
    Agree (l+k) (v-2^k*u*b) (stripe k u (B.f i)) := by
  have x := (B.in_band.mp hi).2.1
  have q : Agree (l+k) (2^k*(u*b)) (2^k*(u*B.x i)) := by
    rw [Agree,add_comm,pow_add]
    exact (x.mul_left u).mul_left'
  unfold stripe
  rw [mul_assoc,mul_assoc]
  exact (h.heights i hi).sub q

theorem Cluster.fill (d : Cluster B z b F l) (odd : 2<p) (h : Filled B z b l k R v)
    (beam : Beam a k u) {w : ℤ} (hw : Agree (l+k) (v-2^k*u*b) w) (r) (hr : r∈R) :
    ∃! i, i∈B.band z b l R ∧ B.X i=r ∧ Agree (a+1+k) (stripe k u (B.f i)) w := by
  let code := reduceLine a k b (v-2^k*u*b)
  let Y (i) := code (stripe k u (B.f i))
  have mem (i) (hi : i∈B.band z b l R) : B.X i∈R ∧ Y i∈binSet a l b :=
    ⟨(B.in_band.mp hi).2.2,reduce_mem d.le (h.line u hi)⟩
  have priv (i) (hi : i∈B.band z b l R) (j) (hj : j∈B.band z b l R)
      (ij : i≠j) (x : B.X i=B.X j) (y : Y i=Y j)
      (q) (hq : q∈B.band z b l R) (e : Y i=Y q) : q=i ∨ q=j := by
    obtain ⟨D,_,rep⟩ := beam.exists
    apply d.private_pair odd hi hj ((rep.on B (B.f i) i).mpr (by rfl)) _ _ x ij (B.in_band.mp hq).1
    · exact (rep.on _ _ _).mpr ((reduce_eq a b (h.line u hi) (h.line u hj)).mp y)
    exact (rep.on _ _ _).mpr ((reduce_eq a b (h.line u hi) (h.line u hq)).mp e)
  obtain ⟨i,⟨hi,xi,yi⟩,uniq⟩ := fiber_saturation h.many (d.count odd R) B.X Y mem priv
    (code w) (reduce_mem d.le hw) r hr
  refine ⟨i,⟨hi,xi,(reduce_eq a b (h.line u hi) hw).mp yi⟩,?_⟩
  rintro j ⟨hj,xj,yj⟩
  exact uniq j ⟨hj,xj,(reduce_eq a b (h.line u hj) hw).mpr yj⟩

#print axioms Cluster.fill
end Torus.Paired
