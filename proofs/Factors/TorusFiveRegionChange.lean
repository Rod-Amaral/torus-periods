import TorusFiveRegionSupply

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p}

structure Change (B : Board a p) (z : ZMod p) (b : ℤ) (l k : ℕ)
    (R S : Finset (ZMod p)) (v w : ℤ) : Prop where
  left : Filled B z b l k R v
  right : Filled B z b l k S w
  big : 2*p+6<5*R.card
  beam : Beam a k 1
  low : Agree (l+k-1) v w
  ne : ¬Agree (l+k) v w

theorem Change.hit (q : Change B z b l k R S v w) (d : Cluster B z b F l) (odd : 2<p)
    {r} (hr : r∈S) {c : ℤ} (bc : Agree l b c) :
    ∃ i, B.X i=r ∧ B.Y i=z ∧ B.high i=B.high (F r) ∧ ¬Agree l b (B.x i) ∧
      Agree (a+1+k) (v-2^k*1*c) (stripe k 1 (B.f i)) := by
  have x : Agree (l+k) (2^k*1*b) (2^k*1*c) := by
    rw [mul_one,Agree,add_comm,pow_add];exact bc.mul_left'
  have coarse : Agree (l+k) (v-2^k*1*b) (v-2^k*1*c) := (Int.ModEq.refl _).sub x
  obtain ⟨i,xi,yi,e,st⟩ := d.supply odd q.left q.big q.beam coarse r
  refine ⟨i,xi,yi,e,?_,st⟩
  intro bi
  have hi := B.in_band.mpr (show B.Y i=z ∧ Agree l b (B.x i) ∧ B.X i∈S from
    ⟨yi,bi,xi.symm ▸ hr⟩)
  have he := (coarse.trans (down st (Nat.add_le_add_right d.le k))).trans (q.right.line 1 hi).symm
  exact q.ne (by simpa only [sub_add_cancel] using he.add_right (2^k*1*b))

theorem even_shift {x : ℤ} (ne : ¬(2:ℤ)^l∣x) : ∃ t : ℤ,
    Agree (l+1) (2^l) (2*t*x) := by
  cases l with
  | zero => simp at ne
  | succ l =>
    obtain ⟨t,e⟩ := bit_product ne
    refine ⟨t,?_⟩
    rw [Agree,pow_succ' (2:ℤ) (l+1),pow_succ' (2:ℤ) l,mul_assoc]
    simpa only [pow_succ' (2:ℤ) l] using (e.mul_left' :
        2*2^l ≡ 2*(t*x) [ZMOD 2*2^(l+1)])

theorem Change.next (q : Change B z b (l+1) k R S v w)
    (d : Cluster B z b F (l+1)) (odd : 2<p) (x : B.X j∈S) (y : B.Y j=z)
    (ej : B.high j=B.high (F (B.X j))) (out : ¬Agree (l+1) b (B.x j))
    (hit : Agree (l+1+k) (v-2^k*1*b) (stripe k 1 (B.f j))) :
    Agree l b (B.x j) := by
  by_contra n
  obtain ⟨t,e⟩ := even_shift (mt Int.modEq_iff_dvd.mpr n)
  have beam : Beam a k (1-2*t) := ⟨q.beam.1,q.beam.2.1,Or.inl (by omega)⟩
  apply d.exclude odd q.right beam x y ej out
  have diff : Agree (l+k+1) w (v+2^(l+k)) := by
    have low := q.low
    have ne := q.ne
    rw [show l+1+k=l+k+1 by omega,Nat.add_sub_cancel] at low
    rw [show l+1+k=l+k+1 by omega] at ne
    exact flip low ne
  rw [show l+k+1=l+1+k by omega] at diff
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp diff
  obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp (scale k e)
  obtain ⟨n,hn⟩ := Int.modEq_iff_dvd.mp hit
  apply Int.modEq_iff_dvd.mpr
  refine ⟨u+m+n,?_⟩
  unfold Board.x at hm
  unfold stripe at hn ⊢
  rw [pow_add (2:ℤ) l k] at hu
  linear_combination hu + hm + hn

#print axioms Change.next
end Torus.Paired
