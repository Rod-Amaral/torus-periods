import TorusFiveResetRenew

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p} {d m : ℕ}
    {D : Point} {t : ZMod p}

structure Parcel (B : Board a p) (z : ZMod p) (k l : ℕ) (b v : ℤ) (R : Finset (ZMod p)) : Prop where
  group : ∃ F, Cluster B z b F l
  same : Filled B z b l k R v
  big : 2*p+6<5*R.card
  most : p<2*R.card

noncomputable def Board.targets (B : Board a p) (z t : ZMod p) (D : Point)
    (k l : ℕ) (u b v : ℤ) :=
  (B.cross z t).filter fun j =>
    B.dense z (B.f j) D ∧ Agree (l+k) (v-2^k*u*b) (stripe k u (B.f j))

theorem Parcel.dense (d : Parcel B z k l b v R) (odd : 2<p) (beam : Beam a k u)
    (s : short a D) (rep : Represents a k u D)
    (line : Agree (l+k) (v-2^k*u*b) (stripe k u (B.f j))) :
    B.dense z (B.f j) D := by
  obtain ⟨F,f⟩ := d.group
  refine (f.toTrack.concentrate odd s d.big ?_).1
  intro r hr
  obtain ⟨i,⟨hi,xi,e⟩,_⟩ := f.fill odd d.same beam line r hr
  obtain ⟨yi,_,_,ei⟩ := f.info odd hi
  rw [xi] at ei
  exact ⟨i,(rep.on _ _ _).mpr e.symm,xi,yi,ei⟩

theorem Parcel.capacity (d : Parcel B z k l b v R) (odd : 2<p) (beam : Beam a k u)
    (s : short a D) (rep : Represents a k u D) (t : ZMod p) :
    ((B.cross z t).filter fun j => Agree l b (B.x j)).card ≤
      (B.targets z t D k l u b v).card := by
  obtain ⟨F,f⟩ := d.group
  let bins := binSet a l b
  let U := (B.cross z t).filter fun j => Agree l b (B.x j)
  have size : U.card=bins.card := by
    have eq : U=B.band z b l {t} := by
      ext i
      simp only [U,mem_filter,B.in_cross,B.in_band,mem_singleton]
      tauto
    rw [eq,f.count odd,card_singleton,mul_one]
  rw [size]
  let ref := v-2^k*u*b
  let key (x : ZMod (W a)) := ref+2^k*((x.val:ℤ)-b)
  have coarse (x) (hx : x∈bins) : Agree (l+k) ref (key x) := by
    unfold key
    rw [Agree,Int.modEq_iff_dvd,add_sub_cancel_left,add_comm l k,pow_add]
    exact mul_dvd_mul (dvd_refl _) (Int.modEq_iff_dvd.mp (mem_filter.mp hx).2)
  have pick (x : ZMod (W a)) : ∃ i, x∈bins → i∈B.targets z t D k l u b v ∧
      Agree (a+1+k) (key x) (stripe k u (B.f i)) := by
    by_cases q : x∈bins
    · obtain ⟨i,xi,yi,_,line⟩ := f.supply odd d.same d.big beam (coarse x q) t
      have st := (coarse x q).trans (down line (Nat.add_le_add_right f.le k))
      exact ⟨i,fun _ => ⟨mem_filter.mpr ⟨B.in_cross.mpr ⟨xi,yi⟩,d.dense odd beam s rep st,st⟩,line⟩⟩
    exact ⟨F t,fun h => (q h).elim⟩
  choose g ok using pick
  apply card_le_card_of_injOn g (fun x hx => (ok x hx).1)
  intro x hx y hy eq
  have q := (ok x hx).2
  rw [eq] at q
  have div := Int.modEq_iff_dvd.mp (q.trans (ok y hy).2.symm)
  unfold key at div
  rw [add_sub_add_left_eq_sub,←mul_sub,sub_sub_sub_cancel_right,
    add_comm (a+1) k,pow_add (2:ℤ) k (a+1)] at div
  have e : ((x.val:ℤ):ZMod (W a))=↑(y.val:ℤ) := by
    rw [ZMod.intCast_eq_intCast_iff,Int.modEq_iff_dvd]
    simpa only [W,Nat.cast_pow,Nat.cast_ofNat] using Int.dvd_of_mul_dvd_mul_left (show (2:ℤ)^k≠0 by positivity) div
  simpa using e

#print axioms Parcel.capacity
end Torus.Paired
