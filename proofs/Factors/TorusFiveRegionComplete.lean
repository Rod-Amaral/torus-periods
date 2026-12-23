import TorusFiveRegionChange

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p}

theorem shift_bin {x : ℤ} (bc : Agree l b x) (no : ¬Agree (l+1) b x) :
    Agree (l+1) b (x-2^l) := by
  simpa only [add_sub_cancel_right] using (flip bc no).symm.sub_right (2^l)

theorem Change.complete (q : Change B z b (l+1) k R S v w)
    (d : Cluster B z b F (l+1)) (odd : 2<p) {r} (hr : r∈S)
    (bc : Agree l b c) (nc : ¬Agree (l+1) b c) :
    ∃ G, Column B z c G ∧ B.high (F r)=B.high (G r) := by
  let K := binSet a (l+1) b
  let L (x : ZMod (W a)) := v-2^k*1*x.val
  have pick (x : ZMod (W a)) : ∃ i, x∈K → B.X i=r ∧ B.Y i=z ∧ B.high i=B.high (F r) ∧
      Agree (l+1) b (B.x i-2^l) ∧ Agree (a+1+k) (L x) (stripe k 1 (B.f i)) := by
    by_cases h : x∈K
    · have bx := (mem_filter.mp h).2
      obtain ⟨i,xi,yi,e,out,st⟩ := q.hit d odd hr bx
      have xx : Agree (l+1+k) (2^k*1*b) (2^k*1*x.val) := by
        rw [mul_one,Agree,add_comm,pow_add];exact bx.mul_left'
      have neighbor := q.next d odd (j:=i) (by rwa [xi]) yi (by rw [xi,e]) out
        (((Int.ModEq.refl v).sub xx).trans (down st (Nat.add_le_add_right d.le k)))
      exact ⟨i,fun _ => ⟨xi,yi,e,shift_bin neighbor out,st⟩⟩
    exact ⟨F r,fun v => (h v).elim⟩
  choose J H using pick
  let code (x) : ZMod (W a) := ↑(B.x (J x)-2^l)
  have inj : Set.InjOn code K := by
    intro x hx y hy eq
    obtain ⟨xi,yi,_,_,si⟩ := H x hx
    obtain ⟨xj,yj,_,_,sj⟩ := H y hy
    have e : J x=J y := by
      by_contra n
      apply B.separate odd n (xi.trans xj.symm) (yi.trans yj.symm) 0
      change ((B.x (J x)-2^l:ℤ):ZMod (W a))=↑(B.x (J y)-2^l) at eq
      simp only [Int.cast_sub,Int.cast_pow,Int.cast_ofNat,sub_left_inj] at eq
      simpa only [Board.col,Board.x,zero_mul,sub_zero] using eq
    rw [e] at si
    have same := si.trans sj.symm
    have proj : Agree (a+1) (x.val:ℤ) y.val := by
      have v := Int.modEq_iff_dvd.mp same
      unfold L at v
      rw [Agree,Int.modEq_iff_dvd]
      apply Int.dvd_of_mul_dvd_mul_left (show (2:ℤ)^k≠0 by positivity)
      rw [←pow_add,add_comm k (a+1)]
      convert dvd_neg.mpr v using 1
      ring
    have eq : ((x.val:ℤ):ZMod (W a))=↑(y.val:ℤ) := by
      rw [ZMod.intCast_eq_intCast_iff]
      simpa only [Agree,W,Nat.cast_pow,Nat.cast_ofNat] using proj
    simpa using eq
  have im : K.image code=K := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact (mem_bin d.le _).mpr (H x hx).2.2.2.1
    rw [card_image_of_injOn inj]
  have target : (↑(c-2^l:ℤ):ZMod (W a))∈K := (mem_bin d.le _).mpr (shift_bin bc nc)
  rw [←im] at target
  obtain ⟨x,hx,eq⟩ := mem_image.mp target
  obtain ⟨xi,yi,hi,_,_⟩ := H x hx
  obtain ⟨G,g,gi⟩ := B.column odd (J x)
  rw [xi] at gi
  rw [yi] at g
  have xc : Agree (a+1) (B.x (J x)) c := by
    unfold code at eq
    rw [ZMod.intCast_eq_intCast_iff] at eq
    simpa only [Agree,W,Nat.cast_pow,Nat.cast_ofNat,sub_add_cancel] using eq.add_right (2^l)
  exact ⟨G,⟨g.toTrack,fun s => (g.loc s).trans xc⟩,by rw [gi,hi]⟩

#print axioms Change.complete
end Torus.Paired
