import TorusFivePatterns

/-! The projected profile restrictions. Four occupied columns have multiplicities at
    most two. If there are two doubles then the missing column is their midpoint.
    Five occupied columns have multiplicity one throughout. -/
namespace Torus.Five
open Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {P : Plane} {x y z u v w : K}

theorem Arc.no_triple (h : Arc P) (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v)
    (ux : u ≠ x) (uy : u ≠ y) (uv : u ≠ v) (hx : (P x).Nonempty)
    (hy : (P y).Nonempty) (hv : (P v).Nonempty) : (P u).card ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (P u).card)
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp
    (show 1 < ((P u).erase a).card by rw [card_erase_of_mem ha];omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  obtain ⟨d,hd⟩ := hv
  apply triple_test xy ux uy uv
  apply h.six (a:=(u,a)) (b:=(u,b)) (c:=(u,c)) (d:=(v,d)) xy hx hy
  · simp [ux,uy,xv.symm,yv.symm,ha,hb,hc,hd]
  simp [ba.symm,ca.symm,bc,uv]

theorem Arc.midpoint (h : Arc P) (xy : x ≠ y) (xv : x ≠ v) (yv : y ≠ v)
    (ux : u ≠ x) (uy : u ≠ y) (uv : u ≠ v)
    (wx : w ≠ x) (wy : w ≠ y) (wu : w ≠ u) (wv : w ≠ v)
    (hx : (P x).Nonempty) (hy : (P y).Nonempty)
    (hu : 2 ≤ (P u).card) (hv : 2 ≤ (P v).card) :
    x+y = 2*w ∧ u+v = 2*w := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp hu
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp hv
  have E : x+y = 2*w := by
    apply double_test xy xv yv ux uy uv wx wy wu wv
    apply h.six (a:=(u,a)) (b:=(u,b)) (c:=(v,c)) (d:=(v,d)) xy hx hy
    · simp [ux,uy,xv.symm,yv.symm,ha,hb,hc,hd]
    simp [uv,ab,cd]
  have F : (univ : Finset K) = {x,y,u,v,w} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [card_univ,ZMod.card,xy,ux.symm,xv,wx.symm,uy.symm,yv,wy.symm,uv,wu.symm,wv.symm]
  have H : (∑ i : K, i) = 0 := by rw [expand];decide +kernel
  rw [F] at H
  simp [xy,ux.symm,xv,wx.symm,uy.symm,yv,wy.symm,uv,wu.symm,wv.symm] at H
  have five : (5:K) = 0 := by decide
  exact ⟨E,by linear_combination H - E - w*five⟩

theorem Arc.single (h : Arc P) (xy : x ≠ y) (xz : x ≠ z) (xv : x ≠ v) (yz : y ≠ z)
    (yv : y ≠ v) (zv : z ≠ v) (ux : u ≠ x) (uy : u ≠ y) (uz : u ≠ z) (uv : u ≠ v)
    (hx : (P x).Nonempty) (hy : (P y).Nonempty) (hz : (P z).Nonempty) (hv : (P v).Nonempty) :
    (P u).card ≤ 1 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp big
  obtain ⟨d,hd⟩ := hv
  obtain ⟨e,he⟩ := hy
  obtain ⟨c,hc⟩ := hz
  apply single_test xy xz xv yz yv zv ux uy uz uv
  · apply h.six (a:=(u,a)) (b:=(u,b)) (c:=(z,c)) (d:=(v,d)) xy hx ⟨_,he⟩
    · simp [ux,uy,xz.symm,yz.symm,xv.symm,yv.symm,ha,hb,hc,hd]
    simp [uz,uv,zv,ab]
  apply h.six (a:=(u,a)) (b:=(u,b)) (c:=(y,e)) (d:=(v,d)) xz hx ⟨_,hc⟩
  · simp [ux,uz,xy.symm,yz,xv.symm,zv.symm,ha,hb,he,hd]
  simp [uy,uv,yv,ab]

#print axioms Arc.no_triple
#print axioms Arc.midpoint
#print axioms Arc.single
end Torus.Five
