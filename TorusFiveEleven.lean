import TorusFiveBucketMass

/-! The three-block inequality for masses of individual third digits. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

variable {z t : K}

theorem wt_cap (ht : Valid T) (sn : s ≠ 0) (xy : x ≠ y)
    (q : P.has y (s*y+t)) (r : K) : P.wt s t x r ≤ 5 := by
  obtain ⟨u,eu,hu⟩ := q
  let d := ((P.carry s t u:K)-r)/(y-x)
  let w := r-d*x
  have E : (P.carry s t u:K)=d*y+w := by
    have e : d*(y-x)=(P.carry s t u:K)-r := div_mul_cancel₀ _ (sub_ne_zero.mpr xy.symm)
    unfold w
    linear_combination -e
  have mem : u ∈ (P.cut s t d w).col y :=
    P.included E (mem_filter.mpr ⟨P.inside_bag.mpr ⟨eu,hu⟩,rfl⟩)
  have p := (P.cut s t d w).cap ht (P.regular sn _ _ _) xy ⟨u,mem⟩
  exact le_trans (card_le_card (P.included (by unfold w;ring : r=d*x+w))) p

theorem wt_bound (ht : Valid T) (sn : s ≠ 0) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (t d w : K) (px : 0 < P.wt s t x (d*x+w)) (py : 0 < P.wt s t y (d*y+w))
    (pz : 0 < P.wt s t z (d*z+w)) :
    P.wt s t x (d*x+w)+P.wt s t y (d*y+w)+P.wt s t z (d*z+w) ≤ 6 := by
  let V := P.cut s t d w
  have bound (u : K) : P.wt s t u (d*u+w) ≤ (V.col u).card :=
    card_le_card (P.included rfl)
  obtain ⟨u,hu⟩ := card_pos.mp (px.trans_le (bound _))
  obtain ⟨v,hv⟩ := card_pos.mp (py.trans_le (bound _))
  obtain ⟨hu,eu⟩ := mem_filter.mp hu
  obtain ⟨hv,ev⟩ := mem_filter.mp hv
  have law := V.rules ht (P.regular sn t d w) hu hv (by rw [eu,ev];exact xy)
  exact (add_le_add (add_le_add (bound x) (bound y)) (bound z)).trans (law.three x y z xy xz yz
    (px.trans_le (bound _)) (py.trans_le (bound _)) (pz.trans_le (bound _)))

theorem has_of_total (p : 0 < (P.block x).total h) : P.has x h := by
  rw [← P.bag_total] at p
  obtain ⟨v,hv⟩ := card_pos.mp p
  exact ⟨_,P.inside_bag.mp hv⟩

theorem eleven_eight (ht : Valid T) (sn : s ≠ 0) (xy : x ≠ y) (xz : x ≠ z)
    (a : 11 ≤ (P.block x).total (s*x+t)) (b : 8 ≤ (P.block y).total (s*y+t))
    (c : 8 ≤ (P.block z).total (s*z+t)) : y=z := by
  by_contra! yz
  have p := P.has_of_total (lt_of_lt_of_le (by decide : 0<11) a)
  have q := P.has_of_total (lt_of_lt_of_le (by decide : 0<8) b)
  rw [← P.wt_sum] at a b c
  exact Mass.significant xy xz yz (P.wt_cap ht sn xy q) (P.wt_cap ht sn xy.symm p)
    (P.wt_cap ht sn xz.symm p) a b c (P.wt_bound ht sn xy xz yz t)

#print axioms eleven_eight
end Torus.Five.Profile.Sheet
