import TorusFiveStack

/-! Four external directions leave room for at most one partner in the same row. -/
namespace Torus.Five.Profile.Stack
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Stack T) {i : K} {x y : I}

def Inner (T : Data) (x y : I) (s : K) :=
  (25:ℤ) ∣ (y.val:ℤ)-x.val ∧ ∀ t : I, (t.val:K) = s →
    fits 5 3 3 t.val ((y.val:ℤ)-x.val) (((T y).val:ℤ)-(T x).val)

theorem inner (hx : x ∈ G.row i) (hy : y ∈ G.row i) (xy : x ≠ y) :
    ∃ s, Inner T x y s := by
  obtain ⟨k,hk⟩ := G.loc i x hx
  obtain ⟨l,hl⟩ := G.loc i y hy
  obtain ⟨v,hv⟩ := G.code i x hx
  obtain ⟨w,hw⟩ := G.code i y hy
  have dx : (y.val:ℤ)-x.val = 25*(l-k) := by omega
  have dy : ((T y).val:ℤ)-(T x).val = 3125*(w-v) := by
    rw [G.value _ (G.incl i hy),G.value _ (G.incl i hx),G.last,hv,hw]
    ring
  have un : ((l-k:ℤ):K) ≠ 0 := by
    intro e
    obtain ⟨q,hq⟩ := five_dvd _ e
    apply xy
    apply Fin.ext
    have := x.isLt
    have := y.isLt
    omega
  refine ⟨((w-v:ℤ):K)/((l-k:ℤ):K),⟨_,dx⟩,?_⟩
  intro t he
  have em : w-v ≡ (t.val:ℤ)*(l-k) [ZMOD ((5:ℕ):ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,he,div_mul_cancel₀ _ un]
  rw [fits,dx,dy]
  norm_num only [Nat.cast_ofNat]
  rw [show (125:ℤ)*t.val*(25*(l-k)) = 3125*((t.val:ℤ)*(l-k)) by ring]
  exact Int.ModEq.mul_left' em

theorem avoids (ht : Valid T) (size : ∀ j, 3 ≤ (G.row j).card) (hx : x ∈ G.row i)
    (xy : x ≠ y) {s : K} (h : Inner T x y s) : s ∉ (rest i).image (sec G.c i) := by
  intro mem
  obtain ⟨j,hj,rfl⟩ := mem_image.mp mem
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) (size j))
  obtain ⟨p,t,hp,he,hf⟩ := G.cross (mem_rest.mp hj) hx hz
  have xp : x ≠ p := by rintro rfl;exact hp (by simp)
  have yp : y ≠ p := by rintro rfl;exact hp h.1
  exact ht.2 x y p xy xp yp ⟨3,by decide⟩ t (Or.inr rfl) (h.2 _ he) hf

theorem impossible (ht : Valid T) (size : ∀ j, 3 ≤ (G.row j).card) : False := by
  have n := size 0
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < (G.row 0).card)
  have m : 1 < ((G.row 0).erase x).card := by rw [card_erase_of_mem hx];omega
  obtain ⟨y,hy,z,hz,yz⟩ := one_lt_card.mp m
  obtain ⟨yx,hy⟩ := mem_erase.mp hy
  obtain ⟨zx,hz⟩ := mem_erase.mp hz
  obtain ⟨s,a⟩ := G.inner hx hy yx.symm
  obtain ⟨r,b⟩ := G.inner hx hz zx.symm
  have sr : s ≠ r := by
    rintro rfl
    let t : I := ⟨s.val,lt_of_lt_of_le (ZMod.val_lt s) (by decide : 5 ≤ 5^3)⟩
    exact ht.2 x y z yx.symm zx.symm yz ⟨3,by decide⟩ t (Or.inr rfl)
      (a.2 _ (ZMod.natCast_zmod_val s)) (b.2 _ (ZMod.natCast_zmod_val s))
  let D := (rest 0).image (sec G.c 0)
  have sn : s ∉ D := G.avoids ht size hx yx.symm a
  have rn : r ∉ D := G.avoids ht size hx zx.symm b
  have ub := card_le_card (subset_univ (insert s (insert r D)))
  rw [card_insert_of_notMem (by simp [sr,sn]),card_insert_of_notMem rn,card_univ,ZMod.card] at ub
  have four : D.card = 4 := by
    rw [show D=(rest 0).image (sec G.c 0) by rfl,card_image_iff.mpr (G.dirs ht size 0),
      rest,card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  omega

#print axioms impossible
end Torus.Five.Profile.Stack
