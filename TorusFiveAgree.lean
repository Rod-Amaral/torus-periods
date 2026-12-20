import TorusFiveReach
import TorusFiveEncoding

/-! All four outside directions through a repeated color force its next digit. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {n : ℕ} (G : Band T n) {f : K → Row}

theorem another {i j k l s : K} (ji : j ≠ i)
    (e : G.val j l = G.val i k + s*(j-i)) : Outside T (G.idx i k) (n+1) s := by
  let u := rep j-rep i+5*(rep l-rep k)
  have ue : (u:K) = j-i := by simp [u,show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [ue];exact sub_ne_zero.mpr ji
  have dx : ((G.idx j l).val:ℤ)-(G.idx i k).val = (5:ℤ)^1*u := by
    rw [G.loc,G.loc]
    unfold u
    ring
  apply cover (j:=1) (y:=G.idx j l) _ dx (v:=G.Z j l-G.Z i k) _ un
  · rw [ue,Int.cast_sub]
    unfold val at e
    linear_combination e
  · rw [dx]
    rintro ⟨w,hw⟩
    exact un ((ZMod.intCast_zmod_eq_zero_iff_dvd u 5).mpr ⟨w,by norm_num at hw;omega⟩)
  rw [G.code,G.code]
  ring

theorem fits_all (ht : Valid T) (w : ∀ i, Shows (G.val i) (f i)) : Fits f := by
  intro s sn z
  apply minor (G.counts ht s z (Or.inl sn))
  intro i
  exact le_of_eq ((w i).count _).symm

theorem agree (ht : Valid T) (w : ∀ i, Shows (G.val i) (f i))
    {i k l : K} (h : G.val i l = G.val i k) : G.Z i k ≡ G.Z i l [ZMOD 25] := by
  by_cases kl : k=l
  · rw [kl]
  have m : 2 ≤ (fiber (G.val i) (G.val i k)).card :=
    one_lt_card.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩,l,mem_filter.mpr ⟨mem_univ _,h⟩,kl⟩
  rw [(w i).count] at m
  have de : weight (f i) (G.val i k) = 2 := by
    unfold weight at m ⊢
    split_ifs at * <;> omega
  have all (s : K) (sn : s ≠ 0) : Outside T (G.idx i k) (n+1) s := by
    obtain ⟨j,ji,pos⟩ := reach (G.fits_all ht w) i _ de s sn
    rw [← (w j).count] at pos
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact G.another (l:=x) ji (mem_filter.mp hx).2
  obtain ⟨u,hu⟩ := five_dvd (G.Z i l-G.Z i k) (by rw [Int.cast_sub];exact sub_eq_zero.mpr h)
  have dy : ((T (G.idx i l)).val:ℤ)-(T (G.idx i k)).val = 5^(n+1+2)*u := by
    rw [G.vert,hu]
    ring
  obtain ⟨v,hv⟩ := five_dvd u (lock ht (by have := G.le;omega) all (G.horiz i k l) dy)
  exact Int.modEq_iff_dvd.mpr ⟨v,by omega⟩

#print axioms agree
end Torus.Five.Profile.Band
