import TorusFiveHigher

/-! A slope to another block bounds every group of matching second slope digits. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i k c s z : K} {y : I} {v : ℤ}

def outerField (c s z w : K) := (G.higher c).view (j:=0) (w:=2) (by decide)
  (Core.limit s w) 0 (5*rep z-(rep s+5*rep w)*G.t)

theorem member_ext (w : K) (e : G.Z i k=rep c+5*v) (h : (v:K)=s*i+z) :
    G.idx i k ∈ (G.outerField c s z w).col (G.t:K) := by
  apply (G.higher c).select (j:=0) (w:=2) (by decide) (Core.limit s w)
    0 (5*rep z-(rep s+5*rep w)*G.t) (G.enters c i k) (q:=(G.idx i k).val)
  · ring
  · obtain ⟨p,hp⟩ := five_dvd (v-rep s*rep i-rep z) (by
      simp only [Int.cast_sub,Int.cast_mul,cast_rep,h]
      ring)
    rw [G.val_high,G.loc,e]
    refine ⟨p-rep s*rep k-rep w*(rep i+5*rep k),?_⟩
    simp only [rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp ⊢
    linear_combination 5*hp
  rw [G.loc]
  simp [show (5:K) = 0 by decide]

theorem outer_bound (ht : Valid T) (yt : (y.val:K) ≠ G.t)
    (hy : ((T y).val:ℤ)=G.a+25*(rep c+v))
    (sn : s ≠ 0) (e : (v:K)=s*((y.val:K)-G.t)) (z : K) :
    ∃ S : Finset I, S.card ≤ 5 ∧
      ∀ i k (r : ℤ), G.Z i k=rep c+5*r → (r:K)=s*i+z → G.idx i k ∈ S := by
  let u := (y.val:ℤ)-G.t
  have un : (u:K) ≠ 0 := by
    rw [show (u:K) = (y.val:K)-G.t by simp [u]]
    exact sub_ne_zero.mpr yt
  obtain ⟨b,hb⟩ := five_dvd (v-rep s*u) (by simp [u,e])
  let w := ((b:K)-z)/u
  obtain ⟨d,hd⟩ := five_dvd (b-rep z-rep w*u) (by
    simp only [Int.cast_sub,Int.cast_mul,cast_rep]
    unfold w
    rw [div_mul_cancel₀ _ un,sub_self])
  have E : ((T y).val:ℤ)-G.a = 25*(rep c+v) := by rw [hy,add_sub_cancel_left]
  have hx : y ∈ (G.higher c).pts := mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩
  let V := G.outerField c s z w
  have member : y ∈ V.col (y.val:K) := by
    apply (G.higher c).select (j:=0) (w:=2) (by decide) (Core.limit s w)
      0 (5*rep z-(rep s+5*rep w)*G.t) hx (q:=y.val)
    · ring
    · have m : (G.higher c).Z y = v := by
        simp only [higher,E,Int.mul_ediv_cancel_left _ (by decide : (25:ℤ) ≠ 0),add_sub_cancel_left]
      rw [m]
      refine ⟨d,?_⟩
      simp only [u,rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb hd ⊢
      linear_combination hb+5*hd
    exact Int.cast_natCast _
  have reg : V.regular := by
    refine Or.inl ⟨show 0 < 2 by decide,?_⟩
    change ¬ (5:ℕ) ∣ s.val + 5*w.val
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [show (5:K) = 0 by decide] using sn
  exact ⟨_,V.cap ht reg yt.symm ⟨_,member⟩,fun _ _ _ a b => G.member_ext w a b⟩

#print axioms outer_bound
end Torus.Five.Profile.Band
