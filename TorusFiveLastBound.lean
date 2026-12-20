import TorusFiveLargePair

/-! An exterior slope on the last digit bounds every projected bucket, including the horizontal one. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 0) {i k c B s z : K} {y : I} {v : ℤ}

def lastField (c B s z w : K) := (G.late c B).view (j:=0) (w:=2) (by decide)
  (Core.limit s w) 0 (5*rep z-(rep s+5*rep w)*G.t)

theorem last_member (w : K) (m : G.val i k=c) (e : G.tail i c k=rep B+5*v) (h : (v:K)=s*i+z) :
    G.idx i k ∈ (G.lastField c B s z w).col (G.t:K) := by
  apply (G.late c B).select (j:=0) (w:=2) (by decide) (Core.limit s w)
    0 (5*rep z-(rep s+5*rep w)*G.t) (mem_filter.mpr ⟨mem_univ _,⟨_,G.at_late m⟩⟩) (q:=(G.idx i k).val)
  · ring
  · obtain ⟨p,hp⟩ := five_dvd (v-rep s*rep i-rep z) (by
      simp only [Int.cast_sub,Int.cast_mul,cast_rep,h]
      ring)
    have eq : (G.late c B).Z (G.idx i k) = G.tail i c k-rep B := by
      simp only [late,G.at_late m,Int.mul_ediv_cancel_left _ (by decide : (125:ℤ) ≠ 0)]
    rw [eq,G.loc,e]
    refine ⟨p-rep s*rep k-rep w*(rep i+5*rep k),?_⟩
    simp only [rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp ⊢
    linear_combination 5*hp
  rw [G.loc]
  simp [show (5:K) = 0 by decide]

theorem last_bound (ht : Valid T) (yt : (y.val:K) ≠ G.t)
    (hy : ((T y).val:ℤ)=(G.a+25*rep c)+125*(rep B+v))
    (e : (v:K)=s*((y.val:K)-G.t)) (z : K) :
    ∃ S : Finset I, S.card ≤ 5 ∧
      ∀ i k (r : ℤ), G.val i k=c → G.tail i c k=rep B+5*r → (r:K)=s*i+z → G.idx i k ∈ S := by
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
  have E : ((T y).val:ℤ)-(G.a+25*rep c) = 125*(rep B+v) := by rw [hy,add_sub_cancel_left]
  have hx : y ∈ (G.late c B).pts := mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩
  let V := G.lastField c B s z w
  have member : y ∈ V.col (y.val:K) := by
    apply (G.late c B).select (j:=0) (w:=2) (by decide) (Core.limit s w)
      0 (5*rep z-(rep s+5*rep w)*G.t) hx (q:=y.val)
    · ring
    · have m : (G.late c B).Z y = v := by
        simp only [late,E,Int.mul_ediv_cancel_left _ (by decide : (125:ℤ) ≠ 0),add_sub_cancel_left]
      rw [m]
      refine ⟨d,?_⟩
      simp only [u,rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb hd ⊢
      linear_combination hb+5*hd
    exact Int.cast_natCast _
  have reg : V.regular := Or.inr rfl
  exact ⟨_,V.cap ht reg yt.symm ⟨_,member⟩,fun _ _ _ m a b => G.last_member w m a b⟩

#print axioms last_bound
end Torus.Five.Profile.Band
