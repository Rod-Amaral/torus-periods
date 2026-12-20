import TorusFiveMeasure

/-! The second slope digit can always be chosen to hit the outside point. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {n : ℕ} (G : Band T n) {y : I} {v : ℤ}

def From (y : I) (v : ℤ) := (y.val:K) ≠ G.t ∧ (v:K) ≠ 0 ∧
  ((T y).val:ℤ) = G.a + 5^(n+1)*v

theorem external (h : G.From y v) (s : K)
    (e : (v:K) = s*((y.val:K)-G.t)) (z : K) :
    ∃ w, y ∈ (G.field s z w).col (y.val:K) := by
  obtain ⟨yt,_,hy⟩ := h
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
  have E : ((T y).val:ℤ)-G.a = 5^(n+1)*v := by rw [hy,add_sub_cancel_left]
  have hx : y ∈ G.layer.pts := mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩
  refine ⟨w,?_⟩
  apply G.layer.select (j:=0) (w:=2) (by decide) (Core.limit s w)
    0 (5*rep z-(rep s+5*rep w)*G.t) hx (q:=y.val)
  · ring
  · have m : G.layer.Z y = v := by
      simp only [layer,E,Int.mul_ediv_cancel_left _ (by positivity : (5:ℤ)^(n+1) ≠ 0)]
    rw [m]
    refine ⟨d,?_⟩
    simp only [u,rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb hd ⊢
    linear_combination hb+5*hd
  exact Int.cast_natCast _

theorem slope_bound (ht : Valid T) (h : G.From y v) :
    ∃ s, s ≠ 0 ∧ ∀ z, ∑ i, Counts G.val s z i ≤ 5 := by
  let s := (v:K)/((y.val:K)-G.t)
  have sn : s ≠ 0 := div_ne_zero h.2.1 (sub_ne_zero.mpr h.1)
  refine ⟨s,sn,?_⟩
  intro z
  obtain ⟨w,hy⟩ := G.external h s (div_mul_cancel₀ _ (sub_ne_zero.mpr h.1)).symm z
  have reg : (G.field s z w).regular := by
    refine Or.inl ⟨by exact (by decide : 0 < 2),?_⟩
    change ¬ (5:ℕ) ∣ s.val + 5*w.val
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [show (5:K) = 0 by decide] using sn
  exact (G.measure s z _ (fun _ _ => G.view_member w)).trans
    ((G.field s z w).cap ht reg h.1.symm ⟨y,hy⟩)

#print axioms slope_bound
end Torus.Five.Profile.Band
