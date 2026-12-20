import TorusFiveReachable

/-! Exterior slopes to single entries, without any condition on
    the rest of the exterior row. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {a : ℤ} {G : Cluster T 2 a} {i j s z : K} {f : K → K}

structure Witness (G : Cluster T 2 a) (y : I) (v : ℤ) : Prop where
  diff : (y.val:K) ≠ G.x
  yes : ((T y).val:ℤ)=a+25*(rep G.b+v)

variable {y : I} {v : ℤ}

theorem Witness.out (p : G.Witness y v) (e : (v:K) = s*((y.val:K)-G.x))
    (hi : i ∈ G.rows) (k : K) : Outside T (G.idx i k) 2 s := by
  let u := (y.val:ℤ)-(G.idx i k).val
  have E : (u:K)=(y.val:K)-G.x := by
    unfold u
    rw [G.loc]
    simp [show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [E];exact sub_ne_zero.mpr p.diff
  have q : ¬ (25:ℤ) ∣ u := by
    rintro ⟨w,hw⟩
    exact un (by rw [hw];simp [show (25:K) = 0 by decide])
  apply cover (d:=2) (j:=0) (v:=v-5*G.Z i k) q (by simp [u]) _ un
  · rw [E]
    simpa [show (5:K) = 0 by decide] using e
  rw [p.yes,G.value hi]
  ring

theorem Witness.field (p : G.Witness y v) (e : (v:K)=s*((y.val:K)-G.x)) (z : K) :
    ∃ w, y ∈ (G.field s z w).col (y.val:K) := by
  let u := (y.val:ℤ)-rep G.x
  have un : (u:K) ≠ 0 := by simpa [u] using (sub_ne_zero.mpr p.diff)
  obtain ⟨b,hb⟩ := five_dvd (v-rep s*u) (by simp [u,e])
  let w := ((b:K)-z)/u
  obtain ⟨d,hd⟩ := five_dvd (b-rep z-rep w*u) (by
    simp only [Int.cast_sub,Int.cast_mul,cast_rep]
    unfold w
    rw [div_mul_cancel₀ _ un,sub_self])
  have E : ((T y).val:ℤ)-a=25*(rep G.b+v) := by rw [p.yes,add_sub_cancel_left]
  have hx : y ∈ G.base.pts := mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩
  refine ⟨w,?_⟩
  apply G.base.select (j:=0) (w:=2) (by decide) (Core.limit s w)
    0 (rep G.b+5*rep z-(rep s+5*rep w)*rep G.x) hx (q:=y.val)
  · ring
  · have m : G.base.Z y=rep G.b+v := by
      change (((T y).val:ℤ)-a)/25=_
      rw [E,Int.mul_ediv_cancel_left _ (by decide : (25:ℤ) ≠ 0)]
    rw [m]
    refine ⟨d,?_⟩
    simp only [u,rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb hd ⊢
    linear_combination hb+5*hd
  exact Int.cast_natCast _

#print axioms Witness.field
end Torus.Five.Profile.Cluster
