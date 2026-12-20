import TorusFiveCluster

/-! Inner projections for selected rows, including horizontal directions at the last level. -/
namespace Torus.Five.Profile.Cluster
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {d : ℕ} {a : ℤ} (G : Cluster T d a) {i j k s z : K}

def base : Layer T where
  pts := univ.filter (fun x => (5:ℤ)^d ∣ ((T x).val:ℤ)-a)
  d := d
  le := G.le
  a := a
  Z x := (((T x).val:ℤ)-a)/5^d
  value := by
    intro x hx
    rw [Int.mul_ediv_cancel' (mem_filter.mp hx).2]
    ring

theorem point (hi : i ∈ G.rows) (k : K) :
    G.idx i k ∈ G.base.pts ∧ G.base.Z (G.idx i k) = rep G.b+5*G.Z i k := by
  have E : ((T (G.idx i k)).val:ℤ)-a = 5^d*(rep G.b+5*G.Z i k) := by
    rw [G.value hi,add_sub_cancel_left]
  refine ⟨mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩,?_⟩
  simp only [base,E,Int.mul_ediv_cancel_left _ (by positivity : (5:ℤ)^d ≠ 0)]

def inner (s z : K) := G.base.view (j:=1) (w:=1) (by decide)
  (show s.val < 5^1 from ZMod.val_lt s) (rep G.x) (rep G.b+5*rep z-rep s*rep G.x)

theorem inside (hi : i ∈ G.rows) (h : G.val i k=s*i+z) :
    G.idx i k ∈ (G.inner s z).col i := by
  obtain ⟨hx,ex⟩ := G.point hi k
  apply G.base.select (j:=1) (w:=1) (by decide) (show s.val < 5^1 from ZMod.val_lt s)
    (rep G.x) (rep G.b+5*rep z-rep s*rep G.x) hx (q:=rep i+5*rep k)
  · rw [G.loc];ring
  · obtain ⟨p,hp⟩ := five_dvd (G.Z i k-rep s*rep i-rep z) (by
      unfold val at h
      simp only [Int.cast_sub,Int.cast_mul,cast_rep,h]
      ring)
    rw [ex,G.loc]
    refine ⟨p-rep s*rep k,?_⟩
    change rep G.b+5*G.Z i k-rep s*(rep G.x+5*(rep i+5*rep k))-
      (rep G.b+5*rep z-rep s*rep G.x) = _
    linear_combination 5*hp
  simp [show (5:K) = 0 by decide]

theorem bound (s z : K) (hi : i ∈ G.rows) :
    (fiber (G.val i) (s*i+z)).card ≤ ((G.inner s z).col i).card := by
  rw [← card_image_of_injective _ (G.inj i)]
  apply card_le_card
  intro x hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
  exact G.inside hi (mem_filter.mp hk).2

def weight (s z i : K) := if i ∈ G.rows then (fiber (G.val i) (s*i+z)).card else 0

theorem rule (ht : Valid T) (s z : K) (ok : s ≠ 0 ∨ d=3) :
    Rules (G.weight s z) := by
  apply subcounts (G.inner s z) ht
  · rcases ok with sn|last
    · exact Or.inl ⟨show 0 < 1 by decide,fun h => sn ((ZMod.natCast_zmod_val s).symm.trans
        ((ZMod.natCast_eq_zero_iff _ _).mpr h))⟩
    exact Or.inr last
  · intro j
    unfold weight
    split
    · exact (card_le_card (subset_univ _)).trans (by rw [card_univ,ZMod.card])
    exact Nat.zero_le _
  intro j
  unfold weight
  split
  · exact G.bound s z (by assumption)
  exact Nat.zero_le _

#print axioms rule
end Torus.Five.Profile.Cluster
