import TorusFiveAvailable

/-! Extract a terminal cell in each row whose chosen value occurs three times. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G H : Band T 1}

def cells (G : Band T 1) (c i : K) := (fiber (G.val i) c).image (G.idx i)

theorem cells_size (G : Band T 1) (c i : K) :
    (G.cells c i).card = (fiber (G.val i) c).card :=
  card_image_of_injective _ (G.inj i)

def full (G : Band T 1) (c i : K) := 3 ≤ (fiber (G.val i) c).card

theorem upper (ht : Valid T) (c : K) (w : ∀ i, ∃ l, G.val i l ≠ c) :
    ∃ R : Stack T, ∀ i, G.full c i → R.row i = G.cells c i := by
  have pick (i : K) : ∃ a : K, G.full c i →
      ∀ k, G.val i k=c → (G.tail i c k:K)=a := by
    by_cases h : G.full c i
    · obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) h)
      exact ⟨G.tail i c x,fun _ k hk => G.tail_fixed ht w h k hk x (mem_filter.mp hx).2⟩
    exact ⟨0,fun r => (h r).elim⟩
  choose C hc using pick
  classical
  let R (i : K) := if G.full c i then G.cells c i else ∅
  have member {i : K} {y : I} (hy : y ∈ R i) :
      G.full c i ∧ ∃ k, G.val i k=c ∧ G.idx i k=y := by
    unfold R at hy
    split at hy
    · rename_i h
      obtain ⟨k,hk,e⟩ := mem_image.mp hy
      exact ⟨h,k,(mem_filter.mp hk).2,e⟩
    exact (notMem_empty _ hy).elim
  have E (i k) : ((T (G.idx i k)).val:ℤ)-G.a = 125*G.Z i k := by rw [G.code];ring
  have incl (i : K) : R i ⊆ (G.level c).pts := by
    intro y hy
    obtain ⟨_,k,_,rfl⟩ := member hy
    exact mem_filter.mpr ⟨mem_univ _,⟨_,E i k⟩⟩
  have loc (i : K) (y : I) (hy : y ∈ R i) :
      ∃ k : ℤ, (y.val:ℤ)=G.t+5*(rep i+5*k) := by
    obtain ⟨_,k,_,rfl⟩ := member hy
    exact ⟨_,G.loc i k⟩
  have code (i : K) (y : I) (hy : y ∈ R i) :
      ∃ v : ℤ, (G.level c).Z y=5*rep (C i)+25*v := by
    obtain ⟨h,k,hk,rfl⟩ := member hy
    obtain ⟨q,hq⟩ := five_dvd (G.tail i c k-rep (C i)) (by
      rw [Int.cast_sub,cast_rep,hc i h k hk,sub_self])
    change ∃ v : ℤ, (((T (G.idx i k)).val:ℤ)-G.a)/125-rep c = 5*rep (C i)+25*v
    rw [E,Int.mul_ediv_cancel_left _ (by decide : (125:ℤ) ≠ 0),G.suffix hk]
    exact ⟨q,by omega⟩
  refine ⟨⟨G.level c,rfl,G.t,R,C,incl,loc,code⟩,?_⟩
  intro i hi
  exact ite_eq_left hi

#print axioms upper
end Torus.Five.Profile.Band
