import TorusFiveStackLimit
import TorusFiveVaries

/-! A whole block with a prefix of three common output digits cannot be
    met from another input class with only the first two output digits equal. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (G : Band T 1) {c : K}

theorem varies (ht : Valid T) (h : ∀ i k, G.val i k=c) : False := by
  have dv (i k) := five_dvd (G.Z i k-rep c) (by
    rw [Int.cast_sub,cast_rep]
    exact sub_eq_zero.mpr (h i k))
  choose Z w using dv
  let R : Band T 2 := {
    le := le_rfl
    a := G.a+125*rep c
    t := G.t
    idx := G.idx
    Z := Z
    loc := G.loc
    code := fun i k => by
      rw [G.code]
      linear_combination 125*w i k
  }
  exact R.impossible ht

def level (c : K) : Layer T where
  pts := univ.filter (fun x => (125:ℤ) ∣ ((T x).val:ℤ)-G.a)
  d := 3
  le := le_rfl
  a := G.a+125*rep c
  Z x := (((T x).val:ℤ)-G.a)/125-rep c
  value := by
    intro x hx
    have e : (125:ℤ) ∣ ((T x).val:ℤ)-G.a := (mem_filter.mp hx).2
    linear_combination -Int.mul_ediv_cancel' e

theorem stack (size : ∀ i, 3 ≤ (fiber (G.val i) c).card)
    (stable : ∀ i k l, G.val i k=c → G.val i l=c → G.Z i k ≡ G.Z i l [ZMOD 25]) :
    ∃ S : Stack T, ∀ i, 3 ≤ (S.row i).card := by
  have pick (i : K) : ∃ k, G.val i k = c := by
    obtain ⟨k,hk⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<3) (size i))
    exact ⟨k,(mem_filter.mp hk).2⟩
  choose x eq using pick
  have dv (i : K) := five_dvd (G.Z i (x i)-rep c) (by
    rw [Int.cast_sub,cast_rep]
    exact sub_eq_zero.mpr (eq i))
  choose b hb using dv
  let C := fun i => (b i:K)
  let R := fun i => (fiber (G.val i) c).image (G.idx i)
  have E (i k) : ((T (G.idx i k)).val:ℤ)-G.a = 125*G.Z i k := by rw [G.code];ring
  have incl (i : K) : R i ⊆ (G.level c).pts := by
    intro y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,⟨_,E i k⟩⟩
  have loc (i : K) (y : I) (hy : y ∈ R i) :
      ∃ k : ℤ, (y.val:ℤ)=G.t+5*(rep i+5*k) := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    exact ⟨_,G.loc i k⟩
  have code (i : K) (y : I) (hy : y ∈ R i) :
      ∃ w : ℤ, (G.level c).Z y=5*rep (C i)+25*w := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    obtain ⟨q,hq⟩ := Int.modEq_iff_dvd.mp (stable i (x i) k (eq i) (mem_filter.mp hk).2)
    obtain ⟨u,hu⟩ := five_dvd (b i-rep (C i)) (by rw [Int.cast_sub,cast_rep];exact sub_self _)
    change ∃ w : ℤ, (((T (G.idx i k)).val:ℤ)-G.a)/125-rep c = 5*rep (C i)+25*w
    rw [E,Int.mul_ediv_cancel_left _ (by decide : (125:ℤ) ≠ 0)]
    exact ⟨q+u,by linear_combination hq+hb i+5*hu⟩
  refine ⟨⟨G.level c,rfl,G.t,R,C,incl,loc,code⟩,?_⟩
  intro i
  change 3 ≤ (R i).card
  unfold R
  rw [card_image_of_injective _ (G.inj i)]
  exact size i

theorem no_partner (ht : Valid T) {y : I} {v : ℤ} (h : G.From y v) : False := by
  rcases G.locked ht h with ⟨c,all⟩|⟨c,size,stable⟩
  · exact G.varies ht all
  obtain ⟨S,hs⟩ := G.stack size stable
  exact S.impossible ht hs

#print axioms no_partner
end Torus.Five.Profile.Band
