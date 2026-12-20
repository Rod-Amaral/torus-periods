import TorusFivePaint
import TorusFiveLane

/-! An outside point bounds every bucket in its inclination by five. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Test Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {n : ℕ} (G : Band T n)

theorem disjoint {i j k l : K} (ij : i ≠ j) : G.idx i k ≠ G.idx j l := by
  intro h
  have E := G.loc i k
  rw [h,G.loc] at E
  obtain ⟨w,hw⟩ : (5:ℤ) ∣ rep i-rep j := ⟨rep l-rep k,by omega⟩
  have eq := congrArg (Int.cast (R:=K)) hw
  simp [show (5:K) = 0 by decide,sub_eq_zero] at eq
  exact ij eq

theorem measure (s z : K) (S : Finset I)
    (incl : ∀ i k, G.val i k=s*i+z → G.idx i k ∈ S) :
    ∑ i, Counts G.val s z i ≤ S.card := by
  let L (i : K) := (fiber (G.val i) (s*i+z)).image (G.idx i)
  have size (i) : Counts G.val s z i = (L i).card := (card_image_of_injective _ (G.inj i)).symm
  have ds : Set.PairwiseDisjoint (univ : Finset K) L := by
    intro i _ j _ ij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,e⟩ := mem_image.mp hy
    exact G.disjoint ij e.symm
  rw [sum_congr rfl (fun i _ => size i),← card_biUnion ds]
  apply card_le_card
  intro x hx
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact incl i k (mem_filter.mp hk).2

def field (s z w : K) := G.layer.view (j:=0) (w:=2) (by decide)
  (Core.limit s w) 0 (5*rep z-(rep s+5*rep w)*G.t)

theorem view_member {i k s z : K} (w : K) (eq : G.val i k=s*i+z) :
    G.idx i k ∈ (G.field s z w).col (G.t:K) := by
  have E : ((T (G.idx i k)).val:ℤ)-G.a = 5^(n+1)*(5*G.Z i k) := by
    rw [G.code]
    ring
  have hx : G.idx i k ∈ G.layer.pts := mem_filter.mpr ⟨mem_univ _,⟨_,E⟩⟩
  apply G.layer.select (j:=0) (w:=2) (by decide) (Core.limit s w)
    0 (5*rep z-(rep s+5*rep w)*G.t) hx (q:=(G.idx i k).val)
  · ring
  · have m : G.layer.Z (G.idx i k) = 5*G.Z i k := by
      simp only [layer,E,Int.mul_ediv_cancel_left _ (by positivity : (5:ℤ)^(n+1) ≠ 0)]
    obtain ⟨p,hp⟩ := five_dvd (G.Z i k-rep s*rep i-rep z) (by
      unfold val at eq
      simp only [Int.cast_sub,Int.cast_mul,cast_rep,eq]
      ring)
    rw [m,G.loc]
    refine ⟨p-rep s*rep k-rep w*(rep i+5*rep k),?_⟩
    simp only [rep,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hp ⊢
    linear_combination 5*hp
  rw [G.loc]
  simp [show (5:K) = 0 by decide]

#print axioms measure
#print axioms view_member
end Torus.Five.Profile.Band
