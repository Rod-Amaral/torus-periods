import TorusFivePrivateRow

/-! No second row of the same block can use this third digit either. -/
namespace Torus.Five.Profile.Band
open Torus.Pencil Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} {G : Band T 0} {i j k l c b s z : K}

theorem Complete.far (p : G.Complete c b z i) (ht : Valid T)
    (ji : j ≠ i) (e : G.val j l=c) (hs : s ∈ G.slants c) :
    (G.tail j c l:K)-b ≠ s*(j-i) := by
  intro r
  let t := b-s*i
  obtain ⟨sn,y,v,yt,hy,eq⟩ := G.slant.mp hs
  obtain ⟨S,ub,yes⟩ := G.outer_bound ht yt hy sn eq t
  have incl : insert (G.idx j l) (univ.image (G.idx i)) ⊆ S := by
    apply insert_subset (yes _ _ _ (G.suffix e) (by unfold t;linear_combination r))
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact yes _ _ _ (G.suffix (p.all k)) (by rw [p.fourth k (p.all k)];unfold t;ring)
  have no : G.idx j l ∉ univ.image (G.idx i) := by
    intro h
    obtain ⟨k,_,hk⟩ := mem_image.mp h
    exact G.disjoint ji hk.symm
  have lt := (card_le_card incl).trans ub
  rw [card_insert_of_notMem no,card_image_of_injective _ (G.inj i),card_univ,ZMod.card] at lt
  omega

theorem Complete.near (p : G.Complete c b z i) (ht : Valid T)
    (ji : j ≠ i) (e : G.val j l=c) : (G.tail j c l:K) ≠ b := by
  intro q
  let r := G.nextTail c b j l
  have E : G.tail j c l=rep b+5*r := Torus.Five.digits q
  apply p.reject ht (s:=((r:K)-z)/(j-i))
  intro k
  let u := rep j-rep i+5*(rep l-rep k)
  have ue : (u:K) = j-i := by simp [u,show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [ue];exact sub_ne_zero.mpr ji
  have dx : ((G.idx j l).val:ℤ)-(G.idx i k).val=5^1*u := by
    rw [G.loc,G.loc];unfold u;ring
  have out : ¬ (25:ℤ) ∣ ((G.idx j l).val:ℤ)-(G.idx i k).val := by
    rintro ⟨d,hd⟩
    exact un (by rw [show u=5*d by omega];simp [show (5:K) = 0 by decide])
  apply cover (d:=3) (j:=1) (v:=r-G.nextTail c b i k) out dx _ un
  · rw [ue,Int.cast_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr ji),p.fifth k (p.all k)]
  rw [G.code,G.code,p.eq k,G.suffix e,E]
  ring

#print axioms Complete.near
end Torus.Five.Profile.Band

namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

theorem isolated (ht : Valid T) (p : ∀ k, (P.block x).val i k=h) (ji : j ≠ i) (l : K) :
    (P.block x).val j l ≠ h := by
  intro e
  obtain ⟨b,z,q⟩ := P.finish ht p
  have ne := q.near ht ji e
  have sn := div_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr ji)
  have inc := P.full_slants ht (P.place (p 0)) (P.private_row ht q) sn
  exact q.far ht ji e inc (div_mul_cancel₀ _ (sub_ne_zero.mpr ji)).symm

#print axioms isolated
end Torus.Five.Profile.Sheet
