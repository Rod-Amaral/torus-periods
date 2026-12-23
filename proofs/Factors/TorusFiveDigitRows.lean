import TorusFiveDigitTest
namespace Torus.TwoRows
open Finset
open scoped Classical
variable {p b d h : ℕ} [Fact p.Prime] {I : Type} {f : I → Point} {A B C : Point}
local notation "F" => ZMod p
open Needle

def col (p:ℕ) (u:Point) : ZMod p := u.1
def row (p:ℕ) (u:Point) : ZMod p := u.2

structure Mixed (p b:ℕ) (f:I → Point) : Prop where
  ok : Cap p b f
  two : ∃ i j, row p (f i) ≠ row p (f j)

variable {i j k:I}

theorem Mixed.inject (h:Mixed p b f) (s:row p (f i)=row p (f j))
    (x:col p (f i)=col p (f j)) : i=j := by
  by_contra ne
  obtain ⟨k,d⟩ : ∃ k, row p (f k)≠row p (f i) := by
    obtain ⟨u,v,e⟩ := h.two
    by_cases q:row p (f u)=row p (f i)
    · exact ⟨v,fun z => e (q.trans z.symm)⟩
    exact ⟨u,q⟩
  apply h.ok i j k ne (fun a => d (by rw [a])) (fun a => d (by rw [←a,s]))
  apply det_test (Or.inr d)
  have e : xy p (f i)=xy p (f j) := Prod.ext x s
  rw [e]
  simp [det]

theorem Mixed.slopes (h:Mixed p b f) (r:row p (f j)≠row p (f i)) (s:row p (f k)≠row p (f i))
    (eq:leanSlope (col p ∘ f) (row p ∘ f) i j=leanSlope (col p ∘ f) (row p ∘ f) i k) : j=k := by
  let x := col p ∘ f
  let y := row p ∘ f
  have act (u:I) (ne:y u≠y i) : x u-x i=leanSlope x y i u*(y u-y i) := by
    unfold leanSlope
    have e := sub_ne_zero.mpr (Ne.symm ne)
    field_simp
    ring
  by_contra ne
  apply h.ok i j k (fun e => r (by rw [e])) (fun e => s (by rw [e])) ne
  apply tilt_y (leanSlope x y i j)
  · exact act _ r
  change leanSlope x y i j=leanSlope x y i k at eq
  rw [eq]
  exact act _ s

theorem Mixed.two_rows [Fintype I] (h:Mixed p b f) (big:p+1<Fintype.card I)
    (d:row p (f i)≠row p (f j)) (k:I) :
    row p (f k)=row p (f i) ∨ row p (f k)=row p (f j) := by
  by_contra! no
  have inc : ({i,j,k}:Finset I)⊆univ := subset_univ _
  have small : ({i,j,k}:Finset I).card≤p+2 := by
    have := (Tree.prime p).two_le
    have a := card_insert_le i ({j,k}:Finset I)
    have c := card_insert_le j ({k}:Finset I)
    rw [card_singleton] at c
    omega
  obtain ⟨S,sub,_,cnt⟩ := exists_subsuperset_card_eq inc small (show p+2≤_ by rw [card_univ];exact big)
  let x (r:S) := col p (f r.val)
  let y (r:S) := row p (f r.val)
  apply ArraySet.impossible (u:=x) (f:=y)
  constructor
  · rw [Fintype.card_coe,cnt]
  · have m {r:I} (hr:r∈({i,j,k}:Finset I)) : row p (f r)∈univ.image y :=
      mem_image.mpr ⟨⟨r,sub hr⟩,mem_univ _,rfl⟩
    exact two_lt_card.mpr ⟨_,m (r:=i) (by simp),_,m (r:=j) (by simp),_,m (r:=k) (by simp),
      d,no.1.symm,no.2.symm⟩
  · intro w r hr s hs eq
    exact Subtype.ext (h.inject ((mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm) eq)
  intro r s hs t ht eq
  exact Subtype.ext (h.slopes (mem_filter.mp hs).2 (mem_filter.mp ht).2 eq)

#print axioms Mixed.two_rows
end Torus.TwoRows
